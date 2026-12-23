#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""盤中多空力道監控表（V5.1.18 快速行情、圖下資訊與 CDP 昨高昨低開關）
執行：python3 twse_monitor.py   （只用標準函式庫，不需安裝套件）
瀏覽器會自動開啟 http://127.0.0.1:8765

資料來源（依序嘗試，前面失敗才用後面）
  即時報價：證交所 MIS 優先，依新鮮度選擇鉅亨、玩股網、Yahoo；逾300秒停止即時更新
  當日走勢：證交所分鐘 → 鉅亨 → 玩股網 → Yahoo；官方日行情限盤後
診斷：開啟 /diag?code=代號，可看到每個來源各自回了什麼、證交所現在是不是在冷卻
"""
import datetime, math, unicodedata, io, zipfile, csv, tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed, wait, FIRST_COMPLETED, Future
from contextlib import contextmanager
from html.parser import HTMLParser
import json, os, re, sys, time, threading, webbrowser, urllib.request, urllib.error, http.client, http.cookiejar
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote, urlencode

# 雲端主機（如 Render）會用環境變數 PORT 指定連接埠；本機執行則用 8765
ONLINE = bool(os.environ.get("PORT"))
PORT = int(os.environ.get("PORT", "8765"))
BASE = "https://mis.twse.com.tw/stock/"
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
      "Chrome/124.0.0.0 Safari/537.36")

# ---------------------------------------------------------------- 共用小工具
_MISS = object()


def now():
    return time.time()


def tw_now():
    """台灣時間（Render 等雲端主機是 UTC，不能直接用 time.localtime）"""
    return time.gmtime(now() + 8 * 3600)


def tw_today():
    return time.strftime("%Y-%m-%d", tw_now())


def tw_secs():
    t = tw_now()
    return t.tm_hour * 3600 + t.tm_min * 60 + t.tm_sec


def in_session_tw():
    return tw_now().tm_wday < 5 and 8 * 3600 + 55 * 60 <= tw_secs() <= 13 * 3600 + 35 * 60


def expect_today():
    """開盤 1.5 分鐘之後，走勢資料理應已經有『今天』的分鐘線"""
    return tw_now().tm_wday < 5 and tw_secs() >= 9 * 3600


def hms(sec):
    sec = int(sec)
    return "%02d:%02d:%02d" % (sec // 3600, sec % 3600 // 60, sec % 60)


def num(x):
    """'1,234.5' → 1234.5；'--'、'-'、空白、None → None"""
    try:
        s = str(x).replace(",", "").strip()
        if s in ("", "-", "--", "---", "None", "null", "NaN"):
            return None
        return float(s)
    except Exception:
        return None


def fmt_px(v):
    return "-" if v is None else str(round(v, 4))


def short(e):
    """把例外變成一句看得懂的話"""
    s = "%s" % e
    if isinstance(e, http.client.RemoteDisconnected) or "closed connection" in s:
        return "對方直接斷線"
    if "timed out" in s or isinstance(e, TimeoutError):
        return "連線逾時"
    return s[:80]


class TTLCache:
    def __init__(self):
        self.d = {}

    def get(self, k, ttl):
        v = self.d.get(k)
        return v[1] if v and now() - v[0] < ttl else _MISS

    def put(self, k, val):
        if len(self.d) > 800:
            self.d.clear()
        self.d[k] = (now(), val)


def http_json(url, headers=None, timeout=10):
    h = {"User-Agent": UA, "Accept": "application/json, text/plain, */*", "Accept-Language": "zh-TW,zh;q=0.9"}
    if headers:
        h.update(headers)
    with urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8-sig"))


# ---------------------------------------------------------------- 代號
TSE_IDX = ("", "0000", "t00", "taiex")
OTC_IDX = ("otc", "o00", "0001")


def clean_code(code):
    c = (code or "").strip()
    if not c:
        return "0000"
    if c.upper() in ("TXFF", "WTXP&"):
        return c.upper()
    if not re.fullmatch(r"[0-9A-Za-z]{1,10}", c):
        raise ValueError("代號格式不符：%s" % c[:12])
    return c


def kind(code):
    c = code.strip().lower()
    return "tse_index" if c in TSE_IDX else "otc_index" if c in OTC_IDX else "stock"


# The current market is preferred, but never excludes the other venue.
OTC_PRIORITY = {"7825", "5344"}

def stock_venues(code):
    return ("otc","tse") if code.upper() in OTC_PRIORITY else ("tse","otc")

@contextmanager
def bounded_lock(lock, seconds=2):
    if not lock.acquire(timeout=seconds):
        raise TimeoutError("資料來源忙碌，改用備援")
    try:
        yield
    finally:
        lock.release()

def channels(code):
    k, c = kind(code), code.strip().lower()
    if k == "tse_index":
        return "tse_t00.tw"            # 加權指數
    if k == "otc_index":
        return "otc_o00.tw"            # 櫃買指數
    return "|".join("%s_%s.tw" % (ex,c) for ex in stock_venues(c))   # 上市、上櫃都試，查到哪個用哪個


# ---------------------------------------------------------------- 證交所即時看盤（限速＋快取＋退避）
class MisCooling(Exception):
    pass


class Mis:
    """對 mis.twse.com.tw 的所有請求都經過這裡。
    ‧ 全站共用一把鎖、兩次請求至少間隔 MIN_GAP 秒（避免被判定為頻繁請求而斷線）
    ‧ 失敗就進入冷卻（3→6→12→…→60 秒），冷卻期間直接用備援，不再硬撞
    ‧ session 每 10 分鐘或失敗後重新取得"""
    MIN_GAP = 1.0

    def __init__(self):
        self.cj = http.cookiejar.CookieJar()
        self.opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(self.cj))
        self.opener.addheaders = [("User-Agent", UA), ("Referer", BASE + "index.jsp"),
                                  ("Accept", "application/json, text/javascript, */*; q=0.01"),
                                  ("Accept-Language", "zh-TW,zh;q=0.9"), ("X-Requested-With", "XMLHttpRequest")]
        self.lock = threading.Lock()
        self.last_init = 0.0
        self.last_call = 0.0
        self.last_ok = 0.0
        self.block_until = 0.0
        self.fails = 0
        self.last_err = ""

    def cooling(self):
        return max(0.0, self.block_until - now())

    def _init(self):
        self.opener.open(BASE + "index.jsp", timeout=4).read()
        self.last_init = now()

    def get(self, rel, timeout=4):
        if self.cooling() > 0:
            raise MisCooling("證交所冷卻中")
        with bounded_lock(self.lock):
            if self.cooling() > 0:                     # 排隊期間別人可能已經失敗
                raise MisCooling("證交所冷卻中")
            gap = now() - self.last_call
            if gap < self.MIN_GAP:
                time.sleep(self.MIN_GAP - gap)
            err = None
            for attempt in (1, 2):
                try:
                    if attempt == 2 or now() - self.last_init > 600:
                        try:
                            self._init()
                        except Exception:
                            pass
                    url = BASE + rel + ("&" if "?" in rel else "?") + "_=" + str(int(now() * 1000))
                    obj = json.loads(self.opener.open(url, timeout=timeout).read().decode("utf-8"))
                    self.last_call = self.last_ok = now()
                    self.fails, self.block_until, self.last_err = 0, 0.0, ""
                    return obj
                except Exception as e:
                    err = e
                    self.last_call = now()
                    if attempt == 1:
                        time.sleep(0.4)
            self.fails += 1
            self.last_err = short(err)
            self.block_until = now() + min(60, 3 * 2 ** (self.fails - 1))
            raise err


mis = Mis()
QUOTE_TTL = 1.2
q_cache = TTLCache()
q_lock = threading.Lock()
last_good = {}          # 代號 → (時間, 最近一次成功的證交所報價)


def bid_ask_mid(m):
    """尚未成交時，用最佳買賣價的中間價當參考"""
    try:
        b = num(str(m.get("b", "")).split("_")[0])
        a = num(str(m.get("a", "")).split("_")[0])
    except Exception:
        return None
    return (a + b) / 2 if a and b and a > 0 and b > 0 else None


def pick_entry(arr):
    """證交所 msgArray 可能夾帶空殼資料（tse_／otc_ 雙查時），挑出真正有資料的那一筆"""
    best = None
    for m in arr or []:
        if not isinstance(m, dict):
            continue
        if not (m.get("n") or num(m.get("y")) is not None or num(m.get("z")) is not None):
            continue
        if num(m.get("z")) is not None:
            return m
        if best is None:
            best = m
    return best


def norm_entry(m):
    """開盤後（9:00 以後）還沒有第一筆成交時，用試撮價或買賣中間價先頂著，並標記 prov"""
    if m is None:
        return None
    if num(m.get("z")) is None and tw_secs() >= 9 * 3600 and in_session_tw():
        ref = num(m.get("pz"))
        ref = ref if ref and ref > 0 else bid_ask_mid(m)
        if ref:
            m = dict(m)
            m["z"] = fmt_px(ref)
            m["prov"] = 1
            for k in ("h", "l"):
                if num(m.get(k)) is None:
                    m[k] = m["z"]
    return m


def mis_quote(code):
    """證交所即時報價（1.2 秒快取；多個瀏覽器同時看同一檔只會問證交所一次）。查無此代號回 None"""
    key = code.strip().lower()
    v = q_cache.get(key, QUOTE_TTL)
    if v is not _MISS:
        return v
    with bounded_lock(q_lock):
        v = q_cache.get(key, QUOTE_TTL)
        if v is not _MISS:
            return v
        d = mis.get("api/getStockInfo.jsp?ex_ch=%s&json=1&delay=0" % quote(channels(code), safe="|_."))
        m = pick_entry([x for x in d.get("msgArray", []) if isinstance(x, dict) and str(x.get("c", "")).lower() in {v.split("_")[1].split(".")[0] for v in channels(code).split("|")}])
        if m is not None:
            m = dict(m)
            m["src"] = "mis"
            remember_mis_limits(code,m)
            if num(m.get("z")) is not None:
                last_good[key] = (now(), m)
        q_cache.put(key, m)
        return m


# ---------------------------------------------------------------- 當日走勢：各來源
YH = "https://query1.finance.yahoo.com/v8/finance/chart/"
CNYES = "https://ws.api.cnyes.com/ws/api/v1/charting/history"


def ymd_from_epoch_tw(ts):
    return time.strftime("%Y-%m-%d", time.gmtime(ts + 8 * 3600))


def yahoo_hist(code):
    k, c = kind(code), code.strip().upper()
    syms = ["^TWII"] if k == "tse_index" else ["^TWOII"] if k == "otc_index" else [c + (".TWO" if ex=="otc" else ".TW") for ex in stock_venues(c)]
    last = None
    for sym in syms:
        try:
            d = http_json(YH + quote(sym) + "?interval=1m&range=1d&includePrePost=false", timeout=10)
            res = (d.get("chart") or {}).get("result")
            if not res:
                continue
            r = res[0]
            ts = r.get("timestamp") or []
            q = r["indicators"]["quote"][0]
            off = r["meta"].get("gmtoffset", 28800)
            rows = []
            for i, t in enumerate(ts):
                h, l, cl = q["high"][i], q["low"][i], q["close"][i]
                if h is None or l is None or cl is None:
                    continue
                lt = t + off
                op=num(q["open"][i]) if i<len(q.get("open") or []) else None
                rows.append((time.strftime("%Y-%m-%d", time.gmtime(lt)), lt % 86400, h, l, cl, op))
            if not rows:
                continue
            day = rows[-1][0]
            meta = r["meta"]
            return {"symbol": sym, "name": meta.get("shortName") or sym, "date": day, "source": "yahoo",
                    "prev": meta.get("chartPreviousClose") or meta.get("previousClose"),
                    "bars": [{"s": x[1], "h": x[2], "l": x[3], "c": x[4], "o": x[5]} for x in rows if x[0] == day]}
        except Exception as e:
            last = e
    if last:
        raise last
    return None


def mis_hist(code):
    """證交所即時看盤的當日分鐘收盤價（高低點以每分鐘收盤價推算，和真正的盤中極值可能略有出入）"""
    k, c = kind(code), code.strip().lower()
    pairs = ([("tse", "t00.tw")] if k == "tse_index" else [("otc", "o00.tw")] if k == "otc_index"
             else [(ex,c+".tw") for ex in stock_venues(c)])
    last = None
    for ex, ch in pairs:
        try:
            d = mis.get("api/getChartOhlcStatis.jsp?ex=%s&ch=%s&fqy=1" % (ex, ch))
        except MisCooling:
            raise
        except Exception as e:
            last = e
            continue
        bars = []
        for o in d.get("ohlcArray") or []:
            try:
                ts = str(o["ts"]).zfill(6)
                sec = int(ts[0:2]) * 3600 + int(ts[2:4]) * 60 + int(ts[4:6])
                px = float(o["c"])
            except Exception:
                continue
            bars.append({"s": sec, "h": num(o.get("h")), "l": num(o.get("l")), "c": px, "o":num(o.get("o"))})
        bars = [b for b in bars if b["h"] is not None and b["l"] is not None]
        if not bars:
            continue
        m = re.search(r"(\d{4})(\d{2})(\d{2})", str((d.get("staticObj") or {}).get("key", "")))
        return {"symbol": ex + "_" + ch, "name": c.upper(), "date": "%s-%s-%s" % m.groups() if m else None,
                "prev": None, "bars": bars, "source": "twse"}
    if last:
        raise last
    return None


def cnyes_symbol(code):
    k = kind(code)
    return "TWS:TSE01:INDEX" if k == "tse_index" else "TWS:OTC01:INDEX" if k == "otc_index" \
        else "TWS:%s:STOCK" % code.strip().upper()


def _cnyes_call(sym, resolution, frm, to):
    url = CNYES + "?" + urlencode({"resolution": resolution, "symbol": sym, "quote": 1, "from": frm, "to": to})
    d = http_json(url, headers={"Origin": "https://www.cnyes.com", "Referer": "https://www.cnyes.com/"}, timeout=5)
    data = (d or {}).get("data") or {}
    t = data.get("t") or []
    cl = data.get("c") or []
    return data if t and len(t) == len(cl) else None


def cnyes_hist(code):
    """鉅亨網 1 分鐘線（備援；尤其是 Yahoo 沒有的櫃買指數）。from/to 的先後慣例不確定，兩種都試；
    並用數值大小檢查，避免拿到別的商品的資料"""
    sym, k = cnyes_symbol(code), kind(code)
    t1 = int(now())
    data = _cnyes_call(sym, 1, t1, t1 - 3 * 86400) or _cnyes_call(sym, 1, t1 - 3 * 86400, t1)
    if not data:
        return None
    ts, hi, lo, cl = data["t"], data.get("h") or [], data.get("l") or [], data["c"]
    rows = []
    for i, t in enumerate(ts):
        try:
            c_ = float(cl[i])
            h_ = float(hi[i]) if i < len(hi) and hi[i] is not None else None
            l_ = float(lo[i]) if i < len(lo) and lo[i] is not None else None
            lt = int(t) + 8 * 3600
        except Exception:
            continue
        if h_ is None or l_ is None: continue
        ops=data.get("o") or []
        op=num(ops[i]) if i<len(ops) else None
        rows.append((ymd_from_epoch_tw(int(t)), lt % 86400, h_, l_, c_,op))
    rows = [r for r in rows if 9 * 3600 <= r[1] <= 13 * 3600 + 31 * 60]
    rows.sort(key=lambda r: (r[0], r[1]))
    if not rows:
        return None
    last_px = rows[-1][4]
    if (k == "tse_index" and last_px < 3000) or (k == "otc_index" and last_px > 3000):
        raise ValueError("鉅亨網回傳的數值（%s）不像這個指數，已捨棄" % last_px)
    day = rows[-1][0]
    prev = None
    try:                                              # 昨收：日線裡最後一個『不是今天』的收盤
        dd = _cnyes_call(sym, "D", t1, t1 - 12 * 86400) or _cnyes_call(sym, "D", t1 - 12 * 86400, t1)
        days = sorted((ymd_from_epoch_tw(int(t)), float(c)) for t, c in zip(dd["t"], dd["c"]) if c is not None)
        older = [c for d_, c in days if d_ < day]
        prev = older[-1] if older else None
    except Exception:
        pass
    return {"symbol": sym, "name": code.strip().upper(), "date": day, "prev": prev, "source": "cnyes",
            "bars": [{"s": r[1], "h": r[2], "l": r[3], "c": r[4],"o":r[5]} for r in rows if r[0] == day]}


# ---- 櫃買中心 OpenAPI：上櫃日行情、興櫃行情（證交所即時看盤沒有興櫃）----
TPEX_API = "https://www.tpex.org.tw/openapi/v1/"
TPEX_SOURCES = [                                   # (市場別, 端點)；與 Power Query 範例相同
    ("上櫃", "tpex_mainboard_daily_close_quotes"),
    ("興櫃", "tpex_esb_latest_statistics"),
    ("興櫃", "tpex_esb_daily_close_quotes"),        # 備援：前一個興櫃端點沒資料才會用到
]
TPEX_TTL = 30
T_CODE = ("SecuritiesCompanyCode", "Code", "公司代號", "代號", "證券代號")
T_NAME = ("CompanyName", "Name", "SecuritiesCompanyName", "公司簡稱", "公司名稱", "名稱")
T_DATE = ("Date", "DataDate", "資料日期", "日期")
T_CLOSE = ("Close", "ClosingPrice", "LatestPrice", "LastPrice", "TransactionPrice", "收盤價", "收盤", "成交價", "成交")
T_AVG = ("Average", "AveragePrice", "AvgPrice", "日均價", "均價")
T_OPEN = ("Open", "OpeningPrice", "OpenPrice", "開盤價", "開盤")
T_HIGH = ("High", "Highest", "HighestPrice", "HighPrice", "最高價", "最高")
T_LOW = ("Low", "Lowest", "LowestPrice", "LowPrice", "最低價", "最低")
T_PREV = ("PreviousClose", "PrevClose", "PreviousAveragePrice", "PreviousDayAveragePrice", "前日均價", "昨收")
tpex_cache = {"at": 0.0, "rows": {}, "status": {}}
tpex_lock = threading.Lock()


def _norm(s):
    return re.sub(r"[^0-9a-z\u4e00-\u9fff]", "", str(s).lower())


def _idx(row):
    return {_norm(k): v for k, v in row.items()}


def pick_text(ix, names):
    for n in names:
        v = ix.get(_norm(n))
        if v not in (None, ""):
            return str(v).strip()
    return None


def pick_num(ix, names, pos=False):
    for n in names:
        v = num(ix.get(_norm(n)))
        if v is not None and (not pos or v > 0):
            return v
    return None


def to_ymd(s):
    """民國 1150515 / 115/05/15 / 20260515 → '20260515'"""
    t = re.sub(r"\D", "", str(s or ""))
    if len(t) == 7:
        return "%04d%s" % (int(t[:3]) + 1911, t[3:])
    if len(t) == 8 and int(t[:4]) >= 1911:
        return t
    return None


def tpex_load():
    """回傳 {代號: (市場別, 原始資料列)}；30 秒快取，抓失敗時沿用舊資料"""
    with tpex_lock:
        t = now()
        if tpex_cache["rows"] and t - tpex_cache["at"] < TPEX_TTL:
            return tpex_cache["rows"]
        if not tpex_cache["rows"] and t - tpex_cache["at"] < 10:     # 剛失敗過，10 秒內不重試
            return tpex_cache["rows"]
        rows, status, got_esb = {}, {}, False
        for mkt, ep in TPEX_SOURCES:
            if False:
                status[ep] = "略過（前一個興櫃端點已有資料）"
                continue
            try:
                data = http_json(TPEX_API + ep, headers={"Referer": "https://www.tpex.org.tw/"}, timeout=12)
                n = 0
                for it in data if isinstance(data, list) else []:
                    if not isinstance(it, dict):
                        continue
                    c = pick_text(_idx(it), T_CODE)
                    if c and c.upper() not in rows:
                        rows[c.upper()] = (mkt, it)
                        n += 1
                status[ep] = "ok，%d 筆" % n
                if mkt == "興櫃" and n:
                    got_esb = True
            except Exception as e:
                status[ep] = "失敗：%s" % short(e)
        tpex_cache["at"] = t
        tpex_cache["status"] = status
        if rows:
            old=tpex_cache["rows"]
            merged={c:v for c,v in old.items() if v[0] not in {x[0] for x in rows.values()}}
            merged.update(rows)
            tpex_cache["rows"] = merged
        return tpex_cache["rows"]


def tpex_quote(code):
    """把櫃買中心的日行情轉成證交所 getStockInfo 的欄位格式（前端不用改）；查不到回 None"""
    if kind(code) != "stock":
        return None
    c = code.strip().upper()
    hit = tpex_load().get(c)
    if not hit:
        return None
    mkt, row = hit
    ix = _idx(row)
    close = pick_num(ix, T_CLOSE, pos=True)
    z = close   # 沒有收盤價就用均價（同 Power Query 作法）
    if z is None:
        return None
    op = pick_num(ix, T_OPEN, pos=True)
    hi = pick_num(ix, T_HIGH, pos=True)
    lo = pick_num(ix, T_LOW, pos=True)
    if hi is None or lo is None or not lo <= z <= hi or not to_ymd(pick_text(ix, T_DATE)):
        return None
    prev = pick_num(ix, T_PREV, pos=True)
    if prev is None and close is not None:                               # 上櫃日行情只有漲跌，昨收 = 收盤 − 漲跌
        chg = num(ix.get("change"))
        if chg is not None and close - chg > 0:
            prev = close - chg
    return {"c": c, "n": pick_text(ix, T_NAME) or c, "d": to_ymd(pick_text(ix, T_DATE)),
            "t": "13:30:00", "z": fmt_px(z), "y": fmt_px(prev), "o": fmt_px(op), "h": fmt_px(hi), "l": fmt_px(lo),
            "ex": "tpex", "mkt": mkt, "src": "tpex"}


def tpex_hist(code):
    """沒有分鐘走勢的標的（興櫃、其他來源都查不到的上櫃）：只回一根日 K，強弱關由當日高低收算出"""
    q = tpex_quote(code)
    if not q:
        return None
    d = q["d"]
    if not d:return None
    return {"symbol": "tpex_" + q["c"], "name": q["n"], "cname": q["n"], "mkt": q["mkt"], "source": "tpex",
            "date": "%s-%s-%s" % (d[:4], d[4:6], d[6:8]), "prev": num(q["y"]),"open":num(q.get("o")),
            "bars": [{"s": 13 * 3600 + 30 * 60, "h": float(q["h"]), "l": float(q["l"]), "c": float(q["z"])}],
            "note": "%s沒有逐筆即時報價與分鐘走勢，改用櫃買中心日行情（高低收）計算強弱關，圖上只有單一時點。" % q["mkt"]}


# ---------------------------------------------------------------- 中文股名（背景載入，不擋請求）
# Each market must load independently; a tiny successful response is not a full list.
NAME_SOURCES = [
    ("上市", "https://openapi.twse.com.tw/v1/opendata/t187ap03_L"),
    ("上市", "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL"),
    ("上櫃", "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap03_O"),
    ("上櫃", "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_daily_close_quotes"),
    ("上櫃", "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_quotes"),
    ("興櫃", "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap03_R"),
    ("興櫃", "https://www.tpex.org.tw/openapi/v1/tpex_esb_latest_statistics"),
    ("興櫃", "https://www.tpex.org.tw/openapi/v1/tpex_esb_daily_close_quotes"),
]
ISIN_SOURCES = [(m, "https://isin.twse.com.tw/isin/C_public.jsp?strMode="+mode)
                for m,mode in (("上市","2"),("上櫃","4"),("興櫃","5"))]
# Public mirror of the ISIN list. Data only, never download/execute its scripts.
MIRROR_SOURCES = [(m,"https://raw.githubusercontent.com/changtimwu/twse-dataset/main/"+f)
                  for m,f in (("上市","twse_stock_list.csv"),("上櫃","twse_otc_stocks.csv"),("興櫃","twse_mode_5.csv"))]
CODE_KEYS = ("公司代號","Code","SecuritiesCompanyCode","CompanyCode","SecuritiesCode","SecurityCode","StockCode","StockNo","股票代號","證券代號","代號")
NAME_KEYS = ("公司簡稱","CompanyAbbreviation","CompanyShortName","SecuritiesCompanyName","SecuritiesName","SecurityName","StockName","Name","股票名稱","證券名稱","簡稱","CompanyName","公司名稱","名稱")
# Offline factual code/name snapshot compiled 2026-12-21.
# StockU TWSE/TPEx directories (OGDL 1.0 government data):
# https://stock.uurl.ws/stocks/twse ; https://stock.uurl.ws/stocks/tpex
# ETF directory: https://stock-calculator.net/stocks
# Emerging names: https://leadfuai.com/pages/emerging-stocks
# Emerging codes cross-checked against official ISIN list dated 2026-12-21:
# https://isin.twse.com.tw/isin/e_C_public.jsp?strMode=5
# Deduplicated by code. Offline names are not a live trading-status check.
SNAPSHOT_DATE = "2026-12-21"
SNAPSHOT_ROWS = """00400A	主動國泰動能高息
00401A	主動摩根台灣鑫收
00402A	主動安聯美國科技
00403A	主動統一升級50
00404A	主動聯博動能50
00405A	主動富邦台灣龍耀
00406A	主動中信台灣收益
00407A	主動凱基台灣
00408A	主動第一金優股息
00409A	主動復華全球50
00410A	主動永豐科技趨勢
00411A	主動統一前沿科技
00412A	主動安聯亞半導體
00415A	主動群益核心50
00416A	主動台新臺灣中小
0050	元大台灣50
0051	元大中型100
0052	富邦科技
0053	元大科技市值
0055	元大MSCI金融
0056	元大高股息
0057	富邦摩台
0061	元大寶滬深
006201	元大富櫃50
006203	元大MSCI台灣
006204	永豐臺灣加權
006205	富邦上証
006206	元大上證50
006207	復華滬深
006208	富邦台50
00625K	富邦上証+R
00631L	元大台灣50正2
00632R	元大台灣50反1
00633L	富邦上証正2
00634R	富邦上証反1
00635U	期元大S&P黃金
00636	國泰中國A50
00636K	國泰中國A50+U
00637L	元大滬深300正2
00638R	元大滬深300反1
00639	富邦深100
00640L	富邦日本正2
00641R	富邦日本反1
00642U	期元大S&P石油
00643	群益深証中小
00643K	群益深証中小+R
00645	富邦日本
00646	元大S&P500
00647L	元大S&P500正2
00648R	元大S&P500反1
00650L	復華香港正2
00651R	復華香港反1
00652	富邦印度
00653L	富邦印度正2
00654R	富邦印度反1
00655L	國泰中國A50正2
00656R	國泰中國A50反1
00657	國泰日經225
00657K	國泰日經225+U
00660	元大歐洲50
00661	元大日經225
00662	富邦NASDAQ
00663L	國泰臺灣加權正2
00664R	國泰臺灣加權反1
00665L	富邦恒生國企正2
00666R	富邦恒生國企反1
00668	國泰美國道瓊
00668K	國泰美國道瓊+U
00669R	國泰美國道瓊反1
00670L	富邦NASDAQ正2
00671R	富邦NASDAQ反1
00673R	期元大S&P原油反1
00674R	期元大S&P黃金反1
00675L	富邦臺灣加權正2
00676R	富邦臺灣加權反1
00678	群益那斯達克生技
00679B	元大美債20年
00680L	元大美債20正2
00681R	元大美債20反1
00682U	期元大美元指數
00683L	期元大美元指正2
00684R	期元大美元指反1
00685L	群益臺灣加權正2
00686R	群益臺灣加權反1
00687B	國泰20年美債
00687C	國泰20年美債+櫃U
00688L	國泰20年美債正2
00689R	國泰20年美債反1
00690	兆豐藍籌30
00692	富邦公司治理
00693U	期街口S&P黃豆
00694B	富邦美債1-3年
00695B	富邦美債7-10年
00696B	富邦美債20年
00697B	元大美債7-10
00700	富邦恒生國企
00701	國泰股利精選30
00702	國泰標普低波高息
00703	台新MSCI中國
00706L	期元大S&P日圓正2
00707R	期元大S&P日圓反1
00708L	期元大S&P黃金正2
00709	富邦歐洲
00710B	復華彭博非投等債
00711B	復華彭博新興債
00712	復華富時不動產
00713	元大台灣高息低波
00714	群益道瓊美國地產
00715L	期街口S&P布蘭特油正2
00717	富邦美國特別股
00719B	元大美債1-3
00720B	元大投資級公司債
00722B	群益投資級電信債
00723B	群益投資級科技債
00724B	群益投資級金融債
00725B	國泰投資級公司債
00726B	國泰新興投等債
00727B	國泰優選非投等債
00728	第一金工業30
00730	富邦臺灣優質高息
00731	復華富時高息低波
00733	富邦臺灣中小
00734B	台新JPM新興債
00735	國泰臺韓科技
00736	國泰新興市場
00737	國泰AI機器人
00738U	期元大道瓊白銀
00739	元大MSCI A股
00740B	富邦全球投等債
00741B	富邦全球非投等債
00746B	富邦A級公司債
00749B	凱基新興債10+
00750B	凱基科技債10+
00751B	元大AAA至A公司債
00752	中信中國50
00753L	中信中國50正2
00754B	群益AAA-AA公司債
00755B	群益投資級公用債
00756B	群益投等新興公債
00757	統一FANG+
00758B	復華能源債
00759B	復華製藥債
00760B	復華新興企業債
00761B	國泰A級公司債
00762	元大全球AI
00763U	期街口道瓊銅
00764B	群益25年美債
00768B	復華20年美債
00770	國泰北美科技
00771	元大US高息特別股
00772B	中信高評級公司債
00773B	中信優先金融債
00775B	台新投等債15+
00777B	凱基AAA至A公司債
00778B	凱基金融債20+
00779B	凱基美債25+
00780B	國泰A級金融債
00781B	國泰A級科技債
00782B	國泰A級公用債
00783	富邦中証500
00785B	富邦金融投等債
00786B	元大10年IG銀行債
00787B	元大10年IG醫療債
00788B	元大10年IG電能債
00789B	復華公司債A3
00791B	復華信用債1-5
00792B	群益A級公司債
00795B	中信美國公債20年
00799B	國泰A級醫療債
00830	國泰費城半導體
00834B	第一金金融債10+
00836B	永豐10年A公司債
00838B	永豐7-10年中國債
00840B	凱基IG精選15+
00841B	凱基AAA-AA公司債
00842B	台新美元銀行債
00844B	台新15年IG金融債
00845B	富邦新興投等債
00846B	富邦歐洲銀行債
00848B	中信新興亞洲債
00849B	中信EM主權債0-5
00850	元大臺灣ESG永續
00851	台新全球AI
00852L	國泰美國道瓊正2
00853B	統一美債10年Aa-A
00856B	永豐1-3年美公債
00857B	永豐20年美公債
00858	永豐美國500大
00859B	群益0-1年美債
00860B	群益1-5Y投資級債
00861	元大全球未來通訊
00862B	中信投資級公司債
00863B	中信全球電信債
00864B	中信美國公債0-1
00865B	國泰US短期公債
00867B	台新A-BBB電信債
00870B	元大15年EM主權債
00875	國泰網路資安
00876	元大全球5G
00877	復華中國5G
00878	國泰永續高股息
00881	國泰台灣科技龍頭
00882	中信中國高股息
00884B	中信低碳新興債
00885	富邦越南
00886	永豐美國科技
00887	永豐中國科技50大
00888	永豐台灣ESG
00890B	凱基ESG BBB 債 15+
00891	中信關鍵半導體
00892	富邦台灣半導體
00893	國泰智能電動車
00894	中信小資高價30
00895	富邦未來車
00896	中信綠能及電動車
00897	富邦基因免疫生技
00898	國泰基因免疫革命
00899	FT潔淨能源
00900	富邦特選高股息30
00901	永豐智能車供應鏈
00902	中信電池及儲能
00903	富邦元宇宙
00904	台新臺灣半導體30
00905	FT臺灣SMART
00907	永豐優息存股
00908	富邦入息REITs+
00909	國泰數位支付服務
00910	第一金太空衛星
00911	兆豐洲際半導體
00912	中信臺灣智慧50
00913	兆豐台灣晶圓製造
00915	凱基優選高股息30
00916	國泰全球品牌50
00917	中信特選金融
00918	大華優利高填息30
00919	群益台灣精選高息
00920	富邦ESG綠色電力
00921	兆豐龍頭等權重
00922	國泰台灣領袖50
00923	群益台ESG低碳50
00924	復華S&P500成長
00926	凱基全球菁英55
00927	群益半導體收益
00928	中信上櫃ESG 30
00929	復華台灣科技優息
00930	永豐ESG低碳高息
00931B	統一美債20年
00932	兆豐永續高息等權
00933B	國泰10Y+金融債
00934	中信成長高股息
00935	野村臺灣新科技50
00936	台新永續高息中小
00937B	群益ESG投等債20+
00938	凱基優選30
00939	統一台灣高息動能
00940	元大台灣價值高息
00941	中信上游半導體
00942B	台新美A公司債20+
00943	兆豐電子高息等權
00944	野村趨勢動能高息
00945B	凱基美國非投等債
00946	群益科技高息成長
00947	台新臺灣IC設計
00948B	中信優息投資級債
00949	復華日本龍頭
00950B	凱基A級公司債
00951	台新日本半導體
00952	凱基台灣AI50
00953B	群益優選非投等債
00954	中信日本半導體
00955	中信日本商社
00956	中信日經高股息
00957B	兆豐US優選投等債
00958B	永豐ESG銀行債15+
00959B	大華投等美債15Y+
00960	野村全球航運龍頭
00961	FT臺灣永續高息
00962	台新AI優息動能
00963	中信全球高股息
00964	中信亞太高股息
00965	元大航太防衛科技
00966B	統一ESG投等債15+
00967B	元大優息美債
00968B	元大優息投等債
00969B	元大零息超長美債
00970B	台新BBB投等債20+
00971	野村美國研發龍頭
00972	野村日本動能高息
009800	中信NASDAQ
009801	中信美國創新科技
009802	富邦旗艦50
009803	玉山市值動能50
009804	聯邦台精彩50
009805	台新美國電力基建
009806	台新標普500
009807	台新標普科技精選
009808	華南永昌優選50
009809	富邦淨零ESG50
00980A	主動野村臺灣優選
00980B	台新特選IG債10+
00980D	主動聯博投等入息
00980T	平衡凱基美國TOP
009810	玉山全球藍籌100
009811	統一美國50
009812	野村日本東證
009813	貝萊德標普卓越50
009814	富邦標普500
009815	大華美國MAG7+
009816	凱基台灣TOP50
009817	國泰日本不動產
009818	華南永昌NASDAQxT
009819	中信數據及電力
00981A	主動統一台股增長
00981B	第一金優選非投債
00981D	主動中信非投等債
00981T	平衡凱基雙核收息
009820	元大納斯達克精選
009821	野村稀土關鍵資源
009822	華南永昌未來金融
009823	群益S&P500
009824	群益美國科技巨頭
009825	聯邦美國金融創新
009826	貝萊德世界股票
009827	玉山未來全球算力
009828	中信台日韓PCB
009829	大華韓國KOSPI50
00982A	主動群益台灣強棒
00982B	FT投資級債20+
00982D	主動富邦動態入息
00982T	平衡兆豐台美動能
009831	FT核心AI電力算力
009832	兆豐美國黃金
00983A	主動中信ARK創新
00983B	大華優利美公債20
00983D	主動富邦複合收益
00984A	主動安聯台灣高息
00984B	大華優利美A債15
00984D	主動聯博全球非投
00985A	主動野村台灣50
00985B	群益ESG投等債0-5
00985D	主動貝萊德優投等
00986A	主動台新龍頭成長
00986B	FT金融債10+
00986D	主動復華金融債息
00987A	主動台新優勢成長
00987B	野村10+澳洲公債
00987D	主動統一美債量化
00988A	主動統一全球創新
00988B	玉山嚴選非投債
00989A	主動摩根美國科技
00989B	台新美國非投等債
00990A	主動元大AI新經濟
00990B	國泰收益非投等債
00991A	主動復華未來50
00991B	貝萊德A級公司債
00992A	主動群益科技創新
00992B	街口優息非投債
00993A	主動安聯台灣
00994A	主動第一金台股優
00995A	主動中信台灣卓越
00996A	主動兆豐台灣豐收
00997A	主動群益美國增長
00998A	主動復華金融股息
00999A	主動野村臺灣高息
1101	台泥
1102	亞泥
1103	嘉泥
1104	環泥
1108	幸福
1109	信大
1110	東泥
1201	味全
1203	味王
1210	大成
1213	大飲
1215	卜蜂
1216	統一
1217	愛之味
1218	泰山
1219	福壽
1220	台榮
1225	福懋油
1227	佳格
1229	聯華
1231	聯華食
1232	大統益
1233	天仁
1234	黑松
1235	興泰
1236	宏亞
1240	茂生農經
1256	鮮活果汁-KY
1259	安心
1260	富味鄉
1264	德麥
1268	漢來美食
1269	乾杯
1271	晨暉生技
1293	利統
1294	漢田生技
1295	生合
1301	台塑
1303	南亞
1304	台聚
1305	華夏
1307	三芳
1308	亞聚
1309	台達化
1310	台苯
1312	國喬
1313	聯成
1314	中石化
1315	達新
1316	上曜
1319	東陽
1321	大洋
1323	永裕
1324	地球
1325	恆大
1326	台化
1336	台翰
1337	再生-KY
1338	廣華-KY
1339	昭輝
1340	勝悅-KY
1341	富林-KY
1342	八貫
1343	旭東環保
1402	遠東新
1409	新纖
1410	南染
1413	宏洲
1414	東和
1416	廣豐
1417	嘉裕
1418	東華
1419	新紡
1423	利華
1432	大魯閣
1434	福懋
1435	中福
1436	華友聯
1437	勤益控
1438	三地開發
1439	雋揚
1440	南紡
1441	大東
1442	名軒
1443	立益物流
1444	力麗
1445	大宇
1446	宏和
1447	力鵬
1449	佳和
1451	年興
1452	宏益
1453	大將
1454	台富
1455	集盛
1456	怡華
1457	宜進
1459	聯發
1460	宏遠
1463	強盛新
1464	得力
1465	偉全
1466	聚隆
1467	南緯
1468	昶和
1470	大統新創
1471	首利
1472	三洋實業
1473	台南
1474	弘裕
1475	業旺
1476	儒鴻
1477	聚陽
1480	東盟開發
1503	士電
1504	東元
1506	正道
1512	瑞利
1513	中興電
1514	亞力
1515	力山
1516	川飛
1517	利奇
1519	華城
1521	大億
1522	堤維西
1524	耿鼎
1525	江申
1526	日馳
1527	鑽全
1528	恩德
1529	樂事綠能
1530	亞崴
1531	高林股
1532	勤美
1533	車王電
1535	中宇
1536	和大
1537	廣隆
1538	正峰
1539	巨庭
1540	喬福
1541	錩泰
1558	伸興
1560	中砂
1563	巧新
1565	精華
1568	倉佑
1569	濱川
1570	力肯
1580	新麥
1582	信錦
1583	程泰
1584	精剛
1586	和勤
1587	吉茂
1589	永冠-KY
1590	亞德客-KY
1591	駿吉-KY
1593	祺驊
1594	日高
1595	川寶
1597	直得
1598	岱宇
1599	宏佳騰
1603	華電
1604	聲寶
1605	華新
1608	華榮
1609	大亞
1611	中電
1612	宏泰
1614	三洋電
1615	大山
1616	億泰
1617	榮星
1618	合機
1623	大東電
1626	艾美特-KY
1702	南僑
1707	葡萄王
1708	東鹼
1709	和益
1710	東聯
1711	永光
1712	興農
1713	國化
1714	和桐
1717	長興
1718	中纖
1720	生達
1721	國慶科技
1722	台肥
1723	中碳
1725	元禎
1726	永記
1727	中華化
1730	花仙子
1731	美吾華
1732	毛寶
1733	五鼎
1734	杏輝
1735	日勝化
1736	喬山
1737	臺鹽
1742	台蠟
1752	南光
1760	寶齡富錦
1762	中化生
1773	勝一
1776	展宇
1777	生泰
1780	立弘
1781	合世
1783	和康生
1784	訊聯
1785	光洋科
1786	科妍
1788	杏昌
1789	神隆
1795	美時
1796	金穎生技
1799	易威
1802	台玻
1805	寶徠
1806	冠軍
1808	潤隆
1809	中釉
1810	和成
1813	寶利徠
1815	富喬
1817	凱撒衛
1903	士紙
1904	正隆
1905	華紙
1906	寶隆
1907	永豐餘
1909	榮成
2002	中鋼
2006	東和鋼鐵
2007	燁興
2008	高興昌
2009	第一銅
2010	春源
2012	春雨
2013	中鋼構
2014	中鴻
2015	豐興
2017	官田鋼
2020	美亞
2022	聚亨
2023	燁輝
2024	志聯
2025	千興
2027	大成鋼
2028	威致
2029	盛餘
2030	彰源
2031	新光鋼
2032	新鋼
2033	佳大
2034	允強
2035	唐榮公司
2038	海光
2049	上銀
2059	川湖
2061	風青
2062	橋椿
2063	世鎧精密
2064	晉椿
2065	世豐
2066	世德
2067	嘉鋼
2069	運錩
2070	精湛
2071	震南鐵
2072	世紀能源
2073	雄順
2101	南港
2102	泰豐
2103	台橡
2104	國際中橡
2105	正新
2106	建大
2107	厚生
2108	南帝
2109	華豐
2114	鑫永銓
2115	六暉-KY
2201	裕隆
2204	中華
2206	三陽工業
2207	和泰車
2208	台船
2211	長榮鋼
2221	大甲
2227	裕日車
2228	劍麟
2230	泰茂
2231	為升
2233	宇隆
2235	謚源
2236	百達-KY
2237	華德動能-創
2239	英利-KY
2241	艾姆勒
2243	宏旭-KY
2245	詠勝昌
2247	汎德永業
2248	華勝-KY
2249	湧盛
2250	IKKA-KY
2252	為昇科
2254	巨鎧精密-創
2255	凱銳光電
2256	歐特明
2258	鴻華先進-創
2301	光寶科
2302	麗正
2303	聯電
2305	全友
2308	台達電
2312	金寶
2313	華通
2314	台揚
2316	楠梓電
2317	鴻海
2321	東訊
2323	中環
2324	仁寶
2327	國巨*
2328	廣宇
2329	華泰
2330	台積電
2331	精英
2332	友訊
2337	旺宏
2338	光罩
2340	台亞
2342	茂矽
2344	華邦電
2345	智邦
2347	聯強
2348	海悅
2349	錸德
2351	順德
2352	佳世達
2353	宏碁
2354	鴻準
2355	敬鵬
2356	英業達
2357	華碩
2359	所羅門
2360	致茂
2362	藍天
2363	矽統
2364	倫飛
2365	昆盈
2367	燿華
2368	金像電
2369	菱生
2371	大同
2373	震旦行
2374	佳能
2375	凱美
2376	技嘉
2377	微星
2379	瑞昱
2380	虹光
2382	廣達
2383	台光電
2385	群光
2387	精元
2388	威盛
2390	云辰
2392	正崴
2393	億光
2395	研華
2397	友通
2399	映泰
2401	凌陽
2402	毅嘉
2404	漢唐
2405	輔信
2406	國碩
2408	南亞科
2409	友達
2412	中華電
2413	環科
2414	精技
2415	錩新
2417	圓剛
2419	仲琦
2420	新巨
2421	建準
2423	固緯
2424	隴華
2425	承啟
2426	鼎元
2427	三商電
2428	興勤
2429	銘旺科
2430	燦坤
2431	聯昌
2432	倚天酷碁-創
2433	互盛電
2434	統懋
2436	偉詮電
2438	翔耀
2439	美律
2440	太空梭
2441	超豐
2442	新美齊
2444	兆勁
2449	京元電子
2450	神腦
2451	創見
2453	凌群
2454	聯發科
2455	全新
2457	飛宏
2458	義隆
2459	敦吉
2460	建通
2461	光群雷
2462	良得電
2464	盟立
2465	麗臺
2466	冠西電
2467	志聖
2468	華經
2471	資通
2472	立隆電
2474	可成
2476	鉅祥
2477	美隆電
2478	大毅
2480	敦陽科
2481	強茂
2482	連宇
2483	百容
2484	希華
2485	兆赫
2486	一詮
2488	漢平
2489	瑞軒
2491	吉祥全
2492	華新科
2493	揚博
2495	普安
2496	卓越
2497	怡利電
2498	宏達電
2501	國建
2504	國產
2505	國揚
2506	太設
2509	全坤建
2511	太子
2514	龍邦
2515	中工
2516	新建
2520	冠德
2524	京城
2527	宏璟
2528	皇普
2530	華建
2534	宏盛
2535	達欣工
2536	宏普
2537	聯上發
2538	基泰
2539	櫻花建
2540	愛山林
2542	興富發
2543	皇昌
2545	皇翔
2546	根基
2547	日勝生
2548	華固
2596	綠意
2597	潤弘
2601	益航
2603	長榮
2605	新興
2606	裕民
2607	榮運
2608	嘉里大榮
2609	陽明
2610	華航
2611	志信
2612	中航
2613	中櫃
2614	東森
2615	萬海
2616	山隆
2617	台航
2618	長榮航
2630	亞航
2633	台灣高鐵
2634	漢翔
2636	台驊控股
2637	慧洋-KY
2640	大車隊
2641	正德
2642	宅配通
2643	捷迅
2644	中信造船
2645	長榮航太
2646	星宇航空
2701	萬企
2702	華園
2704	國賓
2705	六福
2706	第一店
2707	晶華
2712	遠雄來
2718	全心投控
2719	燦星旅
2722	夏都
2723	美食-KY
2724	藝舍-KY
2726	雅茗-KY
2727	王品
2729	瓦城
2731	雄獅
2732	六角
2734	易飛網
2736	富野
2739	寒舍
2740	華軒
2741	老四川
2743	山富
2745	五福
2748	雲品
2751	王座
2752	豆府
2753	八方雲集
2754	亞洲藏壽司
2755	揚秦
2756	聯發國際
2758	路易莎咖啡
2761	橘焱胡同
2762	世界健身-KY
2801	彰銀
2812	台中銀
2816	旺旺保
2820	華票
2832	台產
2834	臺企銀
2836	高雄銀
2838	聯邦銀
2845	遠東銀
2849	安泰銀
2850	新產
2851	中再保
2852	第一保
2855	統一證
2880	華南金
2881	富邦金
2882	國泰金
2883	凱基金
2884	玉山金
2885	元大金
2886	兆豐金
2887	台新新光金
2889	國票金
2890	永豐金
2891	中信金
2892	第一金
2897	王道銀行
2901	欣欣
2903	遠百
2904	匯僑
2905	三商
2906	高林
2908	特力
2910	統領
2911	麗嬰房
2912	統一超
2913	農林
2915	潤泰全
2916	滿心
2923	鼎固-KY
2924	宏太-KY
2926	誠品生活
2929	淘帝-KY
2937	集雅社
2938	床的世界
2939	永邑-KY
2940	歐都納
2941	米斯特
2942	京站
2945	三商家購
2947	振宇五金
2948	寶陞
2949	欣新網
3002	歐格
3003	健和興
3004	豐達科
3005	神基
3006	晶豪科
3008	大立光
3010	華立
3011	今皓
3013	晟銘電
3014	聯陽
3015	全漢
3016	嘉晶
3017	奇鋐
3018	隆銘綠能
3019	亞光
3021	鴻名
3022	威強電
3023	信邦
3024	憶聲
3025	星通
3026	禾伸堂
3027	盛達
3028	增你強
3029	零壹
3030	德律
3031	佰鴻
3032	偉訓
3033	威健
3034	聯詠
3035	智原
3036	文曄
3037	欣興
3038	全台
3040	遠見
3041	揚智
3042	晶技
3043	科風
3044	健鼎
3045	台灣大
3046	建碁
3047	訊舟
3048	益登
3049	精金
3050	鈺德
3051	力特
3052	夆典
3054	立萬利
3055	蔚華科
3056	富華新
3057	喬鼎
3058	立德
3059	華晶科
3060	銘異
3062	建漢
3064	泰偉
3066	李洲
3067	全域
3071	協禧
3073	天方能源
3078	僑威
3081	聯亞
3083	網龍
3085	新零售
3086	華義*
3088	艾訊
3090	日電貿
3092	鴻碩
3093	港建*
3094	聯傑
3095	及成
3097	拍檔
3105	穩懋
3114	好德
3115	富榮綱
3117	年程
3118	進階
3122	笙泉
3128	昇銳
3130	一零四
3131	弘塑
3135	凌航
3138	耀登
3141	晶宏
3147	大綜
3149	正達
3150	鈺寶-創
3152	璟德
3158	嘉實
3162	精確
3163	波若威
3164	景岳
3167	大量
3168	眾福科
3169	亞信
3171	炎洲流通
3176	基亞
3178	公準
3184	微邦
3188	鑫龍騰
3189	景碩
3191	雲嘉南
3194	圓方科技
3205	佰研
3206	志豐
3207	耀勝
3209	全科
3211	順達
3213	茂訊
3217	優群
3218	大學光
3219	倚強科
3221	台嘉碩
3224	三顧
3226	龍鋒
3227	原相
3228	金麗科
3229	晟鈦
3230	錦明
3231	緯創
3232	昱捷
3234	光環
3236	千如
3252	海灣
3257	虹冠電
3259	鑫創
3260	威剛
3264	欣銓
3265	台星科
3266	昇陽
3268	海德威
3272	東碩
3276	宇環
3284	太普高
3285	微端
3287	廣寰科
3288	點晶
3289	宜特
3290	東浦
3293	鈊象
3294	英濟
3296	勝德
3297	杭特
3303	岱稜
3305	昇貿
3306	鼎天
3308	聯德
3310	佳穎
3311	閎暉
3312	弘憶股
3313	斐成
3317	尼克森
3321	同泰
3322	建舜電
3323	加百裕
3324	雙鴻
3325	旭品
3332	幸康
3338	泰碩
3339	泰谷
3346	麗清
3349	寶德
3354	律勝
3356	奇偶
3357	臺慶科
3360	尚立
3362	先進光
3363	上詮
3372	典範
3373	熱映
3374	精材
3376	新日興
3379	彬台
3380	明泰
3388	崇越電
3390	旭軟
3402	漢科
3406	玉晶光
3413	京鼎
3416	融程電
3419	譁裕
3430	奇鈦科
3432	台端
3434	哲固
3437	榮創
3438	類比科
3441	聯一光電
3443	創意
3444	利機
3447	展達
3450	聯鈞
3455	由田
3465	進泰電子
3466	德晉
3467	台灣精材
3473	智通聯網
3479	安勤
3481	群創
3483	力致
3484	崧騰
3485	敘豐
3489	長耀地產
3490	單井
3491	昇達科
3492	長盛
3494	誠研
3498	陽程
3499	環天科
3501	維熹
3504	揚明光
3508	位速
3511	矽瑪
3512	皇龍
3515	華擎
3516	亞帝歐
3518	柏騰
3520	華盈
3521	台鋼建設
3522	御嵿
3523	迎輝
3526	凡甲
3527	聚積
3528	安馳
3529	力旺
3530	晶相光
3531	先益
3532	台勝科
3533	嘉澤
3535	晶彩科
3537	堡達
3540	曜越
3541	西柏
3543	州巧
3545	敦泰
3546	宇峻
3548	兆利
3550	聯穎
3551	世禾
3552	同致
3555	博士旺
3556	禾瑞亞
3557	嘉威
3558	神準
3563	牧德
3564	其陽
3567	逸昌
3570	大塚
3576	聯合再生
3577	泓格
3580	友威科
3581	博磊
3583	辛耘
3585	聯致
3587	閎康
3588	通嘉
3591	艾笛森
3592	瑞鼎
3593	力銘
3594	磐儀
3595	山太士
3596	智易
3597	映興
3603	建祥國際
3605	宏致
3607	谷崧
3609	三一東林
3611	鼎翰
3615	安可
3617	碩天
3622	洋華
3623	富晶通
3624	光頡
3625	西勝
3628	盈正
3629	地心引力
3630	新鉅科
3631	晟楠
3632	研勤
3633	云光
3644	凌嘉科
3645	達邁
3646	艾恩特
3652	精聯
3653	健策
3661	世芯-KY
3663	鑫科
3664	安瑞-KY
3665	貿聯-KY
3666	光耀
3669	圓展
3672	康聯訊
3673	TPK-KY
3675	德微
3678	聯享
3679	新至陞
3680	家登
3684	榮昌
3685	元創精密
3686	達能
3687	歐買尬
3689	湧德
3691	碩禾
3693	營邦
3694	海華
3701	大眾控
3702	大聯大
3703	欣陸
3704	合勤控
3705	永信
3706	神達
3707	漢磊
3708	上緯控股
3709	鑫聯大投控
3710	連展投控
3711	日月光投控
3712	永崴投控
3713	新晶投控
3714	富采
3715	定穎投控
3716	中化控股
3717	聯嘉投控
3718	中光電投控
4102	永日
4104	佳醫
4105	東洋
4106	雃博
4107	邦特
4108	懷特
4109	加捷生醫
4111	濟生
4113	聯上
4114	健喬
4115	善德生技
4116	明基醫
4117	普生
4119	旭富
4120	友華
4121	優盛
4123	晟德
4126	太醫
4127	天良
4128	中天
4129	聯合
4131	浩泰
4133	亞諾法
4137	麗豐-KY
4138	曜亞
4139	馬光-KY
4142	國光生
4147	中裕
4148	全宇生技-KY
4153	鈺緯
4154	樂威科-KY
4155	訊映
4157	太景*-KY
4160	訊聯基因
4161	聿新科
4162	智擎
4163	鐿鈦
4164	承業醫
4166	友霖
4167	松瑞藥
4168	醣聯
4169	泰宗
4170	鑫品生醫
4171	瑞基
4172	因華
4173	久裕
4174	浩鼎
4175	杏一
4178	永笙-KY
4183	福永生技
4186	尖端醫
4188	安克
4190	佐登-KY
4192	杏國
4194	禾生技
4195	基米-創
4197	暐世
4198	欣大健康
4205	中華食
4207	環泰
4303	信立
4304	勝昱
4305	世坤
4306	炎洲
4401	東隆興
4402	郡都開發
4406	新昕纖
4413	飛寶企業
4414	如興
4416	三圓
4417	金洲
4419	皇家美食
4420	光明
4426	利勤
4430	耀億
4431	敏成健康
4432	銘旺實
4433	興采
4438	廣越
4439	冠星-KY
4440	宜新實業
4441	振大環球
4442	竣邦-KY
4502	健信
4503	金雨
4506	崇友
4510	高鋒
4513	福裕
4523	永彰
4526	東台
4527	方方土霖
4528	江興鍛
4529	淳紳
4530	天意能創
4532	瑞智
4533	協易機
4534	慶騰
4535	至興
4536	拓凱
4537	旭東
4538	大詠城
4540	全球傳動
4541	晟田
4542	科嶠
4543	萬在
4544	春日
4545	銘鈺
4548	名超
4549	桓達
4550	長佳
4551	智伸科
4552	力達-KY
4553	盛復
4554	橙的
4555	氣立
4556	旭然
4557	永新-KY
4558	寶緯
4559	久裕興
4560	強信-KY
4561	健椿
4562	穎漢
4563	百德
4564	元翎
4565	宏偉
4566	時碩工業
4568	科際精密
4569	六方科-KY
4570	傑生
4571	鈞興-KY
4572	駐龍
4573	高明鐵
4575	銓寶
4576	大銀微系統
4577	達航科技
4580	捷流閥業
4581	光隆精密-KY
4582	聚恆-創
4583	台灣精銳
4584	君帆
4585	達明
4587	寶元數控
4588	玖鼎電力
4589	碩陽電機
4590	富田-創
4609	唐鋒
4702	中美實
4706	大恭
4707	磐亞
4711	永純
4714	永捷
4716	大立
4720	德淵
4721	美琪瑪
4722	國精化
4724	宣捷幹細胞
4726	永昕
4728	雙美
4729	熒茂
4732	彥臣
4735	豪展
4736	泰博
4737	華廣
4738	大同精化
4739	康普
4741	泓瀚
4743	合一
4744	皇將
4745	合富-KY
4746	台耀
4747	強生*
4749	新應材
4754	國碳科
4755	三福化
4760	勤凱科技
4763	材料*-KY
4764	雙鍵
4765	磐采
4766	南寶
4767	誠泰科技
4768	晶呈科技
4770	上品
4771	望隼
4772	台特化
4804	大略-KY
4806	桂田文創
4807	日成-KY
4903	聯光通
4904	遠傳
4905	台聯電
4906	正文
4907	富宇
4908	前鼎
4909	新復興
4911	德英
4912	聯德控股-KY
4915	致伸
4916	事欣科
4919	新唐
4923	力士
4924	欣厚-KY
4925	智微
4927	泰鼎-KY
4930	燦星網
4931	新盛力
4933	友輝
4934	太極
4935	茂林-KY
4938	和碩
4939	亞電
4942	嘉彰
4943	康控-KY
4946	辣椒
4949	有成精密
4950	金耘國際
4951	精拓科
4952	凌通
4953	緯致
4956	光鋐
4958	臻鼎-KY
4960	誠美材
4961	天鈺
4966	譜瑞-KY
4967	十銓
4968	立積
4971	IET-KY
4972	湯石照明
4973	廣穎電通
4974	亞泰
4976	佳凌
4977	眾達-KY
4979	華星光
4980	佐臻
4989	榮科
4991	環宇-KY
4994	傳奇
4995	晶達
4999	鑫禾
5007	三星
5009	榮剛
5011	久陽
5013	強新
5014	建錩
5015	華祺
5016	松和
5201	凱衛
5202	力新
5203	訊連
5205	中茂
5206	坤悅
5209	新鼎
5210	寶碩
5211	蒙恬
5212	凌網
5213	亞昕
5215	科嘉-KY
5220	萬達光電
5222	全訊
5223	安力-KY
5225	東科-KY
5227	立凱-KY
5228	鈺鎧
5230	雷笛克光學
5234	達興材料
5235	金運
5236	凌陽創新
5240	建騰
5243	乙盛-KY
5244	弘凱
5245	智晶
5246	勵威
5248	景傳
5251	天鉞電
5254	欣訊科技
5258	虹堡
5262	立達
5263	智崴
5267	龍翩
5269	祥碩
5271	紘通
5272	笙科
5274	信驊
5276	達輝-KY
5278	尚凡*
5283	禾聯碩
5284	jpp-KY
5285	界霖
5287	數字
5288	豐祥-KY
5289	宜鼎
5291	邑昇
5292	華懋
5297	廣化
5299	杰力
5301	寶得利
5302	太欣
5306	桂盟
5309	系統電
5310	天剛
5312	寶島科
5314	世紀*
5315	光聯
5321	美而快
5324	士開
5328	華容
5340	建榮
5344	立衛
5345	馥鴻
5347	世界
5348	正能量智能
5351	鈺創
5353	台林
5355	佳總
5356	協益
5364	力麗店
5381	光譜
5386	青雲
5388	中磊
5392	能率
5398	慕康生醫
5403	中菲
5410	國眾
5425	台半
5426	振發
5432	新門
5434	崇越
5438	東友
5439	高技
5443	均豪
5450	南良
5452	佶優
5455	昇益
5457	宣德
5460	同協
5464	霖宏
5465	富驊
5468	凱鈺
5469	瀚宇博
5471	松翰
5474	聰泰
5475	德宏
5478	智冠
5481	新華
5483	中美晶
5484	慧友
5487	通泰
5488	松普
5489	彩富
5490	同亨
5493	三聯
5498	凱崴
5508	永信建
5511	德昌
5512	力麒
5514	三豐
5515	建國
5516	雙喜
5519	隆大
5520	力泰
5521	工信
5522	遠雄
5523	豐謙
5525	順天
5529	鉅陞
5530	龍巖
5531	鄉林
5533	皇鼎
5534	長虹
5536	聖暉*
5538	東明-KY
5543	桓鼎-KY
5546	永固-KY
5547	久舜
5548	安倉
5601	台聯櫃
5603	陸海
5604	中連
5607	遠雄港
5608	四維航
5609	中菲行
5701	劍湖山
5703	亞都麗緻
5704	老爺知
5706	鳳凰
5859	遠壽
5863	瑞興銀
5864	致和證
5871	中租-KY
5876	上海商銀
5878	台名
5880	合庫金
5902	德記
5903	全家
5904	寶雅*
5905	南仁湖
5906	台南-KY
5907	大洋-KY
6005	群益證
6015	宏遠證
6016	康和證
6020	大展證
6021	美好證
6023	元大期貨
6024	群益期
6026	福邦證
6027	德信
6028	公勝保經
6035	悠遊卡
6101	寬魚國際
6103	合邦
6104	創惟
6108	競國
6109	亞元
6111	光聚晶電
6112	邁達特
6113	亞矽
6114	久威
6115	鎰勝
6116	彩晶
6117	迎廣
6118	建達
6120	達運
6121	新普
6122	擎邦
6123	上奇
6124	業強
6125	廣運
6126	信音
6127	九豪
6128	上福
6129	普誠
6130	上亞科技
6133	金橋
6134	萬旭
6136	富爾特
6138	茂達
6139	亞翔
6140	訊達電腦
6141	柏承
6142	友勁
6143	振曜
6144	得利影
6146	耕興
6147	頎邦
6148	驊宏資
6150	撼訊
6151	晉倫
6152	百一
6153	嘉聯益
6154	順發
6155	鈞寶
6156	松上
6158	禾昌
6160	欣技
6161	捷波
6163	華電網
6164	華興
6165	浪凡
6166	凌華
6167	久正
6168	宏齊
6169	昱泉
6170	統振
6171	大城地產
6173	信昌電
6174	安碁
6175	立敦
6176	瑞儀
6177	達麗
6179	亞通
6180	橘子
6182	合晶
6183	關貿
6184	大豐電
6185	幃翔
6186	新潤
6187	萬潤
6188	廣明
6189	豐藝
6190	萬泰科
6191	精成科
6192	巨路
6194	育富
6195	詩肯
6196	帆宣
6197	佳必琪
6198	瑞築
6199	天品
6201	亞弘電
6202	盛群
6203	海韻電
6204	艾華
6205	詮欣
6206	飛捷
6207	雷科
6208	日揚
6209	今國光
6210	慶生
6212	理銘
6213	聯茂
6214	精誠
6215	和椿
6216	居易
6217	中探針
6218	豪勉
6219	富旺
6220	岳豐
6221	晉泰
6222	立軒
6223	旺矽
6224	聚鼎
6225	天瀚
6226	光鼎
6227	茂綸
6228	全譜
6229	研通
6230	尼得科超眾
6231	系微
6233	旺玖
6234	高僑
6235	華孚
6236	中湛
6237	驊訊
6239	力成
6240	松崗
6241	鑫永洋
6242	立康
6243	迅杰
6244	茂迪
6245	立端
6246	臺龍
6248	沛波
6257	矽格
6259	百徽
6261	久元
6263	普萊德
6264	富裔
6265	方土昶
6266	泰詠
6269	台郡
6270	倍微
6271	同欣電
6272	驊陞
6274	台燿
6275	元山
6276	安鈦克
6277	宏正
6278	台表科
6279	胡連
6281	全國電
6282	康舒
6283	淳安
6284	佳邦
6285	啟碁
6290	良維
6291	沛亨
6292	迅德
6294	智基
6405	悅城
6407	相互
6409	旭隼
6411	晶焱
6412	群電
6414	樺漢
6415	矽力*-KY
6416	瑞祺電通
6417	韋僑
6418	詠昇
6419	京晨科
6423	億而得
6425	易發
6426	統新
6428	淘米
6431	光麗-KY
6432	今展科
6434	達輝光電
6435	大中
6438	迅得
6441	廣錠
6442	光聖
6443	元晶
6446	藥華藥
6449	鈺邦
6451	訊芯-KY
6456	GIS-KY
6461	益得
6462	神盾
6464	台數科
6465	威潤
6467	泰合
6469	大樹
6470	宇智
6472	保瑞
6473	美賣
6474	維夫拉克控股
6475	智賦科
6477	安集
6482	弘煜科
6483	原創生醫
6485	點序
6486	互動
6488	環球晶
6491	晶碩
6492	生華科
6493	雷虎生
6494	九齊
6496	科懋
6498	久禾光
6499	益安
6504	南六
6505	台塑化
6506	雙邦
6508	惠光
6509	聚和
6510	精測
6512	啟發電
6515	穎崴
6516	勤崴國際
6517	保勝光學
6518	康科特
6523	達爾膚
6525	捷敏-KY
6526	達發
6527	明達醫
6530	創威
6531	愛普*
6532	瑞耘
6533	晶心科
6534	正瀚-創
6535	順藥
6536	碩豐
6538	倉和
6539	麗彤
6541	泰福-KY
6542	隆中
6543	普惠醫工
6546	正基
6547	高端疫苗
6548	長科*
6549	景凱
6550	北極星藥業-KY
6552	易華電
6555	榮炭
6556	勝品
6558	興能高
6559	研晶
6560	欣普羅
6561	是方
6563	映智
6564	安特羅
6565	物聯
6568	宏觀
6569	醫揚
6570	維田
6572	博錸
6573	虹揚-KY
6574	霈方
6576	逸達
6577	勁豐
6578	達邦蛋白
6579	研揚
6580	台睿
6581	鋼聯
6582	申豐
6583	友松
6584	南俊國際
6585	鼎基
6586	醣基
6588	東典光電
6589	台康生技
6590	普鴻
6591	動力-KY
6592	和潤企業
6593	台灣銘板
6595	光禹國際
6596	寬宏藝術
6597	立誠
6598	ABC-KY
6599	普達系統
6603	富強鑫
6604	儒億
6605	帝寶
6606	建德工業
6609	瀧澤科
6610	安成生技
6612	奈米醫材
6613	朋億*
6614	資拓宏宇
6615	慧智
6616	特昇-KY
6617	共信-KY
6620	漢達
6621	華宇藥
6622	百聿數碼
6623	施吉生技
6624	萬年清
6625	必應
6629	泰金-KY
6634	欣耀
6637	醫影
6638	沅聖
6639	源大環能
6640	均華
6641	基士德-KY
6642	富致
6643	M31
6645	金萬林-創
6648	斯其大
6649	台生材
6650	帝圖
6651	全宇昕
6654	天正國際
6655	科定
6657	華安
6658	聯策
6659	天明製藥
6660	厚美德
6661	威健生技
6662	樂斯科
6664	群翊
6665	康聯生醫
6666	羅麗芬-KY
6667	信紘科
6668	中揚光
6669	緯穎
6670	復盛應用
6671	三能-KY
6672	騰輝電子-KY
6673	和詮
6674	鋐寶科技
6676	祥翊
6677	瑩碩生技
6679	鈺太
6680	鑫創電子
6682	華旭先進
6683	雍智科技
6684	安格
6689	伊雲谷
6690	安碁資訊
6691	洋基工程
6692	進能服
6693	廣閎科
6695	芯鼎
6696	仁新
6697	東捷資訊
6698	旭暉應材
6703	軒郁
6704	國璽幹細胞
6705	振躍精密
6706	惠特
6707	富基電通
6708	天擎
6709	昱厚生技
6712	長聖
6715	嘉基
6716	應廣
6719	力智
6720	久昌
6721	信實
6722	輝創
6723	傑智環境
6725	矽科宏晟
6727	亞泰金屬
6728	上洋
6729	機光科技
6730	常廣
6732	昇佳電子
6733	博晟生醫
6734	安盛生
6735	美達科技
6737	秀育
6738	鼎恒
6739	竹陞科技
6741	91APP*-KY
6742	澤米
6743	安普新
6744	豐技生技
6748	亞果生醫
6750	泰創工程
6751	智聯服務
6752	叡揚
6753	龍德造船
6754	匯僑設計
6755	連鋐科技
6756	威鋒電子
6757	台灣虎航
6758	冠亞
6761	穩得
6762	達亞
6763	綠界科技*
6767	台微醫
6768	志強-KY
6770	力積電
6771	平和環保-創
6775	穎台科技
6776	展碁國際
6780	學習王
6781	AES-KY
6782	視陽
6784	天凱科技
6785	昱展新藥
6786	芯測
6787	晶瑞光
6788	華景電
6789	采鈺
6790	永豐實
6791	虎門科技
6792	詠業
6793	天力離岸
6794	向榮生技
6796	晉弘
6797	圓點奈米
6798	展逸
6799	來頡
6803	崑鼎
6804	明係
6805	富世達
6807	峰源-KY
6808	三鼎生技
6810	新穎生醫
6811	宏碁資訊
6812	梭特
6814	路迦生醫
6815	晶鑽生醫
6816	捷智商訊
6817	溫士頓
6818	連騰
6819	眾智
6820	連訊
6821	聯寶
6823	濾能
6825	和暢科技
6826	和淞
6827	巨生醫
6829	千附精密
6830	汎銓
6831	邁科
6832	金鼎科
6833	太康精密
6834	天二科技
6835	圓裕
6838	台新藥
6839	開陽能源
6840	東研信超
6841	長佳智能
6842	瑞宇
6843	進典
6844	諾貝兒
6846	綠茵
6847	普瑞博
6848	拉法醫
6849	奇鼎科技
6850	光鼎生技
6854	錼創科技-KY創
6855	數泓科
6856	鑫傳
6857	宏碁智醫
6858	愛比科技
6859	伯特光
6861	睿生光電
6862	三集瑞-KY
6863	永道-KY
6864	元樟生技
6865	偉康科技
6867	坦德科技
6868	采威國際
6869	雲豹能源
6870	騰雲
6872	浩宇生醫
6873	泓德能源
6874	倍力
6875	國邑*
6876	朗齊生醫
6877	鏵友益
6878	歐付寶
6879	大江基因
6881	潤德
6882	甲尚
6884	海柏特
6885	全福生技
6886	遠東生技
6887	寶綠特-KY
6890	來億-KY
6891	樂迦再生
6892	台寶生醫
6894	衛司特
6895	宏碩系統
6898	程曦資訊
6899	創為精密
6901	鑽石投資
6902	GOGOLOOK
6903	巨漢
6904	伯鑫
6906	現觀科
6907	雅特力-KY
6908	宏碁遊戲-創
6909	創控
6910	德鴻
6911	群運
6912	益鈞環科
6913	鴻呈
6914	阜爾運通
6915	美強光
6916	華凌
6917	竟天
6918	愛派司
6919	康霈*
6920	恆勁科技
6921	嘉雨思-創
6922	宸曜
6923	中台
6924	榮惠-KY創
6925	意藍
6926	聖安生醫
6927	聯合聚晶
6928	攸泰科技
6929	佑全
6930	盛新
6931	青松健康
6932	水星生醫
6933	AMAX-KY
6934	心誠鎂
6935	王子製藥
6936	永鴻生技
6937	天虹
6938	藍新資訊
6939	啟弘生技
6940	格斯科技
6944	兆聯實業
6945	圓祥生技
6946	三地能源
6947	台鎔科技
6949	沛爾*-創
6950	科科科技-KY
6951	青新-創
6952	大武山
6953	家碩
6955	邦睿生技-創
6957	裕慶-KY
6958	日盛台駿
6959	兆捷科技
6961	旅天下
6962	奕力-KY
6963	品元
6965	中傑-KY
6967	汎瑋材料
6968	萬達寵物
6969	成信實業*-創
6971	惠民實業
6972	博瑞達應材
6973	永立榮
6976	育世博-KY
6977	聯純
6979	勝釩
6980	鐳洋科技
6982	大井泵浦
6983	華洋精機
6984	ACpay
6986	和迅
6987	寶晶能源
6988	威力暘-創
6990	華鉬
6992	萬勝發科技
6994	富威電力
6995	野獸國
6996	力領科技
6997	博弘
6999	瀚醫生技
7402	邑錡
7415	元澄半導體
7418	香繼光
7419	達勝
7422	鴻林堂
7427	華上生醫
7443	凡事康
7455	樺緯物聯
7507	環拓科技
7516	清淨海
7530	鋒魁科技
7547	碩網
7548	偉喬生醫
7551	知識科技
7556	意德士科技
7558	群利科技
7561	光晟生技
7562	博來科技
7566	亞果遊艇
7578	利百景
7583	國際海洋
7584	樂意
7590	怡和國際
7595	世基生醫
7607	通用幹細胞
7610	聯友金屬-創
7631	聚賢研發-創
7642	昶瑞機電
7669	碩正科技
7686	捷立康
7689	大鵬科CLMX
7702	前端風電
7703	銳澤
7704	明遠精密
7705	三商餐飲
7706	宏碁創達
7707	益芯科
7708	全家餐飲
7709	榮田
7710	東擎科技
7711	永擎
7712	博盛半導體
7713	威力德生醫
7714	創泓科技
7715	裕山
7716	昱臺國際
7717	萊德光電-KY
7718	友鋮
7719	碳基
7721	微程式
7722	LINEPAY
7723	築間
7724	諾亞克
7725	列特博
7726	暄達
7728	光焱科技
7729	仲恩生醫
7730	暉盛-創
7731	火星生技
7732	金興精密
7734	印能科技
7735	台智雲
7736	虎山
7737	凱鈿
7738	東聯互動
7740	熙特爾-創
7742	天弘化
7743	金利食安
7744	崴寶
7745	紅陽
7747	昕奇雲端
7748	鑫囍創業
7749	意騰-KY
7750	新代
7751	竑騰
7753	星亞
7754	安基生技
7756	多那之
7757	金色三麥
7758	睿騰能源
7759	視航生醫
7760	享溫馨
7761	三大未來
7762	吉晟生
7763	崇舜
7764	聖州
7765	中華資安
7767	仁大資訊
7768	頌勝科技
7769	鴻勁
7770	君曜
7771	綠基
7772	耀穎
7773	富禾生醫
7776	奧孟亞
7777	能率亞洲
7779	鍇睿國際
7780	大研生醫*
7781	昕力資
7782	光速火箭
7783	佳運
7784	安邦生技
7785	北祥科服
7786	東方風能
7788	松川精密
7789	開展
7790	思必瑞特
7791	皇家可口
7792	安葆
7794	宏碁智新
7795	長廣
7796	擷發科
7797	Q Burger
7798	將捷
7799	禾榮科
7801	華芸科技
7803	雲象科技-創
7805	威聯通
7806	精華生醫
7808	訊聯智藥
7810	捷創科技
7811	民盛
7812	稜研科技*-創
7813	宇辰系統
7814	海昌生技
7815	新特
7816	來穎
7818	溢泰實業
7819	精誠金融
7820	立盈
7821	神數
7822	倍利科
7823	奧義賽博-KY創
7824	智寶
7825	和亞智慧
7826	極風雲創
7827	漢康-KY創
7828	創新服務
7829	思捷優達-KY
7831	捷博
7832	智新生技
7833	綠岩能源
7835	永悅健康-創
7836	智生活
7837	啟新生
7839	達人網
7840	祥圃
7841	經貿聯網
7842	天能綠電
7843	英柏得
7846	德揚
7847	豊漁
7848	騏億鑫
7849	旭誼
7850	寶泰生醫
7851	慧康生技-KY
7853	政美應用
7854	佐茂
7855	和運租車
7856	漢測
7857	合水先進
7858	芝普
7859	翰可能源
7860	得生製藥
7861	貝爾威勒
7862	聚泰
7863	中科物流
7865	金聯成
7866	丹立
7867	特力屋
7868	聖育
7869	宏于電機
7870	聯剛科技
7871	安立璽榮-KY
7872	登豐
7873	瑞峰
7875	安圖斯
7876	鼎晉生技
7877	海利普
7878	藥祇
7879	益材科技
7880	聖凰
7881	科明
7882	倍利創投
7883	饗賓
7885	宏羚
7886	科建
7887	宇川精材
7888	麗寶新藥
7889	騰勢
7890	明曜科技
7891	博研醫藥
7892	元鈦科
7893	睿信
7894	瀚軒
7895	元進莊
7896	喬越
7897	禾迅綠電
7898	乾瞻
7899	景美
7901	大大寬頻
7902	宇越生醫
7904	任開數位
7907	錸恩帕斯
7909	鈺祥
7911	阿波羅電力
7912	新聿科
7913	通寶半導體
7914	碩明綠能
7915	廌家
7917	源傑科技
7918	創鉅材料
7919	禾蒼
7920	瀚陽
7921	台普威
7922	源點
7924	TLC-KY
7925	健生
7926	中華立鼎
7927	連距電機
7928	合聖科技
7929	碩通
7930	威世波
7931	續升綠能
7932	昱鐳應材
7933	威旭
7934	鋒霈環境科技
7935	安富
7936	寰聖
7939	技宸
7942	東佑達
7943	鴻璟科技
7944	睿禾金碳
7945	廣盛科技
7946	廣騰
7947	補丁科
7949	耀寬
7950	盛大資訊
7951	大易橙
7953	峻佳裝修
7954	鑫詮科技
7955	車麗屋
7956	啟賦
7957	第一傳動
7958	六俊
7959	富宸材料
7960	亞昕科技
7961	凱智科技
7962	宇田控制
7963	安達康
7965	昆桐
7966	璦司柏
7967	旭電馳
7968	圓達科
7969	聚達
7971	視博網訊
7972	三福生醫
7973	數位至匯
7974	數聯資安
7975	佳宸
7977	亞洲準譯
7978	明昌國際
7979	中欣實業
7982	森森燒肉
7983	欣亞
8011	台通
8016	矽創
8021	尖點
8024	佑華
8027	鈦昇
8028	昇陽半導體
8032	光菱
8033	雷虎
8034	榮群
8038	長園科
8039	台虹
8040	九暘
8042	金山電
8043	蜜望實
8044	網家
8045	達運光電
8046	南電
8047	星雲
8048	德勝
8049	晶采
8050	廣積
8054	安國
8058	耐特
8059	凱碩
8064	東捷
8066	來思達
8067	志旭
8068	全達
8069	元太
8070	長華*
8071	能率網通
8072	陞泰
8074	鉅橡
8076	伍豐
8077	洛碁
8080	泰霖
8081	致新
8083	瑞穎
8084	巨虹
8085	福華
8086	宏捷科
8087	麗升能源
8088	品安
8089	康全電訊
8091	翔名
8092	建暐
8093	保銳
8096	擎亞
8097	常珵
8098	慶康科技
8099	大世科
8101	華冠
8102	傑霖科技
8103	瀚荃
8104	錸寶
8105	凌巨
8107	大億金茂
8109	博大
8110	華東
8111	立碁
8112	至上
8114	振樺電
8119	公信
8121	越峰
8131	福懋科
8147	正淩
8150	南茂
8155	博智
8162	微矽電子-創
8163	達方
8171	天宇
8176	智捷
8182	加高
8201	無敵
8210	勤誠
8213	志超
8215	明基材
8222	寶一
8227	巨有科技
8234	新漢
8240	華宏
8244	DIGITIMES
8249	菱光
8255	朋程
8261	富鼎
8271	宇瞻
8272	全景軟體
8277	商丞
8279	生展
8284	三竹
8289	泰藝
8291	尚茂
8298	威睿
8299	群聯
8329	台視
8341	日友
8342	益張
8345	超秦
8349	恒耀國際
8354	冠好
8358	金居
8359	錢櫃
8367	建新國際
8374	羅昇
8383	千附
8390	金益鼎
8401	白紗科
8403	盛弘
8404	百和興業-KY
8409	商之器
8410	森田
8411	福貞-KY
8415	大國鋼
8416	實威
8421	旭源
8422	可寧衛*
8423	保綠-KY
8424	惠普
8426	紅木-KY
8429	金麗-KY
8431	匯鑽科
8432	東生華
8433	弘帆
8435	鉅邁
8436	大江
8437	大地-KY
8438	昶昕
8440	綠電
8442	威宏-KY
8443	阿瘦
8444	綠河-KY
8446	華研
8450	霹靂
8454	富邦媒
8455	大拓-KY
8458	影一
8462	柏文
8463	潤泰材
8464	億豐
8466	美吉吉-KY
8467	波力-KY
8472	納維康
8473	山林水
8476	台境*
8477	創業家
8478	東哥遊艇
8481	政伸
8482	商億-KY
8487	愛爾達-創
8488	吉源-KY
8489	三貝德
8499	鼎炫-KY
8905	裕國
8906	花王
8908	欣雄
8916	光隆
8917	欣泰
8921	沈氏
8923	時報
8924	大田
8926	台汽電
8927	北基
8928	鉅明
8929	富堡
8930	青鋼
8931	大汽電
8932	智通*
8933	愛地雅
8935	邦泰
8936	國統
8937	合騏*
8938	明安
8940	新天地
8941	關中
8942	森鉅
8996	高力
8999	台灣積層
9103	美德醫療-DR
910322	康師傅-DR
9105	泰金寶-DR
910861	神州-DR
9110	越南控-DR
911608	明輝-DR
911622	泰聚亨-DR
911868	同方友友-DR
912000	晨訊科-DR
9136	巨騰-DR
9802	鈺齊-KY
9902	台火
9904	寶成
9905	大華
9906	欣巴巴
9907	統一實
9908	大台北
9910	豐泰
9911	櫻花
9912	偉聯
9914	美利達
9917	中保科
9918	欣天然
9919	康那香
9921	巨大
9924	福興
9925	新保
9926	新海
9927	泰銘
9928	中視
9929	秋雨
9930	中聯資源
9931	欣高
9933	中鼎
9934	成霖
9935	慶豐富
9937	全國
9938	百和
9939	宏全
9940	信義
9941	裕融
9942	茂順
9943	好樂迪
9944	新麗
9945	潤泰新
9946	三發地產
9949	琉園
9950	萬國通
9951	皇田
9955	佳龍
9957	燁聯
9958	世紀鋼
9960	邁達康
9962	有益"""
SEED_NAMES = dict(line.split("\t",1) for line in SNAPSHOT_ROWS.splitlines())
names = dict(SEED_NAMES)
full_names = {"6690":"安碁資訊股份有限公司","8234":"新漢股份有限公司","4198":"欣大健康投資控股股份有限公司"}
SEARCH_ALIASES = {'2035': '唐榮', '2063': '世鎧', '3441': '聯一光', '3489': '森寶', '3708': '上緯投控', '4527': '方土霖', '4760': '勤凱', '4973': '廣穎', '5703': '亞都', '6023': '元大期', '6140': '訊達', '6474': '華豫寧', '7556': '意德士', '8349': '恒耀', '4198': '環瑞醫', '7983': '欣亞數位'}
name_ranks = {c:2 for c in names}
name_lock = threading.RLock()
name_state = {"running":False,"checked_at":0,"markets":{},"sources":{},"cache":"未讀取"}
NAME_MINIMUM = {"上市":700,"上櫃":500,"興櫃":100}  # sanity floors, not expected exact counts
NAME_CACHE = os.environ.get("STOCK_NAMES_CACHE",os.path.join(tempfile.gettempdir(),"bullbearline_stock_names_v2.json"))

def name_code(v):
    c=unicodedata.normalize("NFKC",str(v or "")).strip().upper()
    # Ordinary stocks, ETFs/ETNs and other short equity symbols; avoid warrants.
    return c if re.fullmatch(r"(?:[0-9]{4}|[0-9]{4,5}[A-Z]|00[0-9]{3,4}|91[0-9]{4})",c) else None

def good_name(v):
    n=str(v or "").strip()
    if not 1<=len(n)<=100 or "\ufffd" in n or not re.search(r"[A-Za-z\u3400-\u9fff]",n):return None
    if re.fullmatch(r"[0-9]{4,6}[A-Z]?(?:\.(?:TW|TWO))?",n,re.I):return None
    if n.casefold() in ("none","null","nan","unknown","n/a"):return None
    return n

def name_key(v):
    return re.sub(r"[\s*]+","",unicodedata.normalize("NFKC",str(v or "")).casefold().replace("臺","台"))

def parse_name_json(data):
    out={}
    for it in data if isinstance(data,list) else []:
        if not isinstance(it,dict):continue
        ix=_idx(it);c=name_code(pick_text(ix,CODE_KEYS));n=good_name(pick_text(ix,NAME_KEYS))
        full=good_name(pick_text(ix,("公司名稱","CompanyName","CompanyFullName")))
        if c and n:out[c]=(n,full)
    return out

def parse_name_rows(rows,market):
    out={}
    for row in rows:
        if len(row)<4 or row[3].strip()!=market or not re.fullmatch(r"[A-Z]{2}[A-Z0-9]{10}",row[1].strip()):continue
        parts=row[0].strip().split(None,1)
        if len(parts)!=2:continue
        c=name_code(parts[0]);n=good_name(parts[1])
        if c and n:out[c]=(n,None)
    return out

def name_download(url,market,fmt):
    if fmt=="json":return parse_name_json(http_json(url,timeout=7))
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":UA,"Accept-Language":"zh-TW,zh;q=0.9"}),timeout=8) as r:
        raw=r.read(12_000_001)
    if len(raw)>12_000_000:raise ValueError("股名清單過大")
    for enc in ("utf-8-sig","cp950","big5"):
        try:body=raw.decode(enc);break
        except UnicodeDecodeError:continue
    else:raise ValueError("股名清單編碼無法辨識")
    if fmt=="csv":return parse_name_rows(csv.reader(io.StringIO(body)),market)
    parser=TableRows();parser.feed(body)
    return parse_name_rows(parser.rows,market)

def merge_names(rows,rank):
    with name_lock:
        for c,(n,full) in rows.items():
            if not name_code(c) or not good_name(n):continue
            if rank>=name_ranks.get(c,-1):
                names[c]=n;name_ranks[c]=rank
            if full and good_name(full) and (rank>=4 or c not in full_names):full_names[c]=full

def read_name_cache():
    try:
        with open(NAME_CACHE,encoding="utf-8") as f:data=json.load(f)
        rows={c:(v[0],v[1]) for c,v in data["names"].items() if isinstance(v,list) and len(v)==2}
        merge_names(rows,3)
        with name_lock:name_state["cache"]="已載入 %d 筆（上次成功清單）"%len(rows)
    except (OSError,ValueError,KeyError,TypeError):
        with name_lock:name_state["cache"]="無可用舊清單"

def save_name_cache():
    try:
        with name_lock:data={c:[n,full_names.get(c)] for c,n in names.items() if c not in SEED_NAMES or name_ranks.get(c,0)>2}
        if not data:return
        fd,path=tempfile.mkstemp(prefix="stock_names_",dir=os.path.dirname(os.path.abspath(NAME_CACHE)))
        try:
            with os.fdopen(fd,"w",encoding="utf-8") as f:json.dump({"names":data,"saved_at":now()},f,ensure_ascii=False)
            os.replace(path,NAME_CACHE)
        finally:
            if os.path.exists(path):os.unlink(path)
    except OSError:pass

def load_names():
    counts={m:set() for m in NAME_MINIMUM};status={}
    with name_lock:name_state["running"]=True
    def batch(sources,fmt,rank):
        if not sources:return
        with ThreadPoolExecutor(max_workers=5) as pool:
            jobs={pool.submit(name_download,u,m,fmt):(m,u) for m,u in sources}
            for job in as_completed(jobs):
                m,u=jobs[job]
                try:
                    rows=job.result()
                    if not rows:raise ValueError("無有效股名欄位")
                    merge_names(rows,rank)
                    counts[m].update(rows)
                    status[u]={"market":m,"count":len(rows)}
                except Exception as e:status[u]={"market":m,"error":short(e)}
                with name_lock:
                    name_state["sources"]=dict(status)
                    name_state["markets"]={k:len(v) for k,v in counts.items()}
    # ISIN is independent of the OpenAPI response field names and includes ETFs.
    batch(ISIN_SOURCES,"html",5)
    batch(NAME_SOURCES,"json",4)
    missing=[m for m,n in NAME_MINIMUM.items() if len(counts[m])<n]
    batch([(m,u) for m,u in MIRROR_SOURCES if m in missing],"csv",1)
    save_name_cache()
    with name_lock:
        name_state.update(running=False,checked_at=now(),markets={k:len(v) for k,v in counts.items()},sources=status)
    return not missing  # retry soon if any official market is incomplete, even if mirror works

def names_worker():
    read_name_cache()
    while True:
        try:complete=load_names()
        except Exception as e:
            complete=False
            with name_lock:name_state.update(running=False,error=short(e))
        time.sleep(6*3600 if complete else 120)

def cname(code):
    k=kind(code)
    if k=="tse_index":return "加權指數"
    if k=="otc_index":return "櫃買指數"
    c=code.strip().upper()
    if c in FUTURES:return FUTURES[c]
    with name_lock:return names.get(c)

def display_name(code,*candidates):
    # Prefer catalog, but learn a real Chinese name from a matching quote when
    # the catalog is unavailable; do not mistake a numeric placeholder for a name.
    c=code.strip().upper()
    known=cname(c)
    if known:return known
    for candidate in candidates:
        n=good_name(candidate)
        if n and name_code(c):
            merge_names({c:(n,None)},1)
            return n
    return None

def names_status():
    with name_lock:
        return {**name_state,"version":"5.1.18","count":len(names),"snapshot_count":len(SEED_NAMES),"snapshot_date":SNAPSHOT_DATE,"complete":all(name_state["markets"].get(m,0)>=n for m,n in NAME_MINIMUM.items())}

# ---------------------------------------------------------------- 走勢：組合各來源
hist_cache = TTLCache()
hist_locks = {}
hist_locks_guard = threading.Lock()


# ---------------------------------------------------------------- 診斷
diag_cache = TTLCache()


def _brief(r):
    if r is None:
        return "沒有資料"
    if isinstance(r, dict) and "bars" in r:
        b = r["bars"]
        return {"日期": r.get("date"), "筆數": len(b), "最後一筆": b[-1] if b else None, "昨收": r.get("prev")}
    return r


def diag(code):
    v = diag_cache.get(code.strip().lower(), 10)
    if v is not _MISS:
        return v
    out = {"code": code, "台灣時間": time.strftime("%Y-%m-%d %H:%M:%S", tw_now()), "盤中": in_session_tw(),
           "證交所連線": {"冷卻剩餘秒": round(mis.cooling(), 1), "連續失敗次數": mis.fails, "最後錯誤": mis.last_err,
                      "上次成功距今秒": round(now() - mis.last_ok) if mis.last_ok else None}}
    tests = [("證交所即時報價", mis_quote), ("Yahoo走勢", yahoo_hist), ("證交所分鐘走勢", mis_hist),
             ("鉅亨網走勢", cnyes_hist), ("櫃買中心日行情", tpex_quote)]
    for label, fn in tests:
        t0 = now()
        try:
            out[label] = {"結果": _brief(fn(code)), "秒": round(now() - t0, 2)}
        except Exception as e:
            out[label] = {"錯誤": "冷卻中" if isinstance(e, MisCooling) else short(e), "秒": round(now() - t0, 2)}
    out["櫃買中心端點狀態"] = tpex_cache.get("status")
    hit = tpex_cache["rows"].get(code.strip().upper())
    if hit:
        out["櫃買中心原始欄位"] = hit[1]
    diag_cache.put(code.strip().lower(), out)
    return out



FUTURES = {"TXFF": "台指期日盤", "WTXP&": "台指期夜盤"}
ALIASES = {"0000": "加權指數", "OTC": "櫃買指數", **FUTURES}
def search_names(q):
    q=name_key(q)
    with name_lock:
        pool={**names,**ALIASES};full=dict(full_names)
    hits=[(c,n) for c,n in pool.items() if q and (q in name_key(c) or q in name_key(n) or q in name_key(full.get(c,"")) or q in name_key(SEARCH_ALIASES.get(c,"")))]
    hits.sort(key=lambda x:(q!=name_key(x[0]),q!=name_key(x[1]) and q!=name_key(SEARCH_ALIASES.get(x[0],"")),not name_key(x[1]).startswith(q),x[0]))
    info=names_status()
    return {"items":[{"code":c,"name":n} for c,n in hits[:20]],"loaded":info["count"],"complete":info["complete"],"running":info["running"]}


def future_slot(epoch, code):
    t = datetime.datetime.fromtimestamp(epoch, datetime.timezone(datetime.timedelta(hours=8)))
    sec = t.hour*3600+t.minute*60+t.second
    if code == "TXFF":
        return (t.date().isoformat(), sec) if 31500 <= sec <= 49500 else None
    if sec >= 54000: return t.date().isoformat(), sec
    if sec <= 18000: return (t.date()-datetime.timedelta(days=1)).isoformat(), sec+86400
    return None

# ---------------- V5.1.4: validated, timestamp-aware sources ----------------
TZ = datetime.timezone(datetime.timedelta(hours=8))
MAX_AGE = 300
WANTGOO = "https://www.wantgoo.com/investrue/"
TAIFEX_DAILY = "https://www.taifex.com.tw/cht/3/futDailyMarketExcel"
SOURCE_LABELS = {"mis":"證交所 MIS", "twse":"證交所分鐘行情", "cnyes":"鉅亨網", "wantgoo":"玩股網", "yahoo":"Yahoo", "tpex":"櫃買中心日行情", "taifex_daily":"期交所盤後行情", "taifex_ticks":"期交所逐筆重建", "twse_index5":"證交所官方5秒", "tpex_index5":"櫃買中心官方5秒", "cnyes_future":"鉅亨台指期"}
source_cache = TTLCache()
source_lock = threading.RLock()
accepted = {}
provider_status = {}
future_saved = {}

def iso_epoch(day, sec):
    return datetime.datetime.combine(datetime.date.fromisoformat(day), datetime.time(), TZ).timestamp()+sec

def active_slot(code, ts=None):
    dt = datetime.datetime.fromtimestamp(now() if ts is None else ts, TZ)
    sec = dt.hour*3600+dt.minute*60+dt.second
    if code in FUTURES:
        slot = future_slot(dt.timestamp(), code)
        if not slot or datetime.date.fromisoformat(slot[0]).weekday() >= 5: return None
        return slot
    if dt.weekday()<5 and 32400<=sec<=48600: return dt.date().isoformat(),sec
    return None

def freshness(day, sec, code):
    try:
        age = now()-iso_epoch(day,sec)
        if age < -5: return None
        return max(0, int(age))
    except Exception: return None

def valid_ohlc(h,l,c):
    return all(v is not None and math.isfinite(v) for v in (h,l,c)) and 0<l<=c<=h

def time_number(value):
    if isinstance(value,(int,float)):
        return value/1000 if value>1e11 else value
    if isinstance(value,str):
        try:
            if value.isdigit(): return time_number(int(value))
            d=datetime.datetime.fromisoformat(value.replace("Z","+00:00"))
            return (d if d.tzinfo else d.replace(tzinfo=TZ)).timestamp()
        except Exception: pass
    raise ValueError("缺少可核對的時間戳")

def normalize_bars(h, code):
    if not isinstance(h,dict) or not h.get("date"): return None
    day=datetime.date.fromisoformat(h["date"]).isoformat()
    a,b=(31500,49500) if code=="TXFF" else (54000,104400) if code=="WTXP&" else (32400,48660)
    rows={}
    for row in h.get("bars",[]):
        try:
            sec=int(row["s"]); hi,lo,cl=(num(row[k]) for k in ("h","l","c"))
            if a<=sec<=b and valid_ohlc(hi,lo,cl) and freshness(day,sec,code) is not None:
                rows[sec]={**row,"s":sec,"h":hi,"l":lo,"c":cl}
        except Exception: continue
    if not rows:return None
    result={**h,"date":day,"bars":[rows[k] for k in sorted(rows)]}
    return result

def get_cached_source(code,name,fn,ttl=6):
    key=(code,name)
    with source_lock:
        cached=source_cache.get(key,ttl)
        if cached is not _MISS:return cached
    try:
        val=normalize_bars(fn(code),code)
        status="有效" if val else "沒有可驗證的資料"
    except Exception as e:
        val=None;status=short(e)
    with source_lock:
        source_cache.put(key,val)
        provider_status[key]=status
    return val

def wg_id(code):
    if code=="TXFF":return "wtx&"
    if code=="WTXP&":return "wtxp&"
    if kind(code)=="tse_index":return "0000"
    if kind(code)=="otc_index":return "OTC"
    return code.lower()

def wg_get(sym, endpoint, params=None):
    url=WANTGOO+quote(sym,safe="")+"/"+endpoint
    if params:url+="?"+urlencode(params)
    return http_json(url,headers={"Referer":"https://www.wantgoo.com/","Accept":"application/json"},timeout=5)

def wantgoo_hist(code):
    # Public frontend paths; do not emulate private tokens or bypass access controls.
    sym=wg_id(code)
    state=wg_get(sym,"commoditystate")
    if not isinstance(state,dict) or not state.get("tradeDate"):raise ValueError("玩股網交易日期未確認")
    trade=state["tradeDate"]
    endpoint="realtimeprice-tradedate" if state.get("isTrading") else "historical-realtimeprice-tradedate"
    raw=wg_get(sym,endpoint,{"tradeDate":trade})
    if not isinstance(raw,dict) or not isinstance(raw.get("data"),list):raise ValueError("玩股網回傳格式未確認")
    groups={}
    for row in raw["data"]:
        try:
            ts=time_number(row["time"])
            if code in FUTURES:slot=future_slot(ts,code)
            else:
                dt=datetime.datetime.fromtimestamp(ts,TZ); slot=(dt.date().isoformat(),dt.hour*3600+dt.minute*60+dt.second)
            if not slot:continue
            h,l,c=(num(row.get(k)) for k in ("high","low","close"))
            # A close-only series is not valid for strong/weak session extrema.
            if not valid_ohlc(h,l,c):continue
            day,s=slot;groups.setdefault(day,[]).append({"s":s,"h":h,"l":l,"c":c,"o":num(row.get("open"))})
        except Exception:continue
    if not groups:raise ValueError("玩股網尚未取得完整 OHLC；不以收盤價假造高低")
    day=max(groups); bars=groups[day]
    if code in FUTURES and min(b["s"] for b in bars)!=(31500 if code=="TXFF" else 54000):
        raise ValueError("玩股網缺少期貨開盤分鐘")
    return {"date":day,"bars":bars,"source":"wantgoo","cname":cname(code) or FUTURES.get(code),"prev":None,"note":"玩股網分鐘行情；逐筆延遲未驗證"}

stock_pool=ThreadPoolExecutor(max_workers=8,thread_name_prefix="stock-source")
stock_slots=threading.BoundedSemaphore(16)
stock_jobs={}
stock_jobs_lock=threading.RLock()

def submit_stock_source(code,name,fn,ttl,raw=False):
    key=(code,name)
    if not raw:
        with source_lock:
            cached=source_cache.get(key,ttl)
        if cached is not _MISS:
            job=Future()
            job.set_result(cached)
            return job
    with stock_jobs_lock:
        existing=stock_jobs.get(key)
        if existing is not None:return existing
        if not stock_slots.acquire(blocking=False):return None
        try:
            job=stock_pool.submit(fn,code) if raw else stock_pool.submit(get_cached_source,code,name,fn,ttl)
        except Exception:
            stock_slots.release()
            raise
        stock_jobs[key]=job
        def done(f):
            with stock_jobs_lock:
                if stock_jobs.get(key) is f:stock_jobs.pop(key,None)
                stock_slots.release()
        job.add_done_callback(done)
        return job

def stock_history_choice(code):
    active=active_slot(code)
    seq=candidates(code)
    # Parallel independent vendors; a slow or blocked source cannot make every
    # other source wait. Concurrent queries for the same code share work.
    jobs={}
    for i,(name,fn) in enumerate(seq):
        if active and name=="tpex":continue  # daily close is never a live quote
        job=submit_stock_source(code,name,fn,6 if active else 45)
        if job is not None:jobs[job]=i
    pending=set(jobs);found=[];deadline=time.monotonic()+9
    dt=datetime.datetime.fromtimestamp(now(),TZ)
    expected=dt.date() if dt.hour*60+dt.minute>=810 else dt.date()-datetime.timedelta(days=1)
    while expected.weekday()>=5:expected-=datetime.timedelta(days=1)
    grace=None
    while pending:
        remaining=min(deadline,grace if grace is not None else deadline)-time.monotonic()
        if remaining<=0:break
        done,pending=wait(pending,timeout=remaining,return_when=FIRST_COMPLETED)
        if not done:break
        for job in done:
            try:h=job.result()
            except Exception:continue
            if not h:continue
            age=freshness(h["date"],h["bars"][-1]["s"],code)
            if age is None:continue
            if active:
                if h["date"]!=active[0] or h.get("source")=="tpex":continue
                tier=0 if age<=75 else 1 if age<=MAX_AGE else 2
                key=(tier,jobs[job],age) if tier<2 else (tier,age,jobs[job])
            else:key=(-iso_epoch(h["date"],h["bars"][-1]["s"]),jobs[job])
            found.append((key,h,age))
        if found:
            best_key,best_h,best_age=min(found,key=lambda x:x[0])
            if active and best_key[:2]==(0,0):break
            # A full current-session minute series or fresh intraday result
            # does not need to wait for a blocked/slow backup.
            ready=(active and best_key[0]==0) or (not active and
                best_h["date"]==expected.isoformat() and best_h["bars"][-1]["s"]>=48600
                and best_h.get("source")!="tpex")
            if ready and grace is None:grace=time.monotonic()+0.4
    if not found:return None
    key,h,age=min(found,key=lambda x:x[0])
    if active and age>MAX_AGE:
        return {**h,"stale_trade":True,"note":"最近有效成交／分鐘資料距今約 %d 秒，非即時；可能交易稀少或來源延遲"%age}
    return h

def candidates(code):
    seq=[("twse",mis_hist),("cnyes",cnyes_hist),("wantgoo",wantgoo_hist),("yahoo",yahoo_hist)]
    if kind(code)=="stock":seq.append(("tpex",tpex_hist))
    return seq

def choose_history(code, seq, allow_closed=True):
    active=active_slot(code)
    best=None; bestkey=None
    for priority,(name,fn) in enumerate(seq):
        h=get_cached_source(code,name,fn,6 if active else 45)
        if not h:continue
        age=freshness(h["date"],h["bars"][-1]["s"],code)
        if age is None:continue
        closed_only=h.get("source") in ("tpex","taifex_daily","taifex_ticks")
        if active:
            if closed_only or h["date"]!=active[0] or age>MAX_AGE:continue
            # Minute stamps have one-minute granularity; <= 75s is an operational
            # freshness bucket, NOT proof of real-time trade delivery.
            bucket=0 if age<=75 else 1
            key=(bucket,priority,age)
            if bucket==0:return h
        else:
            if not allow_closed:continue
            key=(-iso_epoch(h["date"],h["bars"][-1]["s"]),priority)
        if bestkey is None or key<bestkey:best,bestkey=h,key
    return best

def repair_index_opening(code,h):
    """Cnyes index opening bucket sometimes includes the previous close.
    Keep the raw minute data intact; reconstruct only the suspicious first
    extreme from today's opening and close, explicitly labeling an estimate.
    """
    if kind(code) not in ("tse_index","otc_index") or h.get("source")!="cnyes":
        return h
    bars=h.get("bars") or []
    if not bars or bars[0]["s"]!=32400:return h
    b=bars[0]; prev=num(h.get("prev")); cl=b["c"]
    if prev is None or prev<=0:return h
    eq=lambda a,b: abs(a-b)<0.000001
    low_ref=eq(b["l"],prev) and cl>prev
    high_ref=eq(b["h"],prev) and cl<prev
    if not (low_ref or high_ref):return h
    try:q=mis_quote(code)
    except Exception:q=None
    op=None; verified=False
    if q and to_ymd(q.get("d"))==h["date"].replace("-",""):
        y=num(q.get("y"));o=num(q.get("o"))
        if y is not None and not eq(y,prev):
            return {**h,"note":"首根可能混入昨收，但兩來源昨收不一致，未校正，關價待核"}
        if o is not None and o>0:
            # If today's opening was actually at/beyond previous close, don't
            # remove a potentially real extreme.
            if (low_ref and o<=prev) or (high_ref and o>=prev):return h
            if y is not None and eq(y,prev):op=o;verified=True
    base=op if verified else cl
    first=dict(b)
    if low_ref:
        first["l"]=min(base,cl);first["h"]=max(b["h"],base,cl)
    else:
        first["h"]=max(base,cl);first["l"]=min(b["l"],base,cl)
    # Even with official opening, the exact minute extreme is not independently
    # established by the opening print. Never describe reconstructed data as ticks.
    note=("指數首根疑似混入昨收；依官方開盤與首根收盤重建（非逐筆驗證）"
          if verified else "指數首根疑似混入昨收；缺官方開盤價，暫以首根收盤估算關價")
    return {**h,"bars":[first,*bars[1:]],"note":note,"opening_adjusted":True,
            "opening_verified":verified,"opening_raw":dict(b),"opening":op}

# Official post-close 5-second index archives: 09:00:00 is previous close,
# not an intraday observation. Keep true 5-second high/low positions.
index5_lock=threading.Lock()
index5_cache={}
def parse_index5(code,data,day):
    otc=kind(code)=="otc_index"
    if str(data.get("stat","")).lower()!="ok" or str(data.get("date"))!=day.replace("-",""):
        raise ValueError("官方指數資料日期不符")
    table=data["tables"][0] if otc else data
    fields=table["fields"]; idx=fields.index("櫃買指數" if otc else "發行量加權股價指數")
    rows=table["data"];prev=None;points={};closing=None
    for row in rows:
        t=row[0];px=num(row[idx])
        if px is None or px<=0:raise ValueError("官方指數資料價格無效")
        if t=="09:00:00":prev=px;continue
        if otc and t=="99:99:99":closing=px;continue
        if not re.fullmatch(r"\d\d:\d\d:\d\d",t):raise ValueError("官方指數時間欄位無效")
        hh,mm,ss=map(int,t.split(":"))
        if hh>23 or mm>59 or ss>59:raise ValueError("官方指數時間無效")
        sec=hh*3600+mm*60+ss
        if 32405<=sec<=48600:points[sec]={"s":sec,"h":px,"l":px,"c":px}
    if prev is None or not points or min(points)!=32405 or max(points)!=48600:
        raise ValueError("官方指數尚未完成盤後資料")
    gaps=sum(1 for sec in range(32405,48601,5) if sec not in points)
    if gaps:raise ValueError("官方五秒指數資料有缺漏")
    if otc:
        if closing is None:raise ValueError("櫃買中心尚未公布收盤指數")
        b=points[48600]
        points[48600]={**b,"h":max(b["h"],closing),"l":min(b["l"],closing),"c":closing}
    bs=[points[i] for i in sorted(points)]
    source="tpex_index5" if otc else "twse_index5"
    return {"date":day,"bars":bs,"source":source,"prev":prev,"cname":cname(code),
            "note":"官方每5秒盤後統計；昨收不納入當日高低"+("；收盤指數併入收盤位置" if otc else ""),
            "index5_count":len(bs),"open":bs[0]["c"]}

def official_index5(code, day):
    key=(code,day)
    with index5_lock:
        cached=index5_cache.get(key)
        if cached and now()-cached[0]<(43200 if cached[1] else 120):return cached[1]
        try:
            date=datetime.date.fromisoformat(day)
            if kind(code)=="otc_index":
                url="https://www.tpex.org.tw/www/zh-tw/indexInfo/miIndex?"+urlencode({"date":date.strftime("%Y/%m/%d"),"response":"json"})
                headers={"Referer":"https://www.tpex.org.tw/zh-tw/indices/stock-index/industrial/sec.html"}
            else:
                url="https://www.twse.com.tw/rwd/zh/TAIEX/MI_5MINS_INDEX?"+urlencode({"date":date.strftime("%Y%m%d"),"response":"json"});headers={}
            raw=http_json(url,headers=headers,timeout=12)
            h=parse_index5(code,raw,day)
            provider_status[(code,h["source"])]="有效"
        except Exception as e:
            h=None;provider_status[(code,"official_index5")]=short(e)
        index5_cache[key]=(now(),h)
        while len(index5_cache)>8:index5_cache.pop(next(iter(index5_cache)))
        return h


def history(code):
    if code in FUTURES:return future_history(code)
    index_closed=kind(code) in ("tse_index","otc_index") and not active_slot(code)
    if index_closed:
        try:q=mis_quote(code)
        except Exception:q=None
        d=to_ymd(q.get("d")) if q else None
        dt=datetime.datetime.fromtimestamp(now(),TZ)
        expected=dt.date() if dt.hour*60+dt.minute>=810 else dt.date()-datetime.timedelta(days=1)
        while expected.weekday()>=5:expected-=datetime.timedelta(days=1)
        dates=[expected.isoformat()]
        if d:
            quoted=d[:4]+"-"+d[4:6]+"-"+d[6:]
            if quoted not in dates:dates.append(quoted)
        for date in dates:
            official=official_index5(code,date)
            if official:return official
    h=stock_history_choice(code) if kind(code)=="stock" else choose_history(code,candidates(code))
    if index_closed and h:
        official=official_index5(code,h["date"])
        if official:return official
    if not h:return {"error":"無可用行情（盤中最多允許5分鐘，日行情不充作即時）"}
    h=repair_index_opening(code,h)
    h=dict(h);h["cname"]=h.get("cname") or cname(code)
    h["active"]=bool(active_slot(code))
    return h

def history_opening(code,h):
    bars=h.get("bars") or []
    if not bars:return None,None
    src=h.get("source")
    a=31500 if code=="TXFF" else 54000 if code=="WTXP&" else 32400
    first=bars[0]
    # A continuous futures symbol must not be matched against another contract's close.
    if code in FUTURES and not (h.get("contract") and h.get("trade_date")):
        return None,None
    if src in ("taifex_daily","taifex_ticks") and h.get("summary"):
        q=h["summary"];op,lo,hi=(num(q.get(k)) for k in ("o","l","h"))
    elif src in ("twse_index5","tpex_index5","tpex"):
        op=num(h.get("open"));lo=min(b["l"] for b in bars);hi=max(b["h"] for b in bars)
    elif h.get("opening_verified") and kind(code) in ("tse_index","otc_index"):
        op=num(h.get("opening"));lo=min(b["l"] for b in bars);hi=max(b["h"] for b in bars)
        src="mis"
    elif kind(code)=="stock" and code not in FUTURES and first["s"]==a:
        op=num(first.get("o"));lo=num(first.get("l"));hi=num(first.get("h"))
    else:return None,None
    if op is None or lo is None or hi is None or not all(map(math.isfinite,(op,lo,hi))) or not 0<lo<=op<=hi:
        return None,None
    return op,src

def with_opening(code,h):
    if not h.get("bars"):return h
    op,src=history_opening(code,h)
    return {**h,"open":op,"open_source":src}

def quote_from_history(code,h):
    bars=h["bars"]; last=bars[-1];high=max(b["h"] for b in bars);low=min(b["l"] for b in bars)
    if h.get("summary"):
        high=h["summary"]["h"];low=h["summary"]["l"]
    op,open_src=history_opening(code,h)
    return {"c":code,"n":h.get("cname") or cname(code) or FUTURES.get(code) or code,"z":fmt_px(h.get("summary",{}).get("c",last["c"])),"o":fmt_px(op),"open_source":open_src,
      "y":fmt_px(h.get("prev")),"h":fmt_px(high),"l":fmt_px(low),"d":h["date"].replace("-",""),"t":hms(h.get("close_snapshot_s",last["s"])%86400),"s":h.get("close_snapshot_s",last["s"]),"last_trade_s":h.get("last_trade_s"),
      "src":h["source"],"contract":h.get("contract"),"trade_date":h.get("trade_date"),"note":h.get("note","")}

def check_quote(code,q):
    if not q or q.get("prov"):return None
    try:
        d=to_ymd(q["d"]); day=d[:4]+"-"+d[4:6]+"-"+d[6:]
        sec=q.get("s")
        if sec is None:
            hh,mm,ss=map(int,q["t"].split(":"));sec=hh*3600+mm*60+ss
        if not valid_ohlc(num(q["h"]),num(q["l"]),num(q["z"])):return None
        age=freshness(day,sec,code);active=active_slot(code)
        if age is None:return None
        if active and (day!=active[0] or q.get("src") in ("tpex","taifex_daily","taifex_ticks")):return None
        stale_trade=bool(active and age>MAX_AGE)
        if stale_trade and (kind(code)!="stock" or code in FUTURES):return None
        return {**q,"s":sec,"age":age,"active":bool(active),"stale_trade":stale_trade,"d":day.replace("-","")}
    except Exception:return None

def accept_quote(code,q):
    # Scope to the product/contract/session, reject regressions even on source switch.
    with source_lock:
        prior=accepted.get(code)
        stamp=(q["d"],q["s"])
        if prior and ((prior["d"],prior["s"])>stamp or
            (prior["d"]==q["d"] and prior.get("contract") and q.get("contract") and prior["contract"]!=q["contract"])):
            return None
        rank={"mis":0,"twse":1,"taifex_daily":0,"taifex_ticks":-1,"twse_index5":0,"tpex_index5":0,"cnyes":2,"cnyes_future":2,"wantgoo":3,"yahoo":4,"tpex":5}
        if prior and stamp==(prior["d"],prior["s"]) and rank.get(prior.get("src"),99)<rank.get(q.get("src"),99):return None
        accepted[code]=q
        return q

# Date-specific official price limits, independent of the price-data provider.
# Never infer daily bounds from yesterday's close or +/-10% alone.
limit_lock=threading.RLock()
limit_cache={}
limit_report_cache={}

def valid_price_limits(up,down,source,date):
    u,w=num(up),num(down)
    # Extreme sentinel bounds (e.g. 99999.95 / 0.01) represent unrestricted
    # products; ignore them rather than treating them as a real trading limit.
    if u is None or w is None or not (math.isfinite(u) and math.isfinite(w) and 0<w<u and u/w<=4):
        return None
    return {"upper":u,"lower":w,"date":date,"source":source}

def remember_mis_limits(code,q):
    if code in FUTURES or kind(code)!="stock" or not q:return
    if str(q.get("c","")).strip().upper()!=code.strip().upper():return
    date=to_ymd(q.get("d"))
    if not date or "u" not in q or "w" not in q:return
    if num(q.get("u")) is None or num(q.get("w")) is None:return
    value=valid_price_limits(q.get("u"),q.get("w"),"證交所 MIS",date)
    with limit_lock:
        limit_cache[(code.upper(),date)]=value
        if len(limit_cache)>2500:limit_cache.pop(next(iter(limit_cache)))

def parse_twse_limits(raw,date):
    if str(raw.get("stat","")).lower()!="ok" or str(raw.get("date"))!=date:
        raise ValueError("股價升降幅度日期不符")
    fields=raw["fields"]
    ic,iu,iw=(fields.index(k) for k in ("證券代號","漲停價","跌停價"))
    return {str(r[ic]).strip().upper():valid_price_limits(r[iu],r[iw],"證交所股價升降幅度",date)
            for r in raw["data"]}

limit_pool=ThreadPoolExecutor(max_workers=1,thread_name_prefix="price-limits")
limit_pending=set()

def refresh_limit_report(date):
    try:
        url="https://www.twse.com.tw/rwd/zh/variation/TWT84U?"+urlencode({"date":date,"response":"json","selectType":"ALLBUT0999"})
        rows=parse_twse_limits(http_json(url,timeout=5),date)
    except Exception:rows=None
    with limit_lock:
        limit_report_cache[date]=(now(),rows)
        limit_pending.discard(date)
        while len(limit_report_cache)>4:limit_report_cache.pop(next(iter(limit_report_cache)))

def official_price_limits(code,date):
    if code in FUTURES or kind(code)!="stock" or not date:return None
    key=(code.upper(),date)
    with limit_lock:
        if key in limit_cache:return limit_cache[key]
        hit=limit_report_cache.get(date)
        if (not hit or now()-hit[0]>(21600 if hit[1] is not None else 180)) and date not in limit_pending and len(limit_pending)<4:
            limit_pending.add(date)
            try:limit_pool.submit(refresh_limit_report,date)
            except Exception:limit_pending.discard(date)
        rows=hit[1] if hit else None
        return rows.get(code.upper()) if rows else None

def decorate_price_limits(code,q):
    if not q:return q
    return {**q,"price_limits":official_price_limits(code,q.get("d"))}


def get_quote(code):
    active=active_slot(code); q=None; reasons=[]
    mis_job=None
    if kind(code)=="stock":
        try:
            cached=q_cache.get(code.strip().lower(),QUOTE_TTL)
            if cached is not _MISS:q=check_quote(code,cached)
            else:mis_job=submit_stock_source(code,"mis_quote",mis_quote,0,raw=True)
        except Exception as e:reasons.append("證交所："+short(e))
    else:
        try:q=check_quote(code,mis_quote(code))
        except Exception as e:reasons.append("證交所："+short(e))
    if q and active and q["age"]<=30:
        result=accept_quote(code,q)
        if result:return decorate_price_limits(code,result),""
    h=history(code)
    q2=check_quote(code,quote_from_history(code,h)) if h.get("bars") else None
    if mis_job is not None:
        try:
            if mis_job.done() or not q2:
                q=check_quote(code,mis_job.result(timeout=0.5))
        except Exception as e:reasons.append("證交所："+short(e))
    if q and (not q2 or q["age"]<=q2["age"]+5): options=[q,q2]
    else:options=[q2,q]
    for p in options:
        if p:
            result=accept_quote(code,p)
            if result:
                note=p.get("note") or ""
                if p.get("stale_trade"):
                    note+="；最近有效行情，非即時；可能交易稀少或資料來源延遲"
                if active and p["src"]!="mis":note+="；分鐘行情，非逐筆即時"
                if active:note+="；資料時間距今約 %d 秒（不等於傳輸延遲）"%p["age"]
                return decorate_price_limits(code,result),note.strip("；")
    if kind(code)=="stock":
        with source_lock:prior=accepted.get(code)
        fallback=check_quote(code,prior)
        if fallback and (not active or not fallback.get("stale_trade")):
            note="保留已驗證行情；資料來源尚未提供更新"
            if active:note+="；資料時間距今約 %d 秒（不等於傳輸延遲）"%fallback["age"]
            return decorate_price_limits(code,fallback),note
    return None,"；".join(reasons+["行情暫不可用或已過期／早於目前行情；保留舊圖，非即時"])

class TableRows(HTMLParser):
    def __init__(self):
        super().__init__();self.rows=[];self.row=None;self.cell=None
    def handle_starttag(self,tag,attrs):
        if tag=="tr":self.row=[]
        elif tag in ("td","th") and self.row is not None:self.cell=[]
    def handle_data(self,s):
        if self.cell is not None:self.cell.append(s)
    def handle_endtag(self,tag):
        if tag in ("td","th") and self.cell is not None:
            self.row.append("".join(self.cell).strip());self.cell=None
        if tag=="tr" and self.row is not None:self.rows.append(self.row);self.row=None

def parse_taifex_report(html,code,contract=None):
    mode="一般交易時段行情表" if code=="TXFF" else "盤後交易時段行情表"
    pattern=r"(\d{4}/\d{2}/\d{2})\s*(?:&nbsp;|\s)*"+(r"08:45~13:45" if code=="TXFF" else r"15:00~次日05:00")
    match=re.search(pattern,html)
    td=re.search(r'<p[^>]*>\s*日期[：:]?\s*(\d{4}/\d{2}/\d{2})',html)
    if not match or not td or mode not in html:raise ValueError("期交所盤別或日期未確認")
    day=match[1].replace("/","-");parser=TableRows();parser.feed(html)
    rows=[r for r in parser.rows if len(r)>=9 and r[0]=="TX" and re.fullmatch(r"\d{6}",r[1])]
    if contract:rows=[r for r in rows if r[1]==contract]
    if not rows:raise ValueError("查無台指期月契約")
    row=min(rows,key=lambda r:r[1])
    o,h,l,c=map(num,row[2:6])
    if not valid_ohlc(h,l,c):raise ValueError("期交所高低價異常")
    sec=49500 if code=="TXFF" else 104400
    return {"date":day,"trade_date":td[1].replace("/","-"),"contract":row[1],"bars":[{"s":sec,"h":h,"l":l,"c":c}],"source":"taifex_daily","summary":{"o":o,"h":h,"l":l,"c":c,"volume":num(row[9] if code=="TXFF" else row[8])},"cname":FUTURES[code],"prev":None,"note":"期交所盤後摘要（無分鐘走勢）"}

def official_future_closed(code):
    # Use the public official daily report only when requested session has closed.
    dt=datetime.datetime.fromtimestamp(now(),TZ)
    day=dt.date()
    if code=="TXFF" and dt.hour*60+dt.minute<825:day-=datetime.timedelta(days=1)
    if code=="WTXP&":
        # Query the next official trading date; the report header gives actual session date.
        if dt.hour>=15:day+=datetime.timedelta(days=1)
        while day.weekday()>=5:day+=datetime.timedelta(days=1)
    else:
        while day.weekday()>=5:day-=datetime.timedelta(days=1)
    url=TAIFEX_DAILY+"?"+urlencode({"queryDate":day.strftime("%Y/%m/%d"),"commodity_id":"TX","marketCode":0 if code=="TXFF" else 1})
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":UA}),timeout=7) as r:html=r.read().decode("utf-8",errors="replace")
    report=parse_taifex_report(html,code)
    if report["trade_date"]!=day.isoformat() or freshness(report["date"],report["bars"][-1]["s"],code) is None:raise ValueError("期交所回傳日期不符或尚未收盤")
    return report

# TAIFEX publishes trade-date archives after a session has ended. Only the
# exchange-identified TX monthly contract and the exact calendar session enter
# the reconstructed candles. The archive contains both sessions and products.
TAIFEX_TICK_BASE="https://www.taifex.com.tw/file/taifex/Dailydownload/DailydownloadCSV/"
tick_lock=threading.Lock()
tick_history_cache={}

def parse_official_ticks(blob, official, code):
    target=datetime.date.fromisoformat(official["date"])
    next_day=target+datetime.timedelta(days=1)
    contract=official["contract"].encode("ascii")
    target_b=target.strftime("%Y%m%d").encode("ascii")
    next_b=next_day.strftime("%Y%m%d").encode("ascii")
    expected="Daily_"+official["trade_date"].replace("-","_")+".csv"
    bars={}; last_s=-1; first_s=None; count=0; volume=0
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        members=[i for i in z.infolist() if i.filename==expected]
        if len(members)!=1 or members[0].file_size>300_000_000:
            raise ValueError("期交所成交檔日期或大小不符")
        with z.open(members[0]) as f:
            header=f.readline().decode("cp950").strip().split(",")
            if header[:6]!=["成交日期","商品代號","到期月份(週別)","成交時間","成交價格","成交數量(B+S)"]:
                raise ValueError("期交所成交檔欄位不符")
            for line in f:
                row=line.split(b",",6)
                if len(row)<6 or row[1].strip()!=b"TX" or row[2].strip()!=contract:continue
                date=row[0].strip()
                if date not in (target_b,next_b):continue
                raw=int(row[3]);hh=raw//10000;mm=raw//100%100;ss=raw%100
                if hh>23 or mm>59 or ss>59:raise ValueError("成交時間無效")
                sec=hh*3600+mm*60+ss
                if code=="TXFF":
                    if date!=target_b or not 31500<=sec<=49500:continue
                elif date==target_b and sec>=54000:pass
                elif date==next_b and sec<=18000:sec+=86400
                else:continue
                px=float(row[4]);qty=int(row[5])
                if not math.isfinite(px) or px<=0 or qty<=0 or qty%2:raise ValueError("成交價格或口數無效")
                if sec<last_s:raise ValueError("期交所成交時間倒退")
                minute=sec//60*60
                if minute not in bars:bars[minute]={"s":minute,"o":px,"h":px,"l":px,"c":px,"v":0}
                b=bars[minute];b["h"]=max(b["h"],px);b["l"]=min(b["l"],px);b["c"]=px;b["v"]+=qty//2
                if first_s is None:first_s=sec
                last_s=sec;count+=1;volume+=qty//2
    bs=list(bars.values())
    if not bs:raise ValueError("官方成交檔找不到指定日期、盤別與契約")
    ref=official["summary"]
    if (bs[0]["o"],max(b["h"] for b in bs),min(b["l"] for b in bs),bs[-1]["c"])!=(ref["o"],ref["h"],ref["l"],ref["c"]):
        raise ValueError("逐筆重建 OHLC 與期交所盤後行情不一致")
    gaps=sum(max(0,(b["s"]-a["s"])//60-1) for a,b in zip(bs,bs[1:]))
    vol_ref=ref.get("volume")
    note=f"期交所逐筆成交重建；{len(bs)} 根分鐘K；OHLC 已核對"
    if gaps:note+=f"；無成交分鐘或缺口 {gaps} 根（不補造）"
    if vol_ref is not None and volume!=vol_ref:note+=f"；逐筆檔口數 {volume}，與盤後總量差 {abs(volume-vol_ref):g} 口"
    return {**official,"bars":bs,"source":"taifex_ticks","note":note,
            "tick_count":count,"tick_volume":volume,"first_trade_s":first_s,"last_trade_s":last_s,
            "close_snapshot_s":official["bars"][-1]["s"],"minute_gaps":gaps}

def official_tick_history(code, official):
    key=(code,official["date"],official["trade_date"],official["contract"])
    with tick_lock:
        cached=tick_history_cache.get(key)
        if cached and now()-cached[0]<(43200 if cached[1] else 300):
            if cached[1]:return cached[1]
            return None
        try:
            date=datetime.date.fromisoformat(official["trade_date"])
            url=TAIFEX_TICK_BASE+"Daily_"+date.strftime("%Y_%m_%d")+".zip"
            with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":UA}),timeout=18) as r:
                blob=r.read(30_000_001)
            if len(blob)>30_000_000:raise ValueError("期交所成交檔過大")
            data=parse_official_ticks(blob,official,code)
            provider_status[(code,"taifex_ticks")]="有效"
        except Exception as e:
            data=None;provider_status[(code,"taifex_ticks")]=short(e)
        tick_history_cache[key]=(now(),data)
        while len(tick_history_cache)>8:tick_history_cache.pop(next(iter(tick_history_cache)))
        return data


def cnyes_future_hist(code):
    end=int(now());sym="TWF:TXF:FUTURES"
    data=_cnyes_call(sym,1,end,end-4*86400)
    if not data:raise ValueError("鉅亨期貨無分鐘資料")
    q=data.get("quote") or {}
    if q.get("0")!=sym and q.get("800013")!=sym:raise ValueError("鉅亨期貨商品身分未確認")
    groups={}
    for i,t in enumerate(data["t"]):
        try:
            slot=future_slot(int(t),code)
            if not slot:continue
            h,l,c=(num(data[k][i]) for k in ("h","l","c"))
            if not valid_ohlc(h,l,c):continue
            ops=data.get("o") or []
            day,s=slot;groups.setdefault(day,{})[s]={"s":s,"h":h,"l":l,"c":c,"o":num(ops[i]) if i<len(ops) else None}
        except Exception:continue
    if not groups:raise ValueError("鉅亨目前只提供另一盤別")
    day=max(groups);bars=sorted(groups[day].values(),key=lambda b:b["s"])
    start=31500 if code=="TXFF" else 54000
    if bars[0]["s"]!=start:raise ValueError("缺少本盤開盤分鐘")
    gaps=sum(max(0,(b["s"]-a["s"])//60-1) for a,b in zip(bars,bars[1:]))
    return {"date":day,"bars":bars,"source":"cnyes_future","cname":FUTURES[code],"prev":None,
            "note":"近月連續商品；實際契約需官方核對，分鐘缺口 %d 根；不保證逐筆即時"%gaps}

def future_history(code):
    active=active_slot(code)
    # TAIFEX MIS live feed is not integrated: no guessed endpoint.
    official=None
    if not active:
        official=get_cached_source(code,"taifex_daily",official_future_closed,90)
        if official:
            ticks=official_tick_history(code,official)
            if ticks:
                future_saved[code]=ticks
                return ticks
    h=choose_history(code,[("cnyes_future",cnyes_future_hist),("wantgoo",wantgoo_hist)])
    if active:
        if not h:return {"error":"期貨目前無符合盤別及5分鐘新鮮度的行情；期交所即時串流尚未接入"}
        # A continuous series does not identify the actual contract. Flag it explicitly.
        h=dict(h);h["note"]=h.get("note","")+"；契約月份及交易日未獨立驗證，僅供觀察"
        day=datetime.date.fromisoformat(active[0])
        if 14<=day.day<=23:h["note"]+="；接近可能換月區間，請核對契約，勿跨契約合併"
        future_saved[code]=h
        return h
    old=future_saved.get(code)
    if old and (not h or old["date"]>h["date"] or (old.get("source")=="taifex_ticks" and old["date"]==h["date"])):h=old
    if official:
        if h and h["date"]==official["date"]:
            if h.get("source")=="taifex_ticks" and h.get("contract")==official.get("contract"):
                return h
            if h.get("source")=="taifex_daily":
                h=official
                future_saved[code]=h
                return h
            hb=h["bars"]; ref=official["summary"]
            if (max(b["h"] for b in hb),min(b["l"] for b in hb),hb[-1]["c"])==(ref["h"],ref["l"],ref["c"]):
                # Generate a stable status from current bars, never append to a cached note.
                gaps=sum(max(0,(b["s"]-a["s"])//60-1) for a,b in zip(hb,hb[1:]))
                label=SOURCE_LABELS.get(h.get("source"),h.get("source","分鐘行情"))
                h={**h,"contract":official["contract"],"trade_date":official["trade_date"],"note":f"{label}分鐘行情；盤後 OHLC 與期交所一致"+(f"；分鐘缺口 {gaps} 根" if gaps else "")}
            else:h=official
        elif not h or official["date"]>=h["date"]:h=official
    if h:future_saved[code]=h;return h
    return {"error":"期貨日夜盤暫無已驗證行情"}

def future_quote(code):
    h=future_history(code)
    if not h.get("bars"):return None,h.get("error","期貨無資料")
    q=check_quote(code,quote_from_history(code,h))
    if q:q=accept_quote(code,q)
    return (q,h.get("note","")) if q else (None,"期貨資料過期或早於目前行情")

def diag_v51(code):
    h=future_history(code) if code in FUTURES else history(code)
    q,n=future_quote(code) if code in FUTURES else get_quote(code)
    return {"version":"5.1.18","code":code,"quote":q,"note":n,"history":_brief(h),
      "providers":{k[1]:v for k,v in provider_status.copy().items() if k[0]==code},
      "MIS":{"cooling":mis.cooling(),"last_error":mis.last_err},"max_age":MAX_AGE,"tpex":tpex_cache.get("status"),"stock_jobs":len(stock_jobs)}


# ---------------- V5.1.5: fixed, previous-session CDP ----------------
from decimal import Decimal, ROUND_HALF_UP

cdp_cache=TTLCache()
cdp_calendar_cache=TTLCache()
cdp_lock=threading.RLock()

def cdp_levels(h,l,c):
    if not valid_ohlc(h,l,c):raise ValueError("前盤高低收無效")
    h,l,c=map(lambda v:Decimal(str(v)), (h,l,c))
    mid=(h+l+2*c)/4
    r=h-l
    # Round only for display; do not round intermediate CDP.
    return {k:float(v.quantize(Decimal("0.01"),rounding=ROUND_HALF_UP))
            for k,v in {"AH":mid+r,"NH":2*mid-l,"NL":2*mid-h,"AL":mid-r}.items()}

def cdp_day(s):
    d=to_ymd(s)
    if not d:return None
    try:return datetime.datetime.strptime(d,"%Y%m%d").date().isoformat()
    except ValueError:return None

def cdp_months(day):
    month=(datetime.date.fromisoformat(day)-datetime.timedelta(days=1)).replace(day=1)
    return [month,(month-datetime.timedelta(days=1)).replace(day=1)]

def cdp_table(raw, code, month):
    if str(raw.get("stat","")).lower()!="ok":return {}
    tables=raw.get("tables") or [raw]
    for table in tables:
        fields=table.get("fields") or []
        title=str(table.get("title",""))+" "+str(raw.get("title",""))
        if kind(code)=="stock" and not re.search(r"(?<![0-9A-Za-z])"+re.escape(code)+r"(?![0-9A-Za-z])",title,re.I):
            continue
        keys=[("日期","資料日期"),("最高價","最高指數","最高"),("最低價","最低指數","最低"),("收盤價","收盤指數","收盤","收市")]
        try:idx=[next(i for i,f in enumerate(fields) if str(f).strip() in names) for names in keys]
        except StopIteration:continue
        rows={}
        for row in table.get("data",[]):
            try:
                day=cdp_day(row[idx[0]]);h,l,c=[num(row[i]) for i in idx[1:]]
                if day and day.startswith(month.strftime("%Y-%m")) and valid_ohlc(h,l,c):
                    rows[day]=(h,l,c)
            except (IndexError,TypeError):continue
        if rows:return rows
    return {}

def cdp_twse_month(code,month):
    ep="https://www.twse.com.tw/indicesReport/MI_5MINS_HIST" if kind(code)=="tse_index" else "https://www.twse.com.tw/rwd/zh/afterTrading/STOCK_DAY"
    params={"date":month.strftime("%Y%m%d"),"response":"json"}
    if kind(code)=="stock":params["stockNo"]=code
    return cdp_table(http_json(ep+"?"+urlencode(params),timeout=5),code,month)

def cdp_tpex_month(code,month):
    url="https://www.tpex.org.tw/www/zh-tw/afterTrading/tradingStock?"+urlencode({"code":code,"date":month.strftime("%Y/%m/%d"),"id":"","response":"json"})
    return cdp_table(http_json(url,timeout=5),code,month)

def previous_market_day(day):
    # Official monthly TAIEX daily history is a market calendar, not weekday guessing.
    for month in cdp_months(day):
        k=month.isoformat()
        with cdp_lock:rows=cdp_calendar_cache.get(k,600)
        if rows is _MISS:
            try:rows=cdp_twse_month("0000",month)
            except Exception:rows={}
            with cdp_lock:cdp_calendar_cache.put(k,rows)
        if not rows:
            # Do not jump over an unavailable more recent month.
            return None
        earlier=[d for d in rows if d<day]
        if earlier:
            prior=max(earlier)
            return prior,rows[prior]
    return None

def cdp_daily_cnyes(code, day):
    sym=cnyes_symbol(code)
    end=int(iso_epoch(day,86399));start=end-32*86400
    data=_cnyes_call(sym,"D",end,start) or _cnyes_call(sym,"D",start,end)
    if not data:return {}
    out={}
    for t,h,l,c in zip(data["t"],data.get("h",[]),data.get("l",[]),data["c"]):
        try:
            d=ymd_from_epoch_tw(int(t));h,l,c=map(num,(h,l,c))
            if valid_ohlc(h,l,c):out[d]=(h,l,c)
        except Exception:continue
    return out

def cdp_daily_yahoo(code,day):
    k=kind(code);c=code.upper()
    syms=["^TWII"] if k=="tse_index" else ["^TWOII"] if k=="otc_index" else [c+".TW",c+".TWO"]
    period2=int(iso_epoch(day,86399));period1=period2-32*86400
    for sym in syms:
        try:
            raw=http_json(YH+quote(sym)+"?"+urlencode({"interval":"1d","period1":period1,"period2":period2,"includePrePost":"false"}),timeout=5)
            r=raw["chart"]["result"][0]
            if r["meta"]["symbol"].upper()!=sym.upper():continue
            q=r["indicators"]["quote"][0];out={}
            for t,h,l,c in zip(r["timestamp"],q["high"],q["low"],q["close"]):
                h,l,c=map(num,(h,l,c))
                if valid_ohlc(h,l,c):out[ymd_from_epoch_tw(int(t))]=(h,l,c)
            if out:return out
        except Exception:continue
    return {}

def cdp_select(rows,day,expected,ref=None,official=False):
    dates=[d for d in rows if d<day]
    if not dates:return None
    d=max(dates)
    if expected and d!=expected:return None
    if not expected and (datetime.date.fromisoformat(day)-datetime.date.fromisoformat(d)).days>14:return None
    if not expected and not official:
        # A daily fallback without a confirmed market calendar must match previous
        # close; prevent stale/split-adjusted rows from silently becoming pivots.
        if ref is None or not math.isclose(rows[d][2],ref,abs_tol=0.011,rel_tol=1e-7):return None
        if (datetime.date.fromisoformat(day)-datetime.date.fromisoformat(d)).days>14:return None
    if not official and ref is not None and not math.isclose(rows[d][2],ref,abs_tol=0.011,rel_tol=1e-7):return None
    return d,rows[d]

def cdp_future_prior(code,day,contract,trade_date):
    if not contract or not re.fullmatch(r"\d{6}",contract) or not trade_date:
        raise ValueError("期貨契約／交易日未確認，暫不顯示CDP")
    if code=="TXFF" and trade_date!=day:raise ValueError("期貨日盤日期不符")
    if code=="WTXP&" and trade_date<=day:raise ValueError("期貨夜盤交易日不符")
    prior=previous_market_day(trade_date)
    if not prior:raise ValueError("前一交易日未確認")
    prev=prior[0]
    url=TAIFEX_DAILY+"?"+urlencode({"queryDate":prev.replace("-","/"),"commodity_id":"TX","marketCode":0 if code=="TXFF" else 1})
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":UA}),timeout=7) as r:
        report=parse_taifex_report(r.read().decode("utf-8",errors="replace"),code,contract)
    # Same actual contract and same session, never the continuous series.
    if report["trade_date"]!=prev or report["contract"]!=contract or report["date"]>=day:
        raise ValueError("前盤契約或交易日不符")
    s=report["summary"]
    return report["date"],(s["h"],s["l"],s["c"]),"期交所同契約同盤別",prev

def cdp_fetch(code,day,contract=None,trade_date=None,ref=None):
    date=datetime.date.fromisoformat(day)
    if date.isoformat()!=day or day>tw_today():raise ValueError("行情日期無效")
    if code in FUTURES:
        d,ohlc,src,prev_trade=cdp_future_prior(code,day,contract,trade_date)
    else:
        prior=previous_market_day(day);expected=prior[0] if prior else None
        hit=None;src=None;prev_trade=None
        if kind(code)=="tse_index" and prior:
            hit=prior;src="證交所指數日行情"
        elif kind(code)=="otc_index" and expected:
            h=official_index5(code,expected)
            if h:
                bs=h["bars"];hit=(expected,(max(b["h"] for b in bs),min(b["l"] for b in bs),bs[-1]["c"]))
                src="櫃買中心官方5秒"
        elif kind(code)=="stock":
            for label,fn in [("證交所日行情",cdp_twse_month),("櫃買中心日行情",cdp_tpex_month)]:
                for month in cdp_months(day):
                    try:rows=fn(code,month)
                    except Exception:break
                    hit=cdp_select(rows,day,expected,ref,True)
                    if hit:src=label;break
                    if expected and expected.startswith(month.strftime("%Y-%m")):break
                if hit:break
        if not hit:
            for label,fn in [("鉅亨網日行情",cdp_daily_cnyes),("Yahoo日行情",cdp_daily_yahoo)]:
                try:hit=cdp_select(fn(code,day),day,expected,ref)
                except Exception:hit=None
                if hit:src=label;break
        if not hit:raise ValueError("前一交易日完整高低收未取得或日期／昨收不符")
        d,ohlc=hit
    h,l,c=ohlc
    levels=cdp_levels(h,l,c)
    return {"code":code,"date":day,"basis_date":d,"basis_trade_date":prev_trade,"contract":contract,
            "h":h,"l":l,"c":c,"source":src,"basis_verified":bool(code in FUTURES or (expected and d==expected)),**levels}

def get_cdp(code,day,contract=None,trade_date=None,ref=None):
    key=(code,day,contract,trade_date,ref)
    with cdp_lock:cached=cdp_cache.get(key,3600)
    if cached is not _MISS:
        if (not cached.get("error") and cached.get("basis_verified")) or cdp_cache.get(key,90) is not _MISS:return cached
    try:result=cdp_fetch(code,day,contract,trade_date,ref)
    except Exception as e:result={"error":short(e)}
    with cdp_lock:cdp_cache.put(key,result)
    return result


# ---------------------------------------------------------------- 網頁伺服器
class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _request_log(self, event, detail=""):
        # Only log the endpoint, not the query string or credentials.
        route = getattr(self, "_route", "unknown")
        elapsed = max(0.0, time.monotonic() - getattr(self, "_request_started", time.monotonic()))
        print("[HTTP] %s route=%s elapsed=%.2fs%s" %
              (event, route, elapsed, (" "+detail) if detail else ""), flush=True)

    def _send(self, body, ctype):
        try:
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError) as e:
            # A browser or proxy has closed this socket. Do not try sending a
            # second JSON response to the already-disconnected peer.
            self.close_connection = True
            self._request_log("CLIENT_DISCONNECTED", type(e).__name__)
            return
        if time.monotonic() - getattr(self, "_request_started", time.monotonic()) >= 10:
            self._request_log("SLOW_RESPONSE")

    def _json(self, obj, indent=None):
        self._send(json.dumps(obj, ensure_ascii=False, indent=indent).encode("utf-8"), "application/json; charset=utf-8")

    def do_GET(self):
        self._request_started = time.monotonic()
        u = urlparse(self.path)
        self._route = u.path if u.path in ("/","/healthz","/names-status","/search","/api","/hist","/diag","/cdp") else "other"
        if u.path == "/healthz":
            # Lightweight liveness check: no stock APIs, no data-source locks.
            self._json({"status":"ok","version":"5.1.18"}); return
        if u.path == "/names-status":
            self._json(names_status()); return
        if u.path == "/search":
            self._json(search_names(parse_qs(u.query).get("q", [""])[0][:80])); return
        if u.path in ("/api", "/hist", "/diag", "/cdp"):
            try:
                code = clean_code(parse_qs(u.query).get("code", ["0000"])[0])
                if u.path == "/cdp":
                    params=parse_qs(u.query)
                    arg=lambda k:params.get(k,[None])[0]
                    self._json(get_cdp(code,arg("date"),arg("contract"),arg("trade_date"),num(arg("prev"))))
                elif u.path == "/api":
                    q, note = future_quote(code) if code in FUTURES else get_quote(code)
                    if q is not None:
                        q={**q,"n":display_name(code,q.get("n")) or code}
                    self._json({"error": note} if q is None else
                               {"msgArray": [q], "note": note, "src": q.get("src", "mis")})
                elif u.path == "/hist":
                    h=with_opening(code,future_history(code) if code in FUTURES else history(code))
                    if h.get("bars"):h={**h,"cname":display_name(code,h.get("cname"),h.get("name"))}
                    self._json(h)
                else:
                    self._json(diag_v51(code), indent=1)
            except Exception as e:
                self._request_log("REQUEST_ERROR", type(e).__name__)
                self._json({"error": "%s" % e})
        else:
            self._send(PAGE.encode("utf-8"), "text/html; charset=utf-8")



PAGE = r"""<!DOCTYPE html>
<html lang="zh-Hant"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>盤中多空力道監控表</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#0b0d12;color:#e6e9f0;font-family:-apple-system,"Noto Sans TC","PingFang TC","Microsoft JhengHei",sans-serif}
.wrap{max-width:980px;margin:0 auto;padding:14px}
.bar{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-bottom:10px}
input,select,button{font-size:15px;padding:8px 10px;border-radius:8px;border:1px solid #2b3242;background:#151a24;color:#e6e9f0}
/* 代號輸入格與更新秒數：背景、邊框各提亮約 10% 明度（淺灰系），手機上比較看得清楚 */
input,select{color-scheme:dark;background:#30343e;border-color:#626875;color:#f2f4f8}
input::placeholder{color:#8f98ad}
input:focus,select:focus{outline:none;border-color:#7d93d0}
input{width:100%;font-size:16px}.searchwrap{position:relative;flex:1;min-width:120px}#suggest{position:absolute;top:100%;left:0;right:0;z-index:10;background:#30343e;border:1px solid #626875;border-radius:8px;max-height:280px;overflow:auto}#suggest button{display:block;width:100%;text-align:left;background:transparent;border:0;border-bottom:1px solid #626875;border-radius:0}.bar .kv{flex-basis:100%}
button{background:#2f5fd0;border-color:#2f5fd0;cursor:pointer}
.quoteRow,.levelRow,.levelGroup,.metadata{display:flex;flex-wrap:wrap;align-items:baseline;min-width:0}
.quoteRow{gap:8px 18px;margin:8px 0}
.quoteBadges{display:inline-flex;align-items:baseline;flex-wrap:wrap;gap:8px;max-width:100%}
.levelRow{gap:10px 16px;margin:8px 0}
.levelGroup{gap:8px 14px;max-width:100%}
.levelGroup .kv,#cdpValues .kv,#cdpPower{white-space:nowrap}
.extraLevels{border-left:1px solid #626875;padding-left:16px}
.metadata{gap:4px;margin:10px 0 4px;flex-direction:column;align-items:flex-start}
#cdpPriorToggle{display:inline-flex;align-items:center;gap:5px;cursor:pointer}
#cdpShowPrior{width:16px;height:16px;margin:0;accent-color:#2f5fd0}
.metadata #tm{overflow-wrap:anywhere}
#cdpBasis{overflow-wrap:anywhere}
.name{font-size:20px;font-weight:700}
.px{font-size:26px;font-weight:700}
.px.limit-up,.px.limit-down{color:#fff;border-radius:5px;padding:2px 8px;display:inline-block;line-height:1.2}.px.limit-up{background:#d91f30}.px.limit-down{background:#008c49}
.badge{padding:4px 12px;border-radius:999px;font-weight:700}
#openGap{border:1px solid currentColor}
.up{color:#ff4d5a}.dn{color:#27c97a}.mid{color:#e6c453}.prevHigh{color:#f7a64d}.prevLow{color:#b599f5}
.b-up{background:#3a1d22;color:#ff6b76}.b-dn{background:#173326;color:#43d08a}.b-mid{background:#3a3318;color:#e6c453}.b-no{background:#1b2029;color:#9099ad}
.kv{font-size:14px;color:#9099ad}.kv b{font-size:17px}
canvas{touch-action:pan-y;width:100%;height:560px;display:block;background:#000;border:1px solid #6b1a1a;border-radius:6px}
.modebar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin:4px 0 8px}
.modepill{display:inline-flex;border:1px solid #555d70;border-radius:999px;padding:2px;background:#202430;gap:2px;flex-shrink:0}
.modepill button{border:0;background:transparent;color:#aab2c3;font-size:12px;font-weight:700;padding:5px 10px;line-height:1.2;border-radius:999px}
.modepill button[aria-pressed=true]{background:#2f5fd0;color:white}
.modepill button:focus-visible{outline:2px solid #b8caff;outline-offset:2px}
#cdpBasis{font-size:12px;color:#8fb4ff}
#cdpValues{display:flex;gap:8px 16px;flex-wrap:wrap;margin:8px 0}
[hidden]{display:none!important}
.dtl{font-size:15px;font-weight:700;color:#8fb4ff;margin:0}
.msg{font-size:13px;color:#9099ad;margin-top:8px}
@media(max-width:600px){canvas{height:460px}.extraLevels{border-left:0;padding-left:0}.levelRow{column-gap:14px}.metadata{flex-direction:column;align-items:flex-start}}
</style></head><body><div class="wrap">
<div class="bar">
 <div class="searchwrap"><input id="code" autocomplete="off" aria-label="輸入股號或股名" placeholder="輸入股號或股名"><div id="suggest" hidden></div></div>
 <label>更新 <select id="iv"><option value="3000">3 秒</option><option value="5000" selected>5 秒</option></select></label>
 <button id="go">查詢</button>
 <span class="kv">0000 加權｜OTC 櫃買｜TXFF 日盤｜WTXP&amp; 夜盤</span>
</div>
<div class="modebar"><div class="modepill" role="group" aria-label="指標切換"><button type="button" id="modeBull" aria-pressed="true">強弱關價</button><button type="button" id="modeCDP" aria-pressed="false">CDP</button></div><label id="cdpPriorToggle" class="kv" hidden><input type="checkbox" id="cdpShowPrior"> 顯示昨高／昨低</label></div>
<div class="quoteRow">
 <span class="name" id="nm">–</span><span class="px" id="px">–</span><span id="chg"></span>
 <span class="quoteBadges" id="quoteBadges"><span class="badge b-no" id="openGap" hidden></span><span class="badge b-no" id="bd">等待資料</span></span>
 <span class="kv" id="cdpPower" hidden>力道 <b id="cdpPw">–</b></span>
</div>
<div class="levelRow" id="bullValues">
 <div class="levelGroup">
  <span class="kv bullLevel" id="wrap_sv">強關 <b class="up" id="sv">–</b></span>
  <span class="kv bullLevel" id="wrap_wv">弱關 <b class="dn" id="wv">–</b></span>
  <span class="kv">力道 <b id="pw">–</b></span>
 </div>
 <div class="levelGroup extraLevels">
  <span class="kv bullLevel" id="wrap_ov">昨高 <b class="prevHigh" id="ov">–</b></span>
  <span class="kv bullLevel" id="wrap_uv">昨低 <b class="prevLow" id="uv">–</b></span>
 </div>
</div>
<div id="cdpValues" hidden>
 <span class="kv">AH <b class="up" id="cdpAH">–</b></span>
 <span class="kv">NH <b class="up" id="cdpNH">–</b></span>
 <span class="kv">NL <b class="dn" id="cdpNL">–</b></span>
 <span class="kv">AL <b class="dn" id="cdpAL">–</b></span>
</div>
<canvas id="cv"></canvas>
<div class="metadata">
 <div class="dtl" id="dt">資料日期：讀取中…</div>
 <span class="kv" id="tm"></span>
</div>
<div id="cdpBasis" hidden></div>
<div class="msg" id="msg" style="color:#ffb454"></div>
<div class="msg" id="legend">紅實線＝強關 0.618；綠實線＝弱關 0.382；橘虛線＝昨高；紫虛線＝昨低（前一交易日，期貨為同契約同盤別）。白線為成交走勢及昨收（如可取得）。柱狀為區間位置法 −100～100。高低點僅以有效成交及 OHLC 標示；若只有盤中累計極值而無成交時間，標示於側邊。分鐘行情與逐筆行情不同；過期報價不更新。</div>
</div>
<script>
var $=function(i){return document.getElementById(i)};
var code="0000",timer=null,series=[],meta={},histNote="",raw=[],T0=9*3600,T1=13.5*3600;
function f(n,d){return isFinite(n)?n.toLocaleString("en-US",{minimumFractionDigits:d==null?2:d,maximumFractionDigits:d==null?2:d}):"–"}
function secs(t){var p=(t||"").split(":");return p.length<3?null:(+p[0])*3600+(+p[1])*60+(+p[2])}
function setMsg(s){$("msg").textContent=s||""}
function p2(n){return(n<10?"0":"")+n}
function fmtT(s){s=Math.floor(s)%86400;return p2(Math.floor(s/3600))+":"+p2(Math.floor(s%3600/60))+":"+p2(s%60)}
function todayStr(){var d=new Date(Date.now()+8*3600000);return d.getUTCFullYear()+"-"+p2(d.getUTCMonth()+1)+"-"+p2(d.getUTCDate())}
function inSession(){var d=new Date(Date.now()+8*3600000),w=d.getUTCDay(),s=d.getUTCHours()*3600+d.getUTCMinutes()*60;return w>0&&w<6&&s>=8*3600+55*60&&s<=13*3600+35*60}
function mkPt(s,p,hi,lo){var S=lo+(hi-lo)*0.618,W=lo+(hi-lo)*0.382;return{s:s,p:p,S:S,W:W,O:lo+(hi-lo)*0.786,U:lo+(hi-lo)*0.214,pw:hi>lo?((p-lo)/(hi-lo))*200-100:0,h:hi,l:lo}}
function rebuild(){
  var bars=raw.slice();
  if(meta.o!=null&&bars.length&&bars[0].s>T0)bars.unshift({s:T0,h:meta.o,l:meta.o,c:meta.o});
  var hi=-Infinity,lo=Infinity;
  series=bars.map(function(b){hi=Math.max(hi,b.h);lo=Math.min(lo,b.l);return mkPt(b.s,b.c,hi,lo)});
}
var generation=0, cursor=null;
var indicatorMode="bull",cdpData=null,cdpKey="",cdpPending=false,cdpAttempt=0,cdpError="",cdpRequest=0;
var bullLegend=$("legend").textContent;
function cdpIdentity(){return [code,meta.d||"",meta.contract||"",meta.trade_date||""].join("|")}
function clearCDP(){cdpData=null;cdpKey="";cdpPending=false;cdpAttempt=0;cdpError="";cdpRequest++}
function activeCDP(){
 return cdpKey===cdpIdentity()&&cdpData&&cdpData.date===meta.d?cdpData:null;
}
function activePrior(){
 var v=activeCDP();
 return v&&v.code===code&&v.basis_verified===true&&[v.h,v.l,v.c].every(Number.isFinite)&&v.h>=v.c&&v.c>=v.l?v:null;
}
// Remember actual session values once; only a more authoritative source can replace them.
var gapSourceRank={mis:0,taifex_daily:0,taifex_ticks:0,tpex:0,twse_index5:1,tpex_index5:1,twse:2,cnyes:3,wantgoo:4,yahoo:5};
function priceValue(v){if(v==null||typeof v==="boolean"||String(v).trim()==="")return null;var n=Number(String(v).replace(/,/g,""));return Number.isFinite(n)&&n>0?n:null}
function rememberGap(open,openSrc,ref,refSrc){
 var key=cdpIdentity();
 if(!meta.d)return;
 if((code==="TXFF"||code==="WTXP&")&&(!meta.contract||!meta.trade_date))return;
 if(!meta.gapData||meta.gapData.key!==key)meta.gapData={key:key};
 var d=meta.gapData,o=priceValue(open),r=priceValue(ref);
 if(o!==null&&Object.prototype.hasOwnProperty.call(gapSourceRank,openSrc)&&(d.open==null||gapSourceRank[openSrc]<gapSourceRank[d.openSrc])){d.open=o;d.openSrc=openSrc}
 if(r!==null&&Object.prototype.hasOwnProperty.call(gapSourceRank,refSrc)&&(d.ref==null||gapSourceRank[refSrc]<gapSourceRank[d.refSrc])){d.ref=r;d.refSrc=refSrc}
}
function renderOpenGap(){
 var b=$("openGap"),d=meta.gapData,prior=activePrior();
 b.hidden=true;b.textContent="";b.title="";
 if(indicatorMode!=="bull"||!d||d.key!==cdpIdentity()||!d.open)return;
 var ref=d.ref||(prior&&prior.c);
 if(!ref)return;
 var delta=d.open-ref,pct=delta/ref*100,flat=Math.abs(delta)<1e-9;
 var text=flat?"平開 0.00%":(delta>0?"開高 ":"開低 ")+(Math.abs(pct)<0.005?"<0.01":f(Math.abs(pct)))+"%";
 b.className="badge "+(flat?"b-mid":delta>0?"b-up":"b-dn");
 b.textContent=text;b.hidden=false;
 b.title="開盤 "+f(d.open)+"｜開盤來源："+(sourceNames[d.openSrc]||d.openSrc)+"｜比較基準 "+f(ref)+"（"+(d.ref?"行情昨收／參考價："+(sourceNames[d.refSrc]||d.refSrc):"已核對前盤收盤："+prior.source)+"）";
}
var cdpShowPrior=false;
$("cdpShowPrior").addEventListener("change",function(){cdpShowPrior=this.checked;draw()});
function chartRightMargin(){return indicatorMode==="cdp"&&!cdpShowPrior?64:82}
function renderCDP(){
 var enabled=indicatorMode==="cdp",v=activeCDP(),prior=activePrior();
 $("modeBull").setAttribute("aria-pressed",String(!enabled));$("modeCDP").setAttribute("aria-pressed",String(enabled));
 $("bullValues").hidden=enabled;$("cdpPower").hidden=!enabled;
 $("cdpValues").hidden=!enabled;$("cdpBasis").hidden=false;
 $("cdpPriorToggle").hidden=!enabled;
 $("cdpShowPrior").checked=cdpShowPrior;
 $("cdpShowPrior").title=prior?"顯示已核對之昨高與昨低":"尚無已核對昨高／昨低資料";
 ["AH","NH","NL","AL"].forEach(k=>$("cdp"+k).textContent=v?f(v[k]):"–");
 $("ov").textContent=prior?f(prior.h):"–";$("uv").textContent=prior?f(prior.l):"–";
 $("cdpBasis").textContent=v?"CDP基準："+v.basis_date.replace(/-/g,"/")+(v.basis_trade_date&&v.basis_trade_date!==v.basis_date?"（交易日 "+v.basis_trade_date+"）":"")+"｜"+v.source:cdpPending?"CDP 前盤資料讀取中…":cdpError?"CDP 暫無資料："+cdpError:"等待前一交易日資料";
 if(!enabled)$("cdpBasis").textContent=prior?"昨高／昨低基準："+prior.basis_date.replace(/-/g,"/")+(prior.basis_trade_date&&prior.basis_trade_date!==prior.basis_date?"（交易日 "+prior.basis_trade_date+"）":"")+"｜"+prior.source:cdpPending?"前盤高低價讀取中…":v?"前一交易日未確認，暫不顯示昨高／昨低":cdpError?"昨高／昨低暫無資料："+cdpError:"等待前一交易日資料";
 $("legend").textContent=enabled?"CDP：前一交易日高低收固定計算；AH／AL 虛線，NH／NL 實線。期貨採同契約同盤別前一交易日。白線為成交走勢及昨收（如可取得）；AH／AL 為參考線，不預測漲跌。勾選可顯示昨高（橘虛線）及昨低（紫虛線）。力道仍為當盤區間位置法 −100～100。":bullLegend;
}
async function ensureCDP(){
 if(!meta.d||!series.length)return;
 var key=cdpIdentity();
 if(cdpKey!==key){clearCDP();cdpKey=key}
 if((cdpData&&(indicatorMode==="cdp"||activePrior()))||cdpPending||Date.now()-cdpAttempt<90000)return;
 cdpPending=true;cdpAttempt=Date.now();cdpError="";
 var token=++cdpRequest,g=generation,params=new URLSearchParams({code:code,date:meta.d});
 if(meta.contract)params.set("contract",meta.contract);
 if(meta.trade_date)params.set("trade_date",meta.trade_date);
 if(Number.isFinite(meta.y))params.set("prev",meta.y);
 renderCDP();renderRegime(series.at(-1));
 try{
  var response=await fetch("/cdp?"+params.toString(),{cache:"no-store"}),v=await response.json();
  if(g!==generation||token!==cdpRequest||key!==cdpIdentity())return;
  if(v.error)cdpError=v.error;
  else if(v.code===code&&v.date===meta.d&&typeof v.basis_date==="string"&&v.basis_date<meta.d&&(!meta.contract||v.contract===meta.contract)&&["AH","NH","NL","AL"].every(k=>Number.isFinite(v[k]))&&v.AH>=v.NH&&v.NH>=v.NL&&v.NL>=v.AL)cdpData=v;
  else cdpError="CDP 日期／數值未通過驗證";
 }catch(e){if(g===generation&&token===cdpRequest&&key===cdpIdentity())cdpError="前盤資料連線失敗"}
 finally{if(g===generation&&token===cdpRequest&&key===cdpIdentity()){cdpPending=false;renderCDP();renderRegime(series.at(-1));draw()}}
}
function switchMode(mode){indicatorMode=mode;renderCDP();refresh()}
$("modeBull").onclick=()=>switchMode("bull");$("modeCDP").onclick=()=>switchMode("cdp");
var marketRequests=new Set();
async function request(path,my){
 var controller=new AbortController();marketRequests.add(controller);
 var timeout=setTimeout(()=>controller.abort(),(my==="TXFF"||my==="WTXP&"||my==="0000"||my==="OTC")?45000:15000);
 try{var r=await fetch(path+"?code="+encodeURIComponent(my),{cache:"no-store",signal:controller.signal});if(!r.ok)throw Error("HTTP "+r.status);return await r.json()}
 finally{clearTimeout(timeout);marketRequests.delete(controller)}
}
var sourceNames={mis:"證交所 MIS",twse:"證交所分鐘行情",cnyes:"鉅亨網",cnyes_future:"鉅亨台指期",wantgoo:"玩股網",yahoo:"Yahoo",tpex:"櫃買中心日行情",taifex_daily:"期交所盤後行情",taifex_ticks:"期交所逐筆重建",twse_index5:"證交所官方5秒",tpex_index5:"櫃買中心官方5秒"};
var historyPoints=[],livePoints=[],stale=false,lastSource="";
function resetDay(d){clearCDP();series=[];historyPoints=[];livePoints=[];meta.d=d;meta.gapData=null;meta.y=undefined;meta.priceLimits=null;meta.contract=null;meta.trade_date=null;meta.histSource=null;meta.histNote="";meta.quoteNote="";cursor=null;stale=false}
function merge(){
 var map=new Map();historyPoints.forEach(p=>map.set(p.s,p));livePoints.forEach(p=>{var b=map.get(p.s);map.set(p.s,b?{...p,h:Math.max(p.h,b.h),l:Math.min(p.l,b.l),bh:Math.max(p.bh,b.bh),bl:Math.min(p.bl,b.bl)}:p)});
 var hi=-Infinity,lo=Infinity;series=Array.from(map.values()).sort((a,b)=>a.s-b.s).map(p=>{
   hi=Math.max(hi,p.h);lo=Math.min(lo,p.l);return Object.assign(mkPt(p.s,p.p,hi,lo),{bh:p.bh,bl:p.bl,summary:p.summary})
 });
}
async function loadHist(my,g){try{
 var h=await request("/hist",my);if(g!==generation)return;if(h.error||!h.bars||!h.bars.length){if(!series.length)setMsg(h.error||"等待有效歷史行情");return;}
 if(meta.d&&h.date<meta.d)return;
 if(meta.d!==h.date)resetDay(h.date);
 if(meta.contract&&h.contract&&meta.contract!==h.contract)return;
 // Keep the newest quote, never allow older history to overwrite.
 var exactSources=["taifex_ticks","twse_index5","tpex_index5"];
 if(exactSources.includes(h.source)&&meta.histSource!==h.source){
    historyPoints=[];livePoints=[];meta.quoteNote="";meta.src=h.source;
  }
  if(exactSources.includes(meta.histSource)&&h.source!==meta.histSource)return;
  if(h.source==="tpex"&&historyPoints.length>1)return;
 if(h.source==="taifex_daily"&&historyPoints.length>1){historyPoints=[];livePoints=[];}
 var lastHistory=historyPoints.at(-1);
 if(lastHistory&&h.bars.at(-1).s<lastHistory.s)return;
 meta.histSource=h.source;meta.histNote=h.note||"";
 if(!livePoints.length)meta.active=!!h.active;
 historyPoints=h.bars.map(b=>({s:b.s,p:b.c,h:b.h,l:b.l,bh:b.h,bl:b.l,summary:h.source==="taifex_daily"||h.source==="tpex"}));
 if(!livePoints.length||h.bars.at(-1).s>livePoints.at(-1).s){meta.src=h.source;rememberName(h.cname||h.name);meta.contract=h.contract||meta.contract;meta.trade_date=h.trade_date||meta.trade_date;if(h.prev!=null)meta.y=h.prev;stale=!!h.stale_trade;setMsg(h.note||"")}else if(h.contract){meta.contract=h.contract;meta.trade_date=h.trade_date||meta.trade_date}
 rememberGap(h.open,h.open_source,h.prev,h.source);
 showNotes();merge();refresh();
 }catch(e){if(g===generation&&!series.length)setMsg("歷史走勢暫時無法取得")}}
async function live(my,g){try{
 var j=await request("/api",my);if(g!==generation)return;
 if(j.error){stale=true;setMsg(j.error);refresh();return}
 var m=j.msgArray[0],d=m.d&&m.d.replace(/^(\d{4})(\d{2})(\d{2})$/,"$1-$2-$3"),z=parseFloat(m.z),h=parseFloat(m.h),l=parseFloat(m.l),ts=m.s==null?secs(m.t):m.s;
 if(!d||![z,h,l,ts].every(Number.isFinite)||l>z||z>h){stale=true;setMsg("等待有效成交及高低價");refresh();return}
 if(meta.d&&d<meta.d)return;
 if(meta.d!==d)resetDay(d);
 if(meta.contract&&m.contract&&meta.contract!==m.contract){stale=true;setMsg("契約不一致，暫停更新");refresh();return}
 var last=series.at(-1);if(last&&ts<last.s)return;
 // A snapshot reports cumulative extrema, not the time those extrema occurred.
 var p={s:ts,p:z,h:h,l:l,bh:z,bl:z,summary:m.src==="tpex"||m.src==="taifex_daily"};
 if(livePoints.at(-1)?.s===ts)livePoints.pop();livePoints.push(p);
 rememberName(m.n);meta.src=m.src;meta.contract=m.contract||meta.contract;meta.trade_date=m.trade_date||meta.trade_date;meta.active=m.active;meta.age=m.age;meta.priceLimits=m.price_limits||null;
 var y=parseFloat(m.y);if(Number.isFinite(y)&&y>0)meta.y=y;
 var op=priceValue(m.o);if(op!==null&&(op<l||op>h))op=null;
 rememberGap(op,m.open_source||(m.src==="mis"?"mis":null),m.y,m.src);
 stale=!!m.stale_trade;meta.quoteNote=j.note||"";showNotes();merge();refresh();
 }catch(e){if(g===generation){stale=true;setMsg("連線失敗，保留舊行情");refresh()}}}
function showNotes(){setMsg([...new Set([meta.quoteNote,meta.histNote].filter(Boolean).flatMap(x=>x.split("；")).filter(Boolean))].join("；"))}
function refresh(){if(series.length)render(series.at(-1));else renderRegime(null);renderCDP();draw();ensureCDP()}
function exactIndexSource(s){return s==="twse_index5"||s==="tpex_index5"}
function limitClass(price){
 var b=meta.priceLimits;
 if(stale||!b||!meta.d||b.date!==meta.d.replace(/-/g,"")||!Number.isFinite(price))return "";
 if(Math.abs(price-b.upper)<0.000001)return "limit-up";
 if(Math.abs(price-b.lower)<0.000001)return "limit-down";
 return "";
}
function rememberName(n){
 if(typeof n!=="string")return;
 var v=n.trim();
 if(/[A-Za-z\u3400-\u9fff]/.test(v)&&!/^\d{4,6}[A-Z]?(?:\.(?:TW|TWO))?$/i.test(v)&&!["none","null","unknown","n/a"].includes(v.toLowerCase()))meta.n=v;
}
function render(p){
 $("nm").textContent=[meta.n,meta.c,meta.contract].filter(Boolean).join(" ");
 $("px").textContent=f(p.p);
 var d=meta.y==null?NaN:p.p-meta.y,cl=d>0?"up":d<0?"dn":"";
 var lc=limitClass(p.p);
 $("px").className="px "+cl+(lc?" "+lc:"");
 $("px").title=lc?(lc==="limit-up"?"漲停":"跌停")+"（"+meta.priceLimits.source+"）":"";
 $("chg").className=cl;$("chg").textContent=isFinite(d)?(d>0?"▲":d<0?"▼":"")+f(Math.abs(d))+"（"+f(d/meta.y*100)+"%）":"";
 $("sv").textContent=f(p.S);$("wv").textContent=f(p.W);$("pw").textContent=$("cdpPw").textContent=f(p.pw,0);
 $("tm").textContent="資料來源："+(sourceNames[meta.src]||meta.src||"未知")+(meta.histSource&&meta.histSource!==meta.src?"｜走勢："+(sourceNames[meta.histSource]||meta.histSource):"");
 if(meta.d)$("dt").textContent="資料日期："+meta.d.replace(/-/g,"/")+(meta.trade_date?"｜交易日 "+meta.trade_date:"")+(stale?"｜過期／暫停更新":meta.active?"｜依來源更新":meta.src==="taifex_daily"||meta.src==="tpex"?"｜盤後摘要":meta.src==="taifex_ticks"?"｜盤後成交走勢":exactIndexSource(meta.histSource)?"｜官方盤後5秒":"");
 renderRegime(p);
}
// The selected indicator alone determines the regime label. No fallback from CDP
// to strong/weak if the previous session's data has not yet been verified.
function classifyRegime(p, mode, fixed, paused){
 if(paused)return ["b-no","行情暫停"];
 if(!p||!Number.isFinite(p.p))return ["b-no","等待資料"];
 if(mode==="cdp"){
   if(!fixed||!["AH","NH","NL","AL"].every(k=>Number.isFinite(fixed[k]))||
      !(fixed.AH>=fixed.NH&&fixed.NH>=fixed.NL&&fixed.NL>=fixed.AL))
     return ["b-no","CDP 待確認"];
   if(fixed.AH===fixed.AL)return ["b-no","CDP 區間過小"];
   // CDP levels are displayed without directional regime labels.
   return null;
 }
 if(p.h<=p.l)return ["b-no","區間過小"];
 if(p.p>p.S)return ["b-up","多方行情"];
 if(p.p<p.W)return ["b-dn","空方行情"];
 return ["b-mid","整理格局"];
}
function renderRegime(p){
 renderOpenGap();
 var fixed=indicatorMode==="cdp"?activeCDP():null;
 var result=classifyRegime(p,indicatorMode,fixed,stale);
 var badge=$("bd");
 badge.hidden=result===null;
 $("quoteBadges").hidden=badge.hidden&&$("openGap").hidden;
 if(!result){badge.className="badge";badge.textContent="";badge.title="";return}
 var [style,label]=result;
 badge.className="badge "+style;
 badge.textContent=label;
 badge.title=indicatorMode==="cdp"?"CDP 資料狀態。":"依當盤強關 0.618／弱關 0.382 區間分類。";
}
function draw(){
  var cv=$("cv"),dpr=window.devicePixelRatio||1,W=cv.clientWidth,H=cv.clientHeight;
  cv.width=W*dpr;cv.height=H*dpr;var g=cv.getContext("2d");g.scale(dpr,dpr);
  g.fillStyle="#000";g.fillRect(0,0,W,H);
  var L=8,R=chartRightMargin(),top=10,h1=Math.round(H*0.64),gap=22,y2=top+h1+gap,h2=H-y2-8,pw=W-L-R;
  function X(s){return L+Math.min(Math.max((s-T0)/(T1-T0),0),1)*pw}
  g.font="11px sans-serif";
  // 上圖座標範圍
  var lo=Infinity,hi=-Infinity;
  series.forEach(function(o){lo=Math.min(lo,o.p,o.W,o.l);hi=Math.max(hi,o.p,o.S,o.h)});
  var fixed=indicatorMode==="cdp"?activeCDP():null;
  var prior=(indicatorMode==="bull"||cdpShowPrior)?activePrior():null;
  if(fixed){lo=Math.min(lo,fixed.AL);hi=Math.max(hi,fixed.AH)}
  if(prior){lo=Math.min(lo,prior.l);hi=Math.max(hi,prior.h)}
  if(meta.y!=null&&isFinite(meta.y)){lo=Math.min(lo,meta.y);hi=Math.max(hi,meta.y)}
  if(!isFinite(lo)){g.fillStyle="#9099ad";g.fillText("等待資料…",L+10,top+20);return}
  var pad=Math.max((hi-lo)*0.06,Math.abs(hi)*0.0001,0.01);lo-=pad;hi+=pad;
  function Y(v){return top+(hi-v)/(hi-lo)*h1}
  // Keep the two-line labels inside the chart and separate even for equal prices.
  var refLabels=[];
  if(indicatorMode==="bull"||cdpShowPrior){
    if(prior)refLabels.push({name:"昨高",value:prior.h,color:"#f7a64d",dash:true});
    if(Number.isFinite(meta.y))refLabels.push({name:"昨收",value:meta.y,color:"#ffffff",dash:false});
    if(prior)refLabels.push({name:"昨低",value:prior.l,color:"#b599f5",dash:true});
    refLabels.sort((a,b)=>b.value-a.value);
    refLabels.forEach((a,i)=>{a.y=Y(a.value);a.labelY=Math.max(top+1,Math.min(top+h1-25,a.y-12));if(i)a.labelY=Math.max(a.labelY,refLabels[i-1].labelY+26)});
    for(var i=refLabels.length-1;i>=0;i--){var cap=top+h1-25-(refLabels.length-1-i)*26;refLabels[i].labelY=Math.min(refLabels[i].labelY,cap)}
  }
  // 格線
  g.strokeStyle="#5a1414";g.setLineDash([2,4]);g.lineWidth=1;
  for(var i=0;i<=8;i++){var yy=top+h1*i/8;g.beginPath();g.moveTo(L,yy);g.lineTo(L+pw,yy);g.stroke();
    g.fillStyle=i<4?"#ff4d5a":i>4?"#27c97a":"#e6e9f0";if(!refLabels.some(a=>yy+4>=a.labelY-2&&yy+4<=a.labelY+26))g.fillText(f(hi-(hi-lo)*i/8,0),L+pw+6,yy+4)}
  (code==="TXFF"?[8.75,10,11,12,13.75]:code==="WTXP&"?[15,18,21,24,27,29]:[9,10,11,12,13]).forEach(function(hh){var xx=X(hh*3600);g.beginPath();g.moveTo(xx,top);g.lineTo(xx,top+h1);g.moveTo(xx,y2);g.lineTo(xx,y2+h2);g.stroke();
    g.fillStyle="#9099ad";g.fillText(fmtT(hh*3600).slice(0,5),hh*3600===T0?xx+2:xx-12,top+h1+14)});
  g.setLineDash([]);
  g.strokeStyle="#7a1d1d";g.strokeRect(L,top,pw,h1);g.strokeRect(L,y2,pw,h2);
  // 昨收
  if(meta.y!=null&&isFinite(meta.y)){g.strokeStyle="#ffffff";g.lineWidth=1;g.beginPath();g.moveTo(L,Y(meta.y));g.lineTo(L+pw,Y(meta.y));g.stroke()}
  function line(key,color,step){
    g.strokeStyle=color;g.lineWidth=1.2;g.beginPath();
    series.forEach(function(o,i){var x=X(o.s),y=Y(o[key]);
      if(i===0)g.moveTo(x,y);else{if(step)g.lineTo(x,Y(series[i-1][key]));g.lineTo(x,y)}});
    var e=series[series.length-1];if(step&&series.length)g.lineTo(X(e.s)+1,Y(e[key]));g.stroke()}
  if(indicatorMode==="cdp"){
    if(fixed){
      [["AH","#ff5555",true],["NH","#ff2a2a",false],["NL","#1fbf4a",false],["AL","#36da77",true]].forEach(([key,color,dash])=>{
        g.strokeStyle=color;g.lineWidth=1.2;g.setLineDash(dash?[4,4]:[]);g.beginPath();g.moveTo(L,Y(fixed[key]));g.lineTo(L+pw,Y(fixed[key]));g.stroke()
      });g.setLineDash([]);
    }
  }else{
  line("S","#ff2a2a",true);line("W","#1fbf4a",true);
  if(series.length===1){var o1=series[0];g.setLineDash([]);g.lineWidth=1.0;
    g.strokeStyle="#ff2a2a";g.beginPath();g.moveTo(L,Y(o1.S));g.lineTo(L+pw,Y(o1.S));g.stroke();
    g.strokeStyle="#1fbf4a";g.beginPath();g.moveTo(L,Y(o1.W));g.lineTo(L+pw,Y(o1.W));g.stroke();g.setLineDash([])}
  }
  refLabels.filter(a=>a.dash).forEach(a=>{
    g.strokeStyle=a.color;g.lineWidth=1.2;g.setLineDash([5,4]);g.beginPath();g.moveTo(L,a.y);g.lineTo(L+pw,a.y);g.stroke();
  });g.setLineDash([]);
  g.strokeStyle="#ffffff";g.lineWidth=1.3;
  if(series.length===1){g.fillStyle="#fff";g.beginPath();g.arc(X(series[0].s),Y(series[0].p),3,0,7);g.fill()}
  else line("p","#ffffff",false);
  // True OHLC extreme location only when a minute or trade confirms it.
  var e=series[series.length-1];
  function extreme(high){
    var value=high?e.h:e.l, hit=series.find(o=>!o.summary&&Math.abs((high?o.bh:o.bl)-value)<1e-7);
    var color=high?"#ff7777":"#70e5a4", label=(high?"高 ":"低 ")+f(value), yy=Y(value);
    g.font="11px sans-serif";var tw=g.measureText(label).width+8;
    var xx=hit?X(hit.s):L+pw;var bx=Math.max(L,Math.min(xx-tw/2,L+pw-tw)),by=Math.max(top+1,Math.min(yy+(high?-17:3),top+h1-16));
    g.fillStyle="rgba(0,0,0,.6)";g.fillRect(bx,by,tw,15);g.strokeStyle=color;g.lineWidth=.7;g.strokeRect(bx,by,tw,15);
    if(hit){g.beginPath();g.moveTo(xx,yy);g.lineTo(Math.max(bx,Math.min(xx,bx+tw)),high?by+15:by);g.stroke()}
    g.fillStyle=color;g.fillText(label,bx+4,by+11);
  }
  if(series.length){extreme(true);extreme(false)}
  // Right-hand labels: prior high/close/low. Leader line if a label is displaced.
  refLabels.forEach(a=>{
    g.font="11px sans-serif";g.strokeStyle=a.color;g.lineWidth=.7;g.setLineDash([]);
    if(Math.abs(a.y-(a.labelY+12))>3){g.beginPath();g.moveTo(L+pw,a.y);g.lineTo(L+pw+4,a.labelY+12);g.stroke()}
    g.fillStyle=a.color;g.fillText(a.name,L+pw+7,a.labelY+10);g.fillText(f(a.value),L+pw+7,a.labelY+22);
  });
  g.font="11px sans-serif";
  // 下圖：力道
  var mid=y2+h2/2;
  g.strokeStyle="#7a1d1d";g.beginPath();g.moveTo(L,mid);g.lineTo(L+pw,mid);g.stroke();
  g.setLineDash([3,4]);[50,-50].forEach(function(v){var yy=mid-v/100*(h2/2);g.beginPath();g.moveTo(L,yy);g.lineTo(L+pw,yy);g.stroke();
    g.fillStyle="#9099ad";g.fillText(v,L+pw+6,yy+4)});g.setLineDash([]);
  g.fillStyle="#9099ad";g.fillText("100",L+pw+6,y2+10);g.fillText("0",L+pw+6,mid+4);g.fillText("-100",L+pw+6,y2+h2);
  var bw=Math.max(2,Math.min(8,pw/Math.max(series.length,1)*0.8));
  series.forEach(function(o){var x=X(o.s),hh=o.pw/100*(h2/2);
    g.fillStyle=o.pw>=0?"#e02020":"#1fbf4a";g.fillRect(x-bw/2,hh>=0?mid-hh:mid,bw,Math.abs(hh)||1)});
  if(cursor!==null&&series.length){
    var t=T0+Math.max(0,Math.min(1,(cursor-L)/pw))*(T1-T0),p=series.reduce((a,b)=>Math.abs(a.s-t)<=Math.abs(b.s-t)?a:b),x=X(p.s),y=Y(p.p);
    g.strokeStyle="#aaaaaa";g.lineWidth=.8;g.beginPath();g.moveTo(x,top);g.lineTo(x,y2+h2);g.moveTo(L,y);g.lineTo(L+pw,y);g.stroke();
    var vals=indicatorMode==="cdp"?[fmtT(p.s),"成交 "+f(p.p),...["AH","NH","NL","AL"].map(k=>k+" "+(fixed?f(fixed[k]):"–")),...(cdpShowPrior?["昨高 "+(prior?f(prior.h):"–"),"昨低 "+(prior?f(prior.l):"–")]:[])]:[fmtT(p.s),"成交 "+f(p.p),"強關 "+f(p.S),"弱關 "+f(p.W),"昨高 "+(prior?f(prior.h):"–"),"昨低 "+(prior?f(prior.l):"–")],bw=Math.min(pw-4,Math.max(130,...vals.map(v=>g.measureText(v).width+16))),bh=Math.max(112,vals.length*17+8);
    var bx=x<L+pw/2?x+8:x-bw-8;bx=Math.max(L+2,Math.min(bx,L+pw-bw-2));
    var by=y<top+h1/2?top+h1-bh-4:top+4;by=Math.max(top+2,Math.min(by,top+h1-bh-2));
    g.fillStyle="rgba(0,0,0,0.6)";g.fillRect(bx,by,bw,bh);g.strokeStyle="rgba(185,185,185,.65)";g.strokeRect(bx,by,bw,bh);
    vals.forEach((v,i)=>{g.fillStyle=v.startsWith("昨高")?"#f7a64d":v.startsWith("昨低")?"#b599f5":(indicatorMode==="cdp"?(i===2||i===3):i===2)?"#ff8a92":i>=2?"#8af0c0":"#ffffff";g.fillText(v,bx+7,by+15+i*17)});
  }
}
async function start(selected,selectedName){
 var g=++generation;marketRequests.forEach(c=>c.abort());marketRequests.clear();clearTimeout(timer);clearCDP();code=(selected||$("code").value.trim()||"0000").toUpperCase();T0=code==="TXFF"?31500:code==="WTXP&"?54000:32400;T1=code==="TXFF"?49500:code==="WTXP&"?104400:48600;var my=code;series=[];raw=[];historyPoints=[];livePoints=[];stale=false;cursor=null;meta={c:my};rememberName(selectedName);
 ["px","sv","wv","ov","uv","pw","cdpPw"].forEach(i=>$(i).textContent="–");$("px").className="px";$("px").title="";$("chg").textContent="";$("tm").textContent="";renderRegime(null);$("nm").textContent=[meta.n,my].filter(Boolean).join(" ")+"｜讀取中…";$("dt").textContent="資料日期：讀取中…";setMsg("");renderCDP();draw();
 var ticks=0;async function poll(){await live(my,g);if(g===generation){if(++ticks%6===0)loadHist(my,g);timer=setTimeout(poll,+$("iv").value)}}
 poll();loadHist(my,g);
}
var cv=$("cv"),touchQueryPointer=null;
function locate(e){cursor=e.clientX-cv.getBoundingClientRect().left;draw()}
function dismissCrosshair(){if(cursor!==null){cursor=null;draw()}}
// Touch taps in the plot margins or the not-yet-traded part of the time axis
// are blank taps. Give the edge of the actual series a small finger tolerance.
function touchHasChartData(e){
 if(!series.length)return false;
 var rect=cv.getBoundingClientRect(),x=e.clientX-rect.left,y=e.clientY-rect.top;
 var L=8,R=chartRightMargin(),top=10,h1=Math.round(cv.clientHeight*.64),y2=top+h1+22,pw=cv.clientWidth-L-R;
 if(pw<=0||x<L||x>L+pw||y<top||y>cv.clientHeight-8||(y>top+h1&&y<y2))return false;
 function X(s){return L+Math.min(1,Math.max(0,(s-T0)/(T1-T0)))*pw}
 return x>=X(series[0].s)-12&&x<=X(series.at(-1).s)+12;
}
cv.addEventListener("pointerdown",e=>{
 if(e.pointerType==="touch"||e.pointerType==="pen"){
   if(!touchHasChartData(e)){touchQueryPointer=null;dismissCrosshair();return}
   touchQueryPointer=e.pointerId;
 }
 locate(e);try{cv.setPointerCapture(e.pointerId)}catch(_){}
});
cv.addEventListener("pointermove",e=>{
 if(e.pointerType==="touch"||e.pointerType==="pen"){
   if(touchQueryPointer===e.pointerId)locate(e);
 }else if(e.pointerType==="mouse"||e.buttons||cv.hasPointerCapture(e.pointerId))locate(e);
});
cv.addEventListener("pointerup",e=>{if(touchQueryPointer===e.pointerId)touchQueryPointer=null});
cv.addEventListener("pointercancel",e=>{if(touchQueryPointer===e.pointerId){touchQueryPointer=null;dismissCrosshair()}});
cv.addEventListener("lostpointercapture",e=>{if(touchQueryPointer===e.pointerId)touchQueryPointer=null});
cv.addEventListener("pointerleave",e=>{if(e.pointerType==="mouse")dismissCrosshair()});
cv.addEventListener("dblclick",dismissCrosshair);
// On mobile the tap is delivered to the element outside the canvas. Capture
// at document level without cancelling the normal input/button action.
document.addEventListener("pointerdown",e=>{
 if(e.target!==cv){touchQueryPointer=null;dismissCrosshair()}
},{capture:true,passive:true});

var searchGen=0, searchTimer=null;
async function lookup(run){
 clearTimeout(searchTimer);
 var q=$("code").value.normalize("NFKC").trim(),id=++searchGen,el=$("suggest");
 if(!q){el.hidden=true;return}
 var direct=/^(?:[0-9A-Za-z]{1,10}|WTXP&)$/i.test(q);
 try{
   var r=await fetch("/search?q="+encodeURIComponent(q),{cache:"no-store"}),j=await r.json();
   if(id!==searchGen)return;
   var a=j.items||[],exact=a.find(x=>x.code.toUpperCase()===q.toUpperCase()||x.name.normalize("NFKC").toLowerCase().replace(/\s|\*/g,"").replace(/臺/g,"台")===q.toLowerCase().replace(/\s|\*/g,"").replace(/臺/g,"台"));
   if(run&&(exact||(a.length===1&&(!direct||q.length<4)))){choose(exact||a[0]);return}
   if(run&&direct&&!a.length){el.hidden=true;start(q);return}
   el.replaceChildren();el.hidden=false;
   a.forEach(x=>{var b=document.createElement("button");b.textContent=x.name+"  "+x.code;b.onclick=()=>choose(x);el.append(b)});
   if(!a.length){
     el.textContent=j.complete?"找不到符合股名":"即時股名清單尚未完整，新掛牌可能未收錄；可輸入股號";
     if(run){el.textContent+="；尚未切換，仍顯示 "+code;setMsg(el.textContent)}
   }
 }catch(e){
   if(id!==searchGen)return;
   if(run&&direct){el.hidden=true;start(q);return}
   el.textContent="股名搜尋連線失敗，可輸入股號";el.hidden=false;
   if(run)setMsg("尚未切換股票；目前仍顯示 "+code+" 行情");
 }
}
function choose(x){++searchGen;clearTimeout(searchTimer);$("suggest").hidden=true;$("code").value=x.name+" "+x.code;start(x.code,x.name)}
$("go").onclick=()=>{var q=$("code").value.trim();if(q&&!q.endsWith(" "+code))lookup(true)};
function clearSearch(){++searchGen;clearTimeout(searchTimer);$("code").value="";$("suggest").hidden=true}
$("code").addEventListener("focus",clearSearch);$("code").addEventListener("click",clearSearch);
$("code").addEventListener("input",()=>{++searchGen;clearTimeout(searchTimer);searchTimer=setTimeout(()=>lookup(false),180)});
$("code").addEventListener("keydown",function(e){if(e.key==="Enter"&&!e.isComposing){e.preventDefault();$("go").click()}if(e.key==="Escape")$("suggest").hidden=true});
$("iv").onchange=function(){ };
window.addEventListener("resize",draw);
start("0000");
</script></body></html>
"""


if __name__ == "__main__":
    host = "0.0.0.0" if ONLINE else "127.0.0.1"
    try:
        srv = ThreadingHTTPServer((host, PORT), H)
    except OSError as e:
        print("無法啟動，連接埠 %d 可能已被占用：%s" % (PORT, e))
        sys.exit(1)
    url = "http://127.0.0.1:%d" % PORT
    print("盤中多空力道監控表 V5.1.18 已啟動：%s（Ctrl+C 結束）" % (url if not ONLINE else "port %d" % PORT), flush=True)
    threading.Thread(target=names_worker, daemon=True).start()
    if not ONLINE:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n已結束")
