#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""盤中多空力道監控表（V5.1.13 開盤標籤同色細邊框）
執行：python3 twse_monitor.py   （只用標準函式庫，不需安裝套件）
瀏覽器會自動開啟 http://127.0.0.1:8765

資料來源（依序嘗試，前面失敗才用後面）
  即時報價：證交所 MIS 優先，依新鮮度選擇鉅亨、玩股網、Yahoo；逾300秒停止即時更新
  當日走勢：證交所分鐘 → 鉅亨 → 玩股網 → Yahoo；官方日行情限盤後
診斷：開啟 /diag?code=代號，可看到每個來源各自回了什麼、證交所現在是不是在冷卻
"""
import datetime, math, unicodedata, io, zipfile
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


def channels(code):
    k, c = kind(code), code.strip().lower()
    if k == "tse_index":
        return "tse_t00.tw"            # 加權指數
    if k == "otc_index":
        return "otc_o00.tw"            # 櫃買指數
    return "tse_%s.tw|otc_%s.tw" % (c, c)   # 上市、上櫃都試，查到哪個用哪個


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
        with self.lock:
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
    with q_lock:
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
    syms = ["^TWII"] if k == "tse_index" else ["^TWOII"] if k == "otc_index" else [c + ".TW", c + ".TWO"]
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
             else [("tse", c + ".tw"), ("otc", c + ".tw")])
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
            tpex_cache["rows"] = rows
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
NAME_SOURCES = [
    "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap03_R",
    "https://www.tpex.org.tw/openapi/v1/tpex_esb_latest_statistics",
    "https://openapi.twse.com.tw/v1/opendata/t187ap03_L",                    # 上市公司基本資料
    "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL",           # 上市證券日成交（含 ETF）
    "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap03_O",                 # 上櫃公司基本資料
    "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_daily_close_quotes",  # 上櫃行情（含 ETF）
]
CODE_KEYS = ("公司代號", "Code", "SecuritiesCompanyCode", "CompanyCode", "SecuritiesCode", "股票代號", "證券代號")
NAME_KEYS = ("公司簡稱", "Name", "CompanyAbbreviation", "CompanyName", "公司名稱", "SecuritiesName", "股票名稱", "證券名稱")
names = {}
full_names = {}


def load_names():
    for url in NAME_SOURCES:
        try:
            data = http_json(url, timeout=10)
        except Exception:
            continue
        if not isinstance(data, list):
            continue
        for it in data:
            if not isinstance(it, dict):
                continue
            c = next((str(it[k]).strip() for k in CODE_KEYS if it.get(k)), None)
            n = next((str(it[k]).strip() for k in NAME_KEYS if it.get(k)), None)
            if c and n and re.fullmatch(r"[0-9A-Za-z]{2,10}", c):
                names[c.upper()] = n
                full = it.get("公司名稱") or it.get("CompanyName")
                if full: full_names[c.upper()] = str(full)


def names_worker():
    while True:
        try:
            load_names()
        except Exception:
            pass
        time.sleep(6 * 3600 if names else 120)


def cname(code):
    k = kind(code)
    if k == "tse_index":
        return "加權指數"
    if k == "otc_index":
        return "櫃買指數"
    return names.get(code.strip().upper())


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
    q = unicodedata.normalize("NFKC", q).strip().casefold()
    pool = {**names.copy(), **ALIASES}
    hits = [(c,n) for c,n in pool.items() if q and (q in c.casefold() or q in n.casefold() or q in full_names.get(c, "").casefold())]
    hits.sort(key=lambda x: (q != x[0].casefold(), q != x[1].casefold(), not x[1].casefold().startswith(q), x[0]))
    return {"items": [{"code":c,"name":n} for c,n in hits[:20]], "loaded":len(names)}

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
    h=choose_history(code,candidates(code))
    if index_closed and h:
        official=official_index5(code,h["date"])
        if official:return official
    if not h:return {"error":"無可用行情（盤中最多允許5分鐘，日行情不充作即時）"}
    h=repair_index_opening(code,h)
    h=dict(h);h["cname"]=h.get("cname") or cname(code)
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
        if active and (day!=active[0] or age>MAX_AGE or q.get("src") in ("tpex","taifex_daily","taifex_ticks")):return None
        return {**q,"s":sec,"age":age,"active":bool(active),"d":day.replace("-","")}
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

def official_price_limits(code,date):
    if code in FUTURES or kind(code)!="stock" or not date:return None
    key=(code.upper(),date)
    with limit_lock:
        if key in limit_cache:return limit_cache[key]
        hit=limit_report_cache.get(date)
        if not hit or now()-hit[0]>(21600 if hit[1] is not None else 180):
            try:
                url="https://www.twse.com.tw/rwd/zh/variation/TWT84U?"+urlencode({"date":date,"response":"json","selectType":"ALLBUT0999"})
                rows=parse_twse_limits(http_json(url,timeout=5),date)
            except Exception:rows=None
            limit_report_cache[date]=(now(),rows)
            while len(limit_report_cache)>4:limit_report_cache.pop(next(iter(limit_report_cache)))
        else:rows=hit[1]
        return rows.get(code.upper()) if rows else None

def decorate_price_limits(code,q):
    # Official MIS quote has priority; cached bounds must belong to this quote date.
    if not q:return q
    bounds=official_price_limits(code,q.get("d"))
    return {**q,"price_limits":bounds}


def get_quote(code):
    active=active_slot(code); q=None; reasons=[]
    try:q=check_quote(code,mis_quote(code))
    except Exception as e:reasons.append("證交所："+short(e))
    if q and active and q["age"]<=30:
        result=accept_quote(code,q)
        if result:return decorate_price_limits(code,result),""
    h=history(code)
    q2=check_quote(code,quote_from_history(code,h)) if h.get("bars") else None
    if q and (not q2 or q["age"]<=q2["age"]+5): options=[q,q2]
    else:options=[q2,q]
    for p in options:
        if p:
            result=accept_quote(code,p)
            if result:
                note=p.get("note") or ""
                if active and p["src"]!="mis":note+="；分鐘行情，非逐筆即時"
                if active:note+="；資料時間距今約 %d 秒（不等於傳輸延遲）"%p["age"]
                return decorate_price_limits(code,result),note.strip("；")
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
    return {"version":"5.1.13","code":code,"quote":q,"note":n,"history":_brief(h),
      "providers":{k[1]:v for k,v in provider_status.copy().items() if k[0]==code},
      "MIS":{"cooling":mis.cooling(),"last_error":mis.last_err},"max_age":MAX_AGE}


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

    def _send(self, body, ctype):
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, indent=None):
        self._send(json.dumps(obj, ensure_ascii=False, indent=indent).encode("utf-8"), "application/json; charset=utf-8")

    def do_GET(self):
        u = urlparse(self.path)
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
                    self._json({"error": note} if q is None else
                               {"msgArray": [q], "note": note, "src": q.get("src", "mis")})
                elif u.path == "/hist":
                    self._json(with_opening(code,future_history(code) if code in FUTURES else history(code)))
                else:
                    self._json(diag_v51(code), indent=1)
            except Exception as e:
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
.metadata{gap:4px 14px;margin:4px 0}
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
<div class="modebar"><div class="modepill" role="group" aria-label="指標切換"><button type="button" id="modeBull" aria-pressed="true">強弱關價</button><button type="button" id="modeCDP" aria-pressed="false">CDP</button></div></div>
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
<div class="metadata">
 <div class="dtl" id="dt">資料日期：讀取中…</div>
 <span class="kv" id="tm"></span>
</div>
<div id="cdpBasis" hidden></div>
<div class="msg" id="msg" style="color:#ffb454"></div>
<canvas id="cv"></canvas>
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
function chartRightMargin(){return indicatorMode==="cdp"?64:82}
function renderCDP(){
 var enabled=indicatorMode==="cdp",v=activeCDP(),prior=activePrior();
 $("modeBull").setAttribute("aria-pressed",String(!enabled));$("modeCDP").setAttribute("aria-pressed",String(enabled));
 $("bullValues").hidden=enabled;$("cdpPower").hidden=!enabled;
 $("cdpValues").hidden=!enabled;$("cdpBasis").hidden=false;
 ["AH","NH","NL","AL"].forEach(k=>$("cdp"+k).textContent=v?f(v[k]):"–");
 $("ov").textContent=prior?f(prior.h):"–";$("uv").textContent=prior?f(prior.l):"–";
 $("cdpBasis").textContent=v?"CDP基準："+v.basis_date.replace(/-/g,"/")+(v.basis_trade_date&&v.basis_trade_date!==v.basis_date?"（交易日 "+v.basis_trade_date+"）":"")+"｜"+v.source:cdpPending?"CDP 前盤資料讀取中…":cdpError?"CDP 暫無資料："+cdpError:"等待前一交易日資料";
 if(!enabled)$("cdpBasis").textContent=prior?"昨高／昨低基準："+prior.basis_date.replace(/-/g,"/")+(prior.basis_trade_date&&prior.basis_trade_date!==prior.basis_date?"（交易日 "+prior.basis_trade_date+"）":"")+"｜"+prior.source:cdpPending?"前盤高低價讀取中…":v?"前一交易日未確認，暫不顯示昨高／昨低":cdpError?"昨高／昨低暫無資料："+cdpError:"等待前一交易日資料";
 $("legend").textContent=enabled?"CDP：前一交易日高低收固定計算；AH／AL 虛線，NH／NL 實線。期貨採同契約同盤別前一交易日。白線為成交走勢及昨收（如可取得）；AH／AL 為參考線，不預測漲跌。力道仍為當盤區間位置法 −100～100。":bullLegend;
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
async function request(path,my){var r=await fetch(path+"?code="+encodeURIComponent(my),{cache:"no-store"});return r.json()}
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
 var h=await request("/hist",my);if(g!==generation||h.error||!h.bars.length)return;
 if(meta.d&&h.date<meta.d)return;
 if(meta.d!==h.date)resetDay(h.date);
 if(meta.contract&&h.contract&&meta.contract!==h.contract)return;
 // Keep the newest quote, never allow older history to overwrite.
 var exactSources=["taifex_ticks","twse_index5","tpex_index5"];
 if(exactSources.includes(h.source)&&meta.histSource!==h.source){
    historyPoints=[];livePoints=[];meta.quoteNote="";meta.src=h.source;
  }
  if(exactSources.includes(meta.histSource)&&h.source!==meta.histSource)return;
  if(h.source==="taifex_daily"&&historyPoints.length>1){historyPoints=[];livePoints=[];}
 var lastHistory=historyPoints.at(-1);
 if(lastHistory&&h.bars.at(-1).s<lastHistory.s)return;
 meta.histSource=h.source;meta.histNote=h.note||"";
 historyPoints=h.bars.map(b=>({s:b.s,p:b.c,h:b.h,l:b.l,bh:b.h,bl:b.l,summary:h.source==="taifex_daily"||h.source==="tpex"}));
 if(!livePoints.length||h.bars.at(-1).s>livePoints.at(-1).s){meta.src=h.source;meta.n=h.cname||h.name;meta.contract=h.contract||meta.contract;meta.trade_date=h.trade_date||meta.trade_date;if(h.prev!=null)meta.y=h.prev;stale=false;setMsg(h.note||"")}else if(h.contract){meta.contract=h.contract;meta.trade_date=h.trade_date||meta.trade_date}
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
 meta.n=m.n||meta.n;meta.src=m.src;meta.contract=m.contract||meta.contract;meta.trade_date=m.trade_date||meta.trade_date;meta.active=m.active;meta.age=m.age;meta.priceLimits=m.price_limits||null;
 var y=parseFloat(m.y);if(Number.isFinite(y)&&y>0)meta.y=y;
 var op=priceValue(m.o);if(op!==null&&(op<l||op>h))op=null;
 rememberGap(op,m.open_source||(m.src==="mis"?"mis":null),m.y,m.src);
 stale=false;meta.quoteNote=j.note||"";showNotes();merge();refresh();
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
function render(p){
 $("nm").textContent=(meta.n||"")+(meta.c?" "+meta.c:"")+(meta.contract?" "+meta.contract:"");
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
  var prior=indicatorMode==="bull"?activePrior():null;
  if(fixed){lo=Math.min(lo,fixed.AL);hi=Math.max(hi,fixed.AH)}
  if(prior){lo=Math.min(lo,prior.l);hi=Math.max(hi,prior.h)}
  if(meta.y!=null&&isFinite(meta.y)){lo=Math.min(lo,meta.y);hi=Math.max(hi,meta.y)}
  if(!isFinite(lo)){g.fillStyle="#9099ad";g.fillText("等待資料…",L+10,top+20);return}
  var pad=Math.max((hi-lo)*0.06,Math.abs(hi)*0.0001,0.01);lo-=pad;hi+=pad;
  function Y(v){return top+(hi-v)/(hi-lo)*h1}
  // Keep the two-line labels inside the chart and separate even for equal prices.
  var refLabels=[];
  if(indicatorMode==="bull"){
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
  refLabels.filter(a=>a.dash).forEach(a=>{
    g.strokeStyle=a.color;g.lineWidth=1.2;g.setLineDash([5,4]);g.beginPath();g.moveTo(L,a.y);g.lineTo(L+pw,a.y);g.stroke();
  });g.setLineDash([]);
  if(series.length===1){var o1=series[0];g.setLineDash([]);g.lineWidth=1.0;
    g.strokeStyle="#ff2a2a";g.beginPath();g.moveTo(L,Y(o1.S));g.lineTo(L+pw,Y(o1.S));g.stroke();
    g.strokeStyle="#1fbf4a";g.beginPath();g.moveTo(L,Y(o1.W));g.lineTo(L+pw,Y(o1.W));g.stroke();g.setLineDash([])}
  }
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
    var vals=indicatorMode==="cdp"?[fmtT(p.s),"成交 "+f(p.p),...["AH","NH","NL","AL"].map(k=>k+" "+(fixed?f(fixed[k]):"–"))]:[fmtT(p.s),"成交 "+f(p.p),"強關 "+f(p.S),"弱關 "+f(p.W),"昨高 "+(prior?f(prior.h):"–"),"昨低 "+(prior?f(prior.l):"–")],bw=Math.min(pw-4,Math.max(130,...vals.map(v=>g.measureText(v).width+16))),bh=112;
    var bx=x<L+pw/2?x+8:x-bw-8;bx=Math.max(L+2,Math.min(bx,L+pw-bw-2));
    var by=y<top+h1/2?top+h1-bh-4:top+4;by=Math.max(top+2,Math.min(by,top+h1-bh-2));
    g.fillStyle="rgba(0,0,0,0.6)";g.fillRect(bx,by,bw,bh);g.strokeStyle="rgba(185,185,185,.65)";g.strokeRect(bx,by,bw,bh);
    vals.forEach((v,i)=>{g.fillStyle=indicatorMode==="bull"&&i===4?"#f7a64d":indicatorMode==="bull"&&i===5?"#b599f5":(indicatorMode==="cdp"?(i===2||i===3):i===2)?"#ff8a92":i>=2?"#8af0c0":"#ffffff";g.fillText(v,bx+7,by+15+i*17)});
  }
}
async function start(selected){
 var g=++generation;clearTimeout(timer);clearCDP();code=(selected||$("code").value.trim()||"0000").toUpperCase();T0=code==="TXFF"?31500:code==="WTXP&"?54000:32400;T1=code==="TXFF"?49500:code==="WTXP&"?104400:48600;var my=code;series=[];raw=[];historyPoints=[];livePoints=[];stale=false;cursor=null;meta={c:my};
 ["px","sv","wv","ov","uv","pw","cdpPw"].forEach(i=>$(i).textContent="–");$("px").className="px";$("px").title="";$("chg").textContent="";$("tm").textContent="";renderRegime(null);$("nm").textContent="讀取中…";$("dt").textContent="資料日期：讀取中…";setMsg("");renderCDP();draw();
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
async function lookup(run){var q=$("code").value.trim(), id=++searchGen; if(!q){$("suggest").hidden=true;return}try{var r=await fetch("/search?q="+encodeURIComponent(q));var j=await r.json();if(id!==searchGen)return;var a=j.items, exact=a.find(x=>x.code.toUpperCase()===q.toUpperCase()||x.name===q);if(run&&(exact||a.length===1)){choose(exact||a[0]);return}if(run&&/^[0-9A-Za-z]{1,10}$/.test(q)&&!a.length){start(q);return}var el=$("suggest");el.replaceChildren();el.hidden=false;a.forEach(x=>{var b=document.createElement("button");b.textContent=x.name+"  "+x.code;b.onclick=()=>choose(x);el.append(b)});if(!a.length)el.textContent=j.loaded?"找不到符合股名":"股名清單載入中，可先輸入股號";}catch(e){if(run)setMsg("搜尋連線失敗")}}
function choose(x){++searchGen;clearTimeout(searchTimer);$("suggest").hidden=true;$("code").value=x.name+" "+x.code;start(x.code)}
$("go").onclick=()=>{if($("code").value.trim()&&!$("code").value.endsWith(" "+code))lookup(true)};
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
    print("盤中多空力道監控表已啟動：%s（Ctrl+C 結束）" % (url if not ONLINE else "port %d" % PORT))
    threading.Thread(target=names_worker, daemon=True).start()
    if not ONLINE:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n已結束")
