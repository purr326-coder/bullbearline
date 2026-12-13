#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""盤中多空力道監控表（即時版）
執行：python3 twse_monitor.py   （只用標準函式庫，不需安裝套件）
瀏覽器會自動開啟 http://127.0.0.1:8765
"""
import json, os, re, sys, time, threading, webbrowser, urllib.request, http.cookiejar
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote

# 雲端主機（如 Render）會用環境變數 PORT 指定連接埠；本機執行則用 8765
ONLINE = bool(os.environ.get("PORT"))
PORT = int(os.environ.get("PORT", "8765"))
BASE = "https://mis.twse.com.tw/stock/"
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36"

cj = http.cookiejar.CookieJar()
opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(cj))
opener.addheaders = [("User-Agent", UA), ("Referer", BASE + "index.jsp"),
                     ("Accept", "application/json, text/javascript, */*; q=0.01"),
                     ("Accept-Language", "zh-TW,zh;q=0.9"), ("X-Requested-With", "XMLHttpRequest")]
lock = threading.Lock()
last_init = 0.0


def init_session():
    global last_init
    opener.open(BASE + "index.jsp", timeout=10).read()
    last_init = time.time()


def channels(code):
    c = code.strip().lower()
    if c in ("", "0000", "t00", "taiex"):
        return "tse_t00.tw"            # 加權指數
    if c in ("otc", "o00", "0001"):
        return "otc_o00.tw"            # 櫃買指數
    return "tse_%s.tw|otc_%s.tw" % (c, c)  # 上市、上櫃都試，查到哪個用哪個


def fetch(code):
    global last_init
    errs = []
    for base in (BASE, BASE.replace("https://", "http://")):
        try:
            with lock:
                if time.time() - last_init > 600:
                    try:
                        opener.open(base + "index.jsp", timeout=10).read()
                    except Exception:
                        pass  # 取得 session 失敗不致命，直接試 API
                    last_init = time.time()
            url = (base + "api/getStockInfo.jsp?ex_ch=" + quote(channels(code), safe="|_.")
                   + "&json=1&delay=0&_=" + str(int(time.time() * 1000)))
            return opener.open(url, timeout=10).read()
        except Exception as e:
            last_init = 0.0
            errs.append("%sapi/getStockInfo.jsp → %s" % (base.split("//")[0] + "//", e))
    raise RuntimeError(" ／ ".join(errs))


YH = "https://query1.finance.yahoo.com/v8/finance/chart/"


def yahoo_symbols(code):
    c = code.strip().upper()
    if c in ("", "0000", "T00", "TAIEX"):
        return ["^TWII"]
    if c in ("OTC", "O00", "0001"):
        return ["^TWOII"]
    return [c + ".TW", c + ".TWO"]


def history(code):
    """取得最近一個交易日的 1 分鐘 K 棒（含收盤後、假日），回傳 {date, prev, bars}"""
    last_err = None
    for sym in yahoo_symbols(code):
        try:
            req = urllib.request.Request(
                YH + quote(sym) + "?interval=1m&range=1d&includePrePost=false",
                headers={"User-Agent": UA})
            d = json.loads(urllib.request.urlopen(req, timeout=15).read().decode("utf-8"))
            res = (d.get("chart") or {}).get("result")
            if not res:
                continue
            r = res[0]
            ts = r.get("timestamp") or []
            q = r["indicators"]["quote"][0]
            off = r["meta"].get("gmtoffset", 28800)
            rows = []
            for i, t in enumerate(ts):
                h, l, c = q["high"][i], q["low"][i], q["close"][i]
                if h is None or l is None or c is None:
                    continue
                lt = t + off
                rows.append((time.strftime("%Y-%m-%d", time.gmtime(lt)), lt % 86400, h, l, c))
            if not rows:
                continue
            day = rows[-1][0]
            bars = [{"s": x[1], "h": x[2], "l": x[3], "c": x[4]} for x in rows if x[0] == day]
            meta = r["meta"]
            return {"symbol": sym, "name": meta.get("shortName") or sym, "cname": cname(code), "date": day,
                    "prev": meta.get("chartPreviousClose") or meta.get("previousClose"), "bars": bars}
        except Exception as e:
            last_err = e
    try:
        r = mis_chart(code)
        if r:
            return r
    except Exception as e:
        last_err = "%s；證交所分鐘資料也失敗：%s" % (last_err, e)
    return {"error": "查無當日歷史走勢（%s）" % (last_err or code)}


def mis_json(rel):
    """用證交所即時看盤網站的 session 取得 JSON（rel 例如 api/xxx.jsp?a=b）"""
    global last_init
    errs = []
    for base in (BASE, BASE.replace("https://", "http://")):
        try:
            with lock:
                if time.time() - last_init > 600:
                    try:
                        opener.open(base + "index.jsp", timeout=10).read()
                    except Exception:
                        pass
                    last_init = time.time()
            url = base + rel + ("&" if "?" in rel else "?") + "_=" + str(int(time.time() * 1000))
            return json.loads(opener.open(url, timeout=10).read().decode("utf-8"))
        except Exception as e:
            last_init = 0.0
            errs.append(str(e))
    raise RuntimeError(" ／ ".join(errs))


def mis_chart(code):
    """證交所即時看盤的當日分鐘收盤價（櫃買指數等 Yahoo 沒有的資料靠它）"""
    c = code.strip().lower()
    if c in ("", "0000", "t00", "taiex"):
        pairs = [("tse", "t00.tw")]
    elif c in ("otc", "o00", "0001"):
        pairs = [("otc", "o00.tw")]
    else:
        pairs = [("tse", c + ".tw"), ("otc", c + ".tw")]
    last = None
    for ex, ch in pairs:
        try:
            d = mis_json("api/getChartOhlcStatis.jsp?ex=%s&ch=%s&fqy=1" % (ex, ch))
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
            bars.append({"s": sec, "h": px, "l": px, "c": px})
        if not bars:
            continue
        m = re.search(r"(\d{4})(\d{2})(\d{2})", str((d.get("staticObj") or {}).get("key", "")))
        day = "%s-%s-%s" % m.groups() if m else time.strftime("%Y-%m-%d")
        return {"symbol": ex + "_" + ch, "name": c.upper(), "cname": cname(code), "date": day,
                "prev": None, "bars": bars, "source": "twse"}
    if last:
        raise last
    return None


# ---- 中文股名：取自證交所／櫃買中心的公開資料（與即時報價無關，即時報價失敗時仍可用）----
NAME_SOURCES = [
    "https://openapi.twse.com.tw/v1/opendata/t187ap03_L",                 # 上市公司基本資料（公司簡稱）
    "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL",        # 上市證券日成交（含 ETF）
    "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap03_O",              # 上櫃公司基本資料
    "https://www.tpex.org.tw/openapi/v1/tpex_mainboard_daily_close_quotes",  # 上櫃行情（含 ETF）
]
CODE_KEYS = ("公司代號", "Code", "SecuritiesCompanyCode", "CompanyCode")
NAME_KEYS = ("公司簡稱", "Name", "CompanyAbbreviation", "CompanyName", "公司名稱")
names = {}
names_at = 0.0
names_lock = threading.Lock()


def load_names():
    global names_at
    with names_lock:
        age = time.time() - names_at
        if names and age < 43200:
            return
        if not names and age < 600:
            return
        names_at = time.time()
        for url in NAME_SOURCES:
            try:
                req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
                data = json.loads(urllib.request.urlopen(req, timeout=8).read().decode("utf-8-sig"))
            except Exception:
                continue
            if not isinstance(data, list):
                continue
            for it in data:
                if not isinstance(it, dict):
                    continue
                c = next((str(it[k]).strip() for k in CODE_KEYS if it.get(k)), None)
                n = next((str(it[k]).strip() for k in NAME_KEYS if it.get(k)), None)
                if c and n and c not in names:
                    names[c.upper()] = n


def cname(code):
    c = code.strip().upper()
    if c in ("", "0000", "T00", "TAIEX"):
        return "加權指數"
    if c in ("OTC", "O00", "0001"):
        return "櫃買指數"
    load_names()
    return names.get(c)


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

    def do_GET(self):
        u = urlparse(self.path)
        if u.path == "/api":
            code = parse_qs(u.query).get("code", ["0000"])[0]
            try:
                body = fetch(code)
            except Exception as e:
                body = json.dumps({"error": "%s" % e}, ensure_ascii=False).encode("utf-8")
            self._send(body, "application/json; charset=utf-8")
        elif u.path == "/hist":
            code = parse_qs(u.query).get("code", ["0000"])[0]
            body = json.dumps(history(code), ensure_ascii=False).encode("utf-8")
            self._send(body, "application/json; charset=utf-8")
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
input{width:120px}
button{background:#2f5fd0;border-color:#2f5fd0;cursor:pointer}
.info{display:flex;gap:18px;flex-wrap:wrap;align-items:baseline;margin:8px 0}
.name{font-size:20px;font-weight:700}
.px{font-size:26px;font-weight:700}
.badge{padding:4px 12px;border-radius:999px;font-weight:700}
.up{color:#ff4d5a}.dn{color:#27c97a}.mid{color:#e6c453}
.b-up{background:#3a1d22;color:#ff6b76}.b-dn{background:#173326;color:#43d08a}.b-mid{background:#3a3318;color:#e6c453}.b-no{background:#1b2029;color:#9099ad}
.kv{font-size:14px;color:#9099ad}.kv b{font-size:17px}
canvas{width:100%;height:560px;display:block;background:#000;border:1px solid #6b1a1a;border-radius:6px}
.dtl{font-size:15px;font-weight:700;color:#8fb4ff;margin:4px 0}
.msg{font-size:13px;color:#9099ad;margin-top:8px}
@media(max-width:600px){canvas{height:460px}}
</style></head><body><div class="wrap">
<div class="bar">
 <label>代號 <input id="code" value="0000" placeholder="0000 或 2330"></label>
 <label>更新 <select id="iv"><option value="3000">3 秒</option><option value="5000" selected>5 秒</option></select></label>
 <button id="go">查詢</button>
 <span class="kv">0000＝加權指數；OTC＝櫃買指數；或輸入任一上市櫃股票代號</span>
</div>
<div class="info">
 <span class="name" id="nm">–</span><span class="px" id="px">–</span><span id="chg"></span>
 <span class="badge b-no" id="bd">等待資料</span>
 <span class="kv">強關 <b class="up" id="sv">–</b></span>
 <span class="kv">弱關 <b class="dn" id="wv">–</b></span>
 <span class="kv">力道 <b id="pw">–</b></span>
 <span class="kv" id="tm"></span>
</div>
<div class="dtl" id="dt">資料日期：讀取中…</div>
<div class="msg" id="msg" style="color:#ffb454"></div>
<canvas id="cv"></canvas>
<div class="msg">紅線＝強關價（低點＋區間×0.618），綠線＝弱關價（低點＋區間×0.382），白色橫線＝昨收。下方柱狀圖為「位置法」估算力道（−100～100，依目前價在當日高低區間的位置換算），並非原作者的力道算法。當日走勢（含收盤後或假日時的最近一個交易日）由 1 分鐘 K 棒逐根回算強弱關；盤中則再疊加證交所即時報價。歷史走勢資料來源為 Yahoo 奇摩股市的 1 分鐘資料；Yahoo 沒有的（如櫃買指數）改用證交所即時看盤的分鐘收盤價，高低點以每分鐘收盤價與當日開盤價推算，和真正的盤中極值可能略有出入。本工具僅供參考，不是投資建議。</div>
</div>
<script>
var $=function(i){return document.getElementById(i)};
var code="0000",timer=null,series=[],meta={},histNote="",raw=[],T0=9*3600,T1=13.5*3600;
function f(n,d){return isFinite(n)?n.toLocaleString("en-US",{minimumFractionDigits:d==null?2:d,maximumFractionDigits:d==null?2:d}):"–"}
function secs(t){var p=(t||"").split(":");return p.length<3?null:(+p[0])*3600+(+p[1])*60+(+p[2])}
function setMsg(s){$("msg").textContent=s||""}
function p2(n){return(n<10?"0":"")+n}
function fmtT(s){s=Math.floor(s);return p2(Math.floor(s/3600))+":"+p2(Math.floor(s%3600/60))+":"+p2(s%60)}
function todayStr(){var d=new Date();return d.getFullYear()+"-"+p2(d.getMonth()+1)+"-"+p2(d.getDate())}
function inSession(){var d=new Date(),w=d.getDay(),s=d.getHours()*3600+d.getMinutes()*60;return w>0&&w<6&&s>=8*3600+55*60&&s<=13*3600+35*60}
function mkPt(s,p,hi,lo){var S=lo+(hi-lo)*0.618,W=lo+(hi-lo)*0.382;return{s:s,p:p,S:S,W:W,pw:hi>lo?((p-lo)/(hi-lo))*200-100:0,h:hi,l:lo}}
function rebuild(){
  var bars=raw.slice();
  if(meta.o!=null&&bars.length&&bars[0].s>T0)bars.unshift({s:T0,h:meta.o,l:meta.o,c:meta.o});
  var hi=-Infinity,lo=Infinity;
  series=bars.map(function(b){hi=Math.max(hi,b.h);lo=Math.min(lo,b.l);return mkPt(b.s,b.c,hi,lo)});
}
async function loadHist(my){
  try{
    var r=await fetch("/hist?code="+encodeURIComponent(my));var h=await r.json();
    if(my!==code)return "";
    if(h.error){histNote=h.error+"；目前只有即時報價這一個點，走勢需在盤中持續開著頁面才會累積";setMsg(histNote);return h.error}
    histNote="";
    var hi=-Infinity,lo=Infinity;
    raw=h.bars;meta.src=h.source||"yahoo";meta.o=null;meta.seeded=false;rebuild();
    meta.d=h.date;meta.y=h.prev;if(h.cname)meta.n=h.cname;else if(!meta.n)meta.n=h.name;
  }catch(e){setMsg("歷史資料載入失敗："+e);return String(e)}
  return "";
}
async function fail(my,err){
  var note="證交所即時報價暫時連不上（"+err+"）";
  if(inSession()){var e2=await loadHist(my);if(my!==code)return;note+=e2?"；歷史資料也失敗："+e2:"；已改用 Yahoo 1 分鐘資料更新走勢"}
  else note+="；目前顯示最近交易日的歷史走勢";
  setMsg(note);
}
async function live(my){
  try{
    var r=await fetch("/api?code="+encodeURIComponent(my));var j=await r.json();
    if(my!==code)return;
    if(j.error){await fail(my,j.error);return}
    var m=j.msgArray&&j.msgArray[0];
    if(!m){setMsg("證交所即時資料查無代號："+my);return}
    if(m.n)meta.n=m.n;
    var d=m.d&&m.d.length===8?m.d.slice(0,4)+"-"+m.d.slice(4,6)+"-"+m.d.slice(6,8):null;
    var z=parseFloat(m.z),y=parseFloat(m.y),h=parseFloat(m.h),l=parseFloat(m.l),ts=secs(m.t);
    if(!meta.d&&d)meta.d=d;
    if(!isNaN(y)&&meta.y==null)meta.y=y;
    var o=parseFloat(m.o);
    if(!meta.seeded&&raw.length&&!isNaN(o)){meta.seeded=true;meta.o=o;rebuild()}
    if(isNaN(z)||isNaN(h)||isNaN(l)||ts==null){if(!series.length)setMsg("尚無成交資料（可能未開盤）");return}
    if(d&&meta.d&&d!==meta.d)return;
    var last=series[series.length-1],pt=mkPt(ts,z,h,l);
    if(!last||ts>last.s)series.push(pt);else if(ts===last.s)series[series.length-1]=pt;
    setMsg(histNote);
  }catch(e){setMsg("無法連線本機程式："+e)}
}
function refresh(){
  if(series.length){var e=series[series.length-1];meta.t=fmtT(e.s);render(e)}
  draw();
}
async function tick(my,force){
  if(!force&&!inSession())return;
  await live(my);if(my!==code)return;refresh();
}
function render(p){
  $("nm").textContent=(meta.n||"")+(meta.c?" "+meta.c:"");
  $("px").textContent=f(p.p);
  var d=p.p-meta.y,cl=d>0?"up":d<0?"dn":"";
  $("px").className="px "+cl;
  $("chg").className=cl;$("chg").textContent=isFinite(d)?(d>0?"▲":d<0?"▼":"")+f(Math.abs(d))+"（"+f(d/meta.y*100)+"%）":"";
  $("sv").textContent=f(p.S);$("wv").textContent=f(p.W);
  $("pw").textContent=f(p.pw,0);$("tm").textContent="最後時間 "+(meta.t||"");
  if(meta.d){
    var wk="日一二三四五六"[new Date(meta.d+"T00:00:00").getDay()];
    var tag=meta.d===todayStr()?(inSession()?"盤中即時更新":"今日已收盤"):"非今日資料（最近一個交易日）";
    $("dt").textContent="資料日期："+meta.d.replace(/-/g,"/")+"（週"+wk+"）｜"+tag+(meta.src==="twse"?"｜走勢來源：證交所分鐘收盤價":"");
  }
  var b=$("bd");
  if(p.h<=p.l){b.className="badge b-no";b.textContent="區間過小"}
  else if(p.p>p.S){b.className="badge b-up";b.textContent="多方行情"}
  else if(p.p<p.W){b.className="badge b-dn";b.textContent="空方行情"}
  else{b.className="badge b-mid";b.textContent="整理格局"}
}
function draw(){
  var cv=$("cv"),dpr=window.devicePixelRatio||1,W=cv.clientWidth,H=cv.clientHeight;
  cv.width=W*dpr;cv.height=H*dpr;var g=cv.getContext("2d");g.scale(dpr,dpr);
  g.fillStyle="#000";g.fillRect(0,0,W,H);
  var L=8,R=64,top=10,h1=Math.round(H*0.64),gap=22,y2=top+h1+gap,h2=H-y2-8,pw=W-L-R;
  function X(s){return L+Math.min(Math.max((s-T0)/(T1-T0),0),1)*pw}
  g.font="11px sans-serif";
  // 上圖座標範圍
  var lo=Infinity,hi=-Infinity;
  series.forEach(function(o){lo=Math.min(lo,o.p,o.W,o.l);hi=Math.max(hi,o.p,o.S,o.h)});
  if(isFinite(meta.y)){lo=Math.min(lo,meta.y);hi=Math.max(hi,meta.y)}
  if(!isFinite(lo)||hi<=lo){g.fillStyle="#9099ad";g.fillText("等待資料…",L+10,top+20);return}
  var pad=(hi-lo)*0.06;lo-=pad;hi+=pad;
  function Y(v){return top+(hi-v)/(hi-lo)*h1}
  // 格線
  g.strokeStyle="#5a1414";g.setLineDash([2,4]);g.lineWidth=1;
  for(var i=0;i<=8;i++){var yy=top+h1*i/8;g.beginPath();g.moveTo(L,yy);g.lineTo(L+pw,yy);g.stroke();
    g.fillStyle=i<4?"#ff4d5a":i>4?"#27c97a":"#e6e9f0";g.fillText(f(hi-(hi-lo)*i/8,0),L+pw+6,yy+4)}
  [9,10,11,12,13].forEach(function(hh){var xx=X(hh*3600);g.beginPath();g.moveTo(xx,top);g.lineTo(xx,top+h1);g.moveTo(xx,y2);g.lineTo(xx,y2+h2);g.stroke();
    g.fillStyle="#9099ad";g.fillText(hh+":00",hh===9?xx+2:xx-12,top+h1+14)});
  g.setLineDash([]);
  g.strokeStyle="#7a1d1d";g.strokeRect(L,top,pw,h1);g.strokeRect(L,y2,pw,h2);
  // 昨收
  if(isFinite(meta.y)){g.strokeStyle="#ffffff";g.lineWidth=1;g.beginPath();g.moveTo(L,Y(meta.y));g.lineTo(L+pw,Y(meta.y));g.stroke()}
  function line(key,color,step){
    g.strokeStyle=color;g.lineWidth=2.5;g.beginPath();
    series.forEach(function(o,i){var x=X(o.s),y=Y(o[key]);
      if(i===0)g.moveTo(x,y);else{if(step)g.lineTo(x,Y(series[i-1][key]));g.lineTo(x,y)}});
    var e=series[series.length-1];if(step&&series.length)g.lineTo(X(e.s)+1,Y(e[key]));g.stroke()}
  line("S","#ff2a2a",true);line("W","#1fbf4a",true);
  if(series.length===1){var o1=series[0];g.setLineDash([6,4]);g.lineWidth=1.5;
    g.strokeStyle="#ff2a2a";g.beginPath();g.moveTo(L,Y(o1.S));g.lineTo(L+pw,Y(o1.S));g.stroke();
    g.strokeStyle="#1fbf4a";g.beginPath();g.moveTo(L,Y(o1.W));g.lineTo(L+pw,Y(o1.W));g.stroke();g.setLineDash([])}
  g.strokeStyle="#ffffff";g.lineWidth=1.3;
  if(series.length===1){g.fillStyle="#fff";g.beginPath();g.arc(X(series[0].s),Y(series[0].p),3,0,7);g.fill()}
  else line("p","#ffffff",false);
  // 高低點標示
  var e=series[series.length-1];
  g.font="bold 12px sans-serif";g.fillStyle="#ff8a92";g.fillText("高 "+f(e.h),Math.max(L,X(e.s)-70),Y(e.h)-6);
  g.fillStyle="#8af0c0";g.fillText("低 "+f(e.l),Math.max(L,X(e.s)-70),Y(e.l)+16);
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
}
async function start(){
  code=($("code").value.trim()||"0000");series=[];raw=[];histNote="";meta={c:code.toUpperCase()};var uc=code.toUpperCase();if(uc==="0000")meta.n="加權指數";else if(uc==="OTC")meta.n="櫃買指數";
  var my=code;clearInterval(timer);
  $("nm").textContent="讀取中…";$("dt").textContent="資料日期：讀取中…";setMsg("");draw();
  await loadHist(my);if(my!==code)return;
  await tick(my,true);if(my!==code)return;
  if(!series.length&&!$("msg").textContent)setMsg("沒有可顯示的資料");
  timer=setInterval(function(){tick(my,false)},parseInt($("iv").value,10));
}
$("go").onclick=start;
$("code").addEventListener("keydown",function(e){if(e.key==="Enter")start()});
$("iv").onchange=start;
window.addEventListener("resize",draw);
start();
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
    threading.Thread(target=load_names, daemon=True).start()
    if not ONLINE:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n已結束")
