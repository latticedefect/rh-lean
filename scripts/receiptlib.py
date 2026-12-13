#!/usr/bin/env python3
"""scripts/receiptlib.py — what the receipt pages of dag/viewer/ share (orbitsview.py, stepview.py).

Reading: a receipt's row of compute/INDEX.md (date, question, recorded verdict), and its RESULTS.md cut into its `##`
sections, rendered as written (paragraphs, lists, tables, code spans, bold; nothing reworded). Page: the family's style
sheet, the header with the links to the other pages, and two small SVG chart functions (points and lines on two axes; bars).
No library: HTML, CSS and JS inline. Standard library only."""
import html, json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

# the pages of dag/viewer/, in the order of every header
PAGES = [('math.html', 'RH as mathematics'), ('routes.html', 'Routes'), ('zeros.html', 'Zeros'), ('cusp.html', 'Photon and cusp'),
         ('holes.html', 'Holes'), ('brandt.html', 'Brandt joins'), ('geometry.html', 'Geometry'), ('kerr.html', 'Kerr'),
         ('flow.html', 'Flow'), ('new.html', 'New in Lean'), ('dec13.html', 'New in Lean: 13 December'), ('results.html', 'New results'), ('loops.html', 'Loops'), ('orbits.html', 'Orbits'), ('step.html', 'Step'),
         ('levels.html', 'Levels'), ('unfold.html', 'Unfold'), ('codes.html', 'Codes'), ('index.html#/live', 'Statement graph →')]

_ROW = re.compile(r'^\| (\d{4}-\d\d-\d\d) \| ([^|]+?) \| (.*) \| \*\*([^*]+)\*\* \| (.*) \| \[([^\]]+)\]\(receipts/[^)]+\) \|$')


def index_rows():
    """compute/INDEX.md as {receipt id: {date, name, q, v, nodes}}."""
    rows = {}
    with open(P('compute', 'INDEX.md'), encoding='utf-8') as f:
        for l in f:
            m = _ROW.match(l.rstrip('\n'))
            if m:
                date, name, q, v, nodes, rid = m.groups()
                rows[rid] = {'id': rid, 'date': date, 'name': name.strip(), 'q': q.strip(), 'v': v.strip(), 'nodes': nodes.strip()}
    return rows


def inline(s):
    """Inline markdown to HTML: code spans and **bold**; everything else escaped."""
    out, pos, on = [], 0, [False]

    def text(t):   # a `**` outside code turns bold on or off, so bold may run across a code span
        parts = t.split('**')
        for k, part in enumerate(parts):
            if k:
                on[0] = not on[0]
                out.append('<b>' if on[0] else '</b>')
            out.append(html.escape(part, quote=False))

    for m in re.finditer(r'`([^`]+)`', s):
        text(s[pos:m.start()])
        out.append('<code>' + html.escape(m.group(1), quote=False) + '</code>')
        pos = m.end()
    text(s[pos:])
    if on[0]:
        out.append('</b>')
    return ''.join(out)


def _cells(line):
    cells, cur, code = [], [], False
    for ch in line.strip():
        if ch == '`':
            code = not code
        if ch == '|' and not code:
            cells.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    cells.append(''.join(cur).strip())
    return cells[1:-1]


def block(text):
    """A section of a RESULTS.md to HTML, as written: paragraphs, list items (with their own markers), tables."""
    out, para, lines, i = [], [], text.strip('\n').split('\n'), 0

    def flush():
        if para:
            cls, mark, body = para[0]
            out.append(f'<p class="{cls}">{mark}{inline(" ".join(body))}</p>')
            para.clear()

    while i < len(lines):
        raw, s = lines[i], lines[i].strip()
        if s.startswith('|'):
            flush()
            rows = []
            while i < len(lines) and lines[i].strip().startswith('|'):
                rows.append(_cells(lines[i]))
                i += 1
            body = [r for r in rows[1:] if not all(re.fullmatch(r':?-+:?', c) for c in r)]
            out.append('<div class="tbl"><table><thead><tr>' + ''.join(f'<th>{inline(c)}</th>' for c in rows[0]) + '</tr></thead><tbody>'
                       + ''.join('<tr>' + ''.join(f'<td>{inline(c)}</td>' for c in r) + '</tr>' for r in body) + '</tbody></table></div>')
            continue
        m = re.match(r'^(\d+\.|\*|-)\s+(.*)$', s)
        if not s:
            flush()
        elif m:
            flush()
            deep = len(raw) - len(raw.lstrip()) >= 2
            mark = f'<span class="mk">{m.group(1) if m.group(1)[0].isdigit() else "•"}</span> '
            para.append(('li li2' if deep else 'li', mark, [m.group(2)]))
        elif para:
            para[0][2].append(s)
        else:
            para.append(('', '', [s]))
        i += 1
    flush()
    return ''.join(out)


def results(rid):
    """A receipt's RESULTS.md: its title line, its VERDICT line, and its `##` sections in order, each as HTML."""
    with open(P('compute', 'receipts', rid, 'RESULTS.md'), encoding='utf-8') as f:
        text = f.read()
    head, *secs = re.split(r'^## ', text, flags=re.M)
    verdict = next((l for l in head.split('\n') if l.startswith('VERDICT:')), '')
    title = head.split('\n')[0].lstrip('# ').strip()
    return {'title': inline(title), 'verdict': inline(verdict), 'sections': [{'h': inline(s.split('\n')[0].strip()), 'html': block(s.split('\n', 1)[1] if '\n' in s else '')} for s in secs]}


def sections(*path):
    """A markdown file of the repository cut into its `##` sections, each as HTML, as written."""
    with open(P(*path), encoding='utf-8') as f:
        _head, *secs = re.split(r'^## ', f.read(), flags=re.M)
    return [{'h': inline(s.split('\n')[0].strip()), 'html': block(s.split('\n', 1)[1] if '\n' in s else '')} for s in secs]


def lean_card(names):
    """Named Lean statements, each with its status and its conclusion as Lean prints it; a name not in the Lean data is said so."""
    Ld, out = lean(), []
    for n in names:
        r = Ld['R'].get(n) or Ld['I'].get(n)
        if r is None:
            out.append(f'<div class="ctx"><span class="mono">{html.escape(n)}</span> <span class="badge v-inc">not in the Lean data</span></div>')
        else:
            hyps = ''.join(h + '\n' for h in r['hyps'])
            out.append(f'<div class="ctx">{stmt(n)}<pre class="cc">{html.escape(hyps + ("⊢ " if hyps else "") + r["concl"])}</pre></div>')
    return '<div class="card">' + ''.join(out) + '</div>'


def data(rid, name):
    with open(P('compute', 'receipts', rid, 'data', name), encoding='utf-8') as f:
        return json.load(f)


def page(self_href, title, anchors, body, footer, blob, script):
    """The whole page: header (the page's own anchors, then every other page), body, footer, data and script."""
    nav = ''.join(f'<a href="{h}">{html.escape(t)}</a>' for h, t in PAGES if h != self_href)
    own = ''.join(f'<a href="#{a}">{html.escape(t)}</a>' for a, t in anchors)
    js = json.dumps(blob, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    return (f'<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f'<title>{html.escape(title)}</title>\n<style>{CSS}</style>\n</head>\n<body>\n<header>\n  <h1>{html.escape(title)}</h1>\n  <nav class="sec">{own}</nav>\n'
            f'  <details><summary>Pages ▾</summary><nav>{nav}</nav></details>\n</header>\n<main>\n{body}\n<footer>{footer}</footer>\n</main>\n<div id="tip"></div>\n'
            f'<script>\nconst D = {js};\n{JS}\n{script}\n</script>\n</body>\n</html>\n')


def receipt_head(r, res):
    """The heading block of one receipt's section: its name, date, recorded verdict, question, and its VERDICT line."""
    return (f'<p class="rid"><span class="mono">{html.escape(r["id"])}</span> <span class="badge {vclass(r["v"])}">{html.escape(r["v"])}</span></p>'
            f'<p class="lede"><b>Asked:</b> {inline(r["q"])}</p><p class="verdict">{res["verdict"]}</p>')


def written(res, keep=None, skip=()):
    """The receipt's sections as written, each in a fold; `keep` names the ones open at first."""
    out = []
    for s in res['sections']:
        plain = re.sub(r'<[^>]+>', '', s['h'])
        if any(plain.startswith(k) for k in skip):
            continue
        op = ' open' if keep and any(plain.startswith(k) for k in keep) else ''
        out.append(f'<details class="wr"{op}><summary>{s["h"]}</summary>{s["html"]}</details>')
    return '<div class="written"><h4>The write-up, as written</h4>' + ''.join(out) + '</div>'


_LEAN = {}


def lean():
    """Lean's own output: sealed statements (dag/routes.jsonl) and intake theorems (dag/intake_graph.jsonl)."""
    if not _LEAN:
        R, I = {}, {}
        with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
            for l in f:
                if l.strip():
                    r = json.loads(l)
                    R[r['name']] = r
        with open(P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
            for l in f:
                if l.strip():
                    r = json.loads(l)
                    if r['name'] not in R:
                        I.setdefault(r['name'], r)
        _LEAN.update(R=R, I=I, under={n.replace('.', '_'): n for n in R})
    return _LEAN


def statements(cell):
    """The Lean statements a `nodes` cell of compute/INDEX.md names (sealed ones written with `_` for `.`, intake ones dotted)."""
    L, out = lean(), []
    for tok in re.findall(r"[A-Za-z][\w.′']*", cell):
        n = L['under'].get(tok) or (tok if tok in L['R'] or tok in L['I'] else None)
        if n and n not in out:
            out.append(n)
    return out


def stmt(n):
    """One Lean statement with its status, read from Lean's output; the link goes to the statement graph."""
    L = lean()
    r = L['R'].get(n)
    if r:
        b = '<span class="badge b-open">open</span>' if r['open'] else '<span class="badge b-sealed">sealed</span>'
        if not r['open'] and r['reaches_open']:
            b += f'<span class="badge b-open">rests on {len(r["reaches_open"])} open</span>'
        if r['live']:
            b += '<span class="badge b-live">live</span>'
        b += '<span class="badge b-equiv">⟺ RH</span>' if r['equiv'] else '<span class="badge b-door">door</span>' if r['door'] else ''
        href = 'index.html#/' + ('door' if r['door'] or r['equiv'] else 'node') + '/' + n
    else:
        r = L['I'][n]
        b = '<span class="badge b-intake">intake</span>' + ('<span class="badge b-door">door</span>' if r['door'] else '')
        b += '<span class="badge b-open">sorryAx</span>' if 'sorryAx' in r['axioms'] else ''
        href = 'index.html#/' + ('door/' + n if r['door'] or r['equiv'] else 'search/' + n.split('.')[-1])
    return f'<a class="mono" href="{html.escape(href)}">{html.escape(n)}</a> {b}'


def vclass(v):
    u = v.upper()
    return 'v-pos' if u.startswith('POS') else 'v-neg' if u.startswith('NEG') else 'v-mixed' if u in ('MIXED', 'PARTIAL') else 'v-inc'


CSS = r'''
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --door-bg:#eaf0ff; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --band:rgba(194,65,12,.07);
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --band:rgba(255,155,106,.09);
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --door-bg:#1c2540; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --band:rgba(255,155,106,.09);
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}

a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
header nav{display:flex;gap:2px}
header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px}
@media (max-width:600px){header h1{display:none}}
html{scroll-padding-top:calc(var(--hdr,38px) + 10px)}
.spacer{flex:1}

main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 48px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 10px;max-width:900px}
.rid{margin:0 0 6px}
.verdict{margin:0 0 14px;max-width:900px;border-left:3px solid var(--line);padding:2px 0 2px 12px}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
code{overflow-wrap:anywhere}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)} .b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-intake{color:var(--door);background:var(--door-bg)} .b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)} .b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.v-pos{color:var(--sealed);background:var(--sealed-bg)} .v-neg{color:var(--open);background:var(--open-bg)}
.v-mixed{color:var(--live);background:var(--live-bg)} .v-inc{color:var(--muted);border-color:var(--line)}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;height:auto;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin:0 0 14px}
@media (max-width:820px){.grid2{grid-template-columns:1fr}}
.stats{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 14px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:140px}
.stat b{display:block;font-size:20px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:4px 16px;color:var(--muted);font-size:12.5px;margin:6px 0 0;align-items:center}
.legend i{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:5px;vertical-align:-1px}
.legend i.ln{width:18px;height:0;border-radius:0;border-top:2px dashed currentColor;vertical-align:3px}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax .lab{font-size:11.5px}
.ax line{stroke:var(--grid);stroke-width:1}
.ax .frame{stroke:var(--line)}
.hl{stroke-width:1.3;stroke-dasharray:5 4}
.hl-t{font-size:11px;font-family:var(--sans)}
.bandr{fill:var(--band)}
.ctx{margin:3px 0;font-size:13px;overflow-wrap:anywhere}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:10px 14px;margin:0 0 14px}
.cc{margin:1px 0 7px;white-space:pre-wrap;font-size:11.5px;line-height:1.4;color:var(--muted);overflow-wrap:anywhere}
.controls{display:flex;flex-wrap:wrap;gap:10px 26px;align-items:center;margin:0 0 12px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:220px;flex:1}
.ctl label{font-size:13px;color:var(--muted)} .ctl label b{color:var(--ink);font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.btn{font:inherit;font-size:13px;padding:5px 12px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:8px;cursor:pointer}
.btn.on{background:var(--ink);color:var(--bg)}
.pic text{font-family:var(--sans);font-size:11.5px;fill:var(--muted)} .pic .ink{fill:var(--ink)}
.written{margin:14px 0 0}
.written h4{margin:0 0 6px;font-size:13px;font-weight:650;color:var(--muted);letter-spacing:.03em;text-transform:uppercase}
details.wr{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;margin:0 0 8px}
details.wr summary{cursor:pointer;font-weight:650;font-size:14px}
details.wr p{margin:8px 0;font-size:14px;max-width:920px}
details.wr p.li{padding-left:26px;text-indent:-26px}
details.wr p.li2{margin-left:26px}
details.wr .mk{display:inline-block;min-width:22px;text-indent:0;color:var(--muted);font-family:var(--mono);font-size:12.5px}
.tbl{overflow-x:auto;border:1px solid var(--line);border-radius:10px;margin:8px 0;background:var(--panel)}
table{border-collapse:collapse;width:100%;font-size:13.5px}
th,td{text-align:left;vertical-align:top;padding:6px 12px;border-bottom:1px solid var(--line)}
th{font-size:12px;font-weight:650;color:var(--muted)}
tr:last-child td{border-bottom:0}
td.n{font-family:var(--mono);font-variant-numeric:tabular-nums;white-space:nowrap}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
'''

JS = r'''
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const fmt = (v, n = 4) => v === 0 ? '0' : (Math.abs(v) >= 1e5 || Math.abs(v) < 1e-3) ? v.toExponential(2) : String(+v.toPrecision(n));
function ticks(min, max, n = 5){ const span = max - min, s0 = Math.pow(10, Math.floor(Math.log10(span / n))), e = span / n / s0;
  const st = s0 * (e >= 7.5 ? 10 : e >= 3.5 ? 5 : e >= 1.5 ? 2 : 1), t = [];
  for (let v = Math.ceil(min / st - 1e-9) * st; v <= max + st * 1e-9; v += st) t.push(+v.toFixed(12)); return t; }
function logTicks(min, max){ const t = []; for (let k = Math.floor(Math.log10(min)); k <= Math.ceil(Math.log10(max)); k++){ const v = Math.pow(10, k); if (v >= min * 0.999 && v <= max * 1.001) t.push(v); } return t; }
// points and lines on two axes. o = {w, h, x: {min, max, log, label, ticks, fmt}, y: {...}, series: [{pts: [[x, y, tip]], color, line, r, dash, open}],
//   hlines: [{y, label, color}], bands: [{y0, y1, label}]}
function plot(el, o){
  const W = o.w || 560, H = o.h || 310, m = {l: 58, r: 16, t: 14, b: 42};
  const sc = (a, lo, hi) => { const f = a.log ? Math.log10 : (v => v), a0 = f(a.min), a1 = f(a.max); return v => lo + (f(v) - a0) / (a1 - a0) * (hi - lo); };
  const fx = sc(o.x, m.l, W - m.r), fy = sc(o.y, H - m.b, m.t);
  const xt = o.x.ticks || (o.x.log ? logTicks(o.x.min, o.x.max) : ticks(o.x.min, o.x.max)), yt = o.y.ticks || (o.y.log ? logTicks(o.y.min, o.y.max) : ticks(o.y.min, o.y.max));
  const fxl = o.x.fmt || (v => fmt(v)), fyl = o.y.fmt || (v => fmt(v));
  let s = '<g class="ax">';
  (o.bands || []).forEach(b => { const y0 = fy(Math.min(b.y1, o.y.max)), y1 = fy(Math.max(b.y0, o.y.min));
    s += `<rect class="bandr" x="${m.l}" y="${y0}" width="${W - m.l - m.r}" height="${y1 - y0}"/><text x="${W - m.r - 6}" y="${y0 + 13}" text-anchor="end">${esc(b.label)}</text>`; });
  xt.forEach(v => { const x = fx(v); s += `<line x1="${x}" y1="${m.t}" x2="${x}" y2="${H - m.b}"/><text x="${x}" y="${H - m.b + 15}" text-anchor="middle">${esc(fxl(v))}</text>`; });
  yt.forEach(v => { const y = fy(v); s += `<line x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}"/><text x="${m.l - 7}" y="${y + 4}" text-anchor="end">${esc(fyl(v))}</text>`; });
  s += `<rect class="frame" x="${m.l}" y="${m.t}" width="${W - m.l - m.r}" height="${H - m.t - m.b}" fill="none"/>`;
  s += `<text class="lab" x="${(m.l + W - m.r) / 2}" y="${H - 6}" text-anchor="middle">${esc(o.x.label)}</text>`;
  s += `<text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">${esc(o.y.label)}</text></g>`;
  (o.hlines || []).forEach(h => { const y = fy(h.y); s += `<line class="hl" x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}" stroke="${h.color || 'var(--open)'}"/><text class="hl-t" x="${m.l + 6}" y="${y - 5}" fill="${h.color || 'var(--open)'}">${esc(h.label)}</text>`; });
  (o.ranges || []).forEach(q => { const c = q.color || 'var(--accent)', cl = v => Math.max(Math.min(v, o.y.max), o.y.min);
    q.pts.forEach(p => { if (p[0] < o.x.min || p[0] > o.x.max) return; const x = fx(p[0]).toFixed(1);
      s += `<line x1="${x}" y1="${fy(cl(p[1])).toFixed(1)}" x2="${x}" y2="${fy(cl(p[2])).toFixed(1)}" stroke="${c}" stroke-width="${q.w || 6}" stroke-linecap="round" opacity=".4"${p[3] ? ` data-tip="${esc(p[3])}"` : ''}/>`; }); });
  (o.series || []).forEach(q => { const c = q.color || 'var(--accent)', pts = q.pts.filter(p => p[0] >= o.x.min && p[0] <= o.x.max && p[1] >= o.y.min && p[1] <= o.y.max);
    if (q.line && pts.length > 1) s += `<path d="${pts.map((p, i) => (i ? 'L' : 'M') + fx(p[0]).toFixed(1) + ',' + fy(p[1]).toFixed(1)).join('')}" fill="none" stroke="${c}" stroke-width="1.6"${q.dash ? ' stroke-dasharray="5 4"' : ''}/>`;
    if (q.r !== 0) pts.forEach(p => { s += `<circle cx="${fx(p[0]).toFixed(1)}" cy="${fy(p[1]).toFixed(1)}" r="${q.r || 3.2}" fill="${q.open ? 'var(--panel)' : c}" stroke="${c}" stroke-width="1.2"${p[2] ? ` data-tip="${esc(p[2])}"` : ''}/>`; }); });
  el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(o.aria || '')}">${s}</svg>`;
}
// bars. o = {w, h, y: {max, label, log, min}, cats: [{label, bars: [{v, color, tip, text}]}]}
function bars(el, o){
  const W = o.w || 560, H = o.h || 300, m = {l: 58, r: 14, t: 16, b: o.b || 46}, lo = o.y.log ? Math.log10(o.y.min) : 0, hi = o.y.log ? Math.log10(o.y.max) : o.y.max;
  const fy = v => H - m.b - ((o.y.log ? Math.log10(Math.max(v, o.y.min)) : v) - lo) / (hi - lo) * (H - m.t - m.b);
  const yt = o.y.ticks || (o.y.log ? logTicks(o.y.min, o.y.max) : ticks(0, o.y.max)), cw = (W - m.l - m.r) / o.cats.length;
  let s = '<g class="ax">';
  yt.forEach(v => { const y = fy(v); s += `<line x1="${m.l}" y1="${y}" x2="${W - m.r}" y2="${y}"/><text x="${m.l - 7}" y="${y + 4}" text-anchor="end">${esc(fmt(v))}</text>`; });
  s += `<text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">${esc(o.y.label)}</text>`;
  o.cats.forEach((c, i) => { const x0 = m.l + i * cw, n = c.bars.length, bw = Math.min(46, cw * 0.78 / n), g = (cw - bw * n) / 2;
    String(c.label).split('\n').forEach((t, k) => { s += `<text x="${x0 + cw / 2}" y="${H - m.b + 15 + 13 * k}" text-anchor="middle">${esc(t)}</text>`; });
    c.bars.forEach((b, j) => { if (b.v === null || b.v === undefined){ s += `<text x="${x0 + g + bw * (j + .5)}" y="${H - m.b - 6}" text-anchor="middle">${esc(b.text || 'none')}</text>`; return; }
      const y = fy(b.v); s += `<rect x="${x0 + g + bw * j}" y="${y}" width="${bw - 2}" height="${Math.max(1, H - m.b - y)}" rx="2" fill="${b.color || 'var(--accent)'}"${b.tip ? ` data-tip="${esc(b.tip)}"` : ''}/>`;
      if (b.text !== '') s += `<text x="${x0 + g + bw * (j + .5) - 1}" y="${y - 5}" text-anchor="middle">${esc(b.text || fmt(b.v, 3))}</text>`; }); });
  el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(o.aria || '')}">${s}</g></svg>`;
}
const tip = $('tip');
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]');
  if (!el){ tip.style.display = 'none'; return; }
  tip.innerHTML = el.getAttribute('data-tip'); tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; });

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
'''
