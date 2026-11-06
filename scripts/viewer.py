#!/usr/bin/env python3
"""scripts/viewer.py — write dag/viewer/index.html, a self-contained clickable view of the proof DAG.

Reads dag/routes.jsonl (`lake env lean scripts/routes.lean`), dag/graph.jsonl (`lake env lean scripts/graph.lean`) and
dag/nodes.yaml (registry prose only). Status (open / sealed / live / door / used by) comes only from the two Lean files;
nodes.yaml contributes the plain-English line, never a status. No library: the page is HTML, CSS and JS inline.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)


def read_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def parse_nodes_yaml(path):
    """The subset of YAML that dag/nodes.yaml uses: a list of maps with plain, double-quoted (JSON-compatible) and
    folded/literal block scalars."""
    entries, cur, block, buf = [], None, None, []

    def flush():
        nonlocal block, buf
        if block and cur is not None:
            k, style = block
            lines = buf[:]
            while lines and not lines[-1].strip():
                lines.pop()
            if style.startswith('|'):
                cur[k] = '\n'.join(lines)
            else:
                out, para = [], []
                for ln in lines:
                    if ln.strip():
                        para.append(ln.strip())
                    else:
                        out.append(' '.join(para)); para = []
                out.append(' '.join(para))
                cur[k] = '\n'.join(out)
        block, buf = None, []

    def scalar(v):
        v = v.strip()
        if v.startswith('"'):
            try:
                return json.loads(v)
            except Exception:
                return v.strip('"')
        if v.startswith("'") and v.endswith("'"):
            return v[1:-1].replace("''", "'")
        return v

    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.rstrip('\n')
            if line.startswith('  - '):
                flush()
                cur = {}
                entries.append(cur)
                line = '    ' + line[4:]
            if cur is None:
                continue
            if block and (line.startswith('      ') or not line.strip()):
                buf.append(line[6:])
                continue
            m = re.match(r'^    ([A-Za-z_]+):(?: (.*))?$', line)
            if m:
                flush()
                k, v = m.group(1), (m.group(2) or '')
                if v.strip() in ('>-', '>', '|', '|-', '>+', '|+'):
                    block = (k, v.strip())
                else:
                    cur[k] = scalar(v)
        flush()
    return entries


BOILER = re.compile(r'^No source docstring;.*$')


def prose_of(stmt):
    """Split a registry statement into (plain-English prose, route line); drop the Lean echo and boilerplate."""
    if not stmt:
        return '', ''
    s = stmt.strip()
    m = re.match(r'^Lean statement:\s*`(.*?)`\.?\s*(.*)$', s, re.S)
    if m:
        s = m.group(2).strip()
    route = ''
    m = re.search(r'(?:^|\s)Route:\s*(.*)$', s, re.S)
    if m:
        route = m.group(1).strip()
        s = s[:m.start()].strip()
    if BOILER.match(s):
        s = ''
    return s, route


def main():
    R = read_jsonl(P('dag', 'routes.jsonl'))
    gpath = P('dag', 'graph.jsonl')
    if not os.path.exists(gpath):
        sys.exit('dag/graph.jsonl missing: run `lake env lean scripts/graph.lean` first')
    G = {g['name']: g for g in read_jsonl(gpath)}
    Y = {}
    try:
        for e in parse_nodes_yaml(P('dag', 'nodes.yaml')):
            if e.get('name'):
                Y[e['name']] = e
    except OSError:
        pass

    names = sorted(r['name'] for r in R)
    idx = {n: i for i, n in enumerate(names)}
    by = {r['name']: r for r in R}
    ix = lambda xs: sorted(idx[x] for x in xs if x in idx)
    nodes = []
    missing_graph = 0
    for n in names:
        r = by[n]
        g = G.get(n)
        if g is None:
            missing_graph += 1
            g = {'namespace': n.rsplit('.', 1)[0] if '.' in n else '', 'deps': [], 'twins': [], 'defs': []}
        mod = r['module']
        tf = mod.replace('.', '/') + '.lean'
        sid = mod.split('.', 1)[1][len('Thm_'):] if mod.startswith('Theorems.Thm_') else ''
        sf = f'Solutions/S_{sid}.lean' if sid and os.path.exists(P('Solutions', f'S_{sid}.lean')) else ''
        y = Y.get(n, {})
        en, route = prose_of(y.get('statement', ''))
        nodes.append({
            'n': n, 'ns': g['namespace'], 'm': mod, 'f': tf, 's': sf,
            'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'],
            'h': r['hyps'], 'c': r['concl'],
            'ro': ix(r['reaches_open']), 'ub': ix(r['used_by_doors']),
            'dp': ix(g['deps']), 'tw': ix(g['twins']), 'df': g['defs'],
            'en': en, 'rt': route, 'ti': y.get('tier', ''), 'bp': y.get('blueprint', ''), 'src': y.get('source', ''),
        })
    data = {'nodes': nodes, 'root': 'RH.riemann_hypothesis',
            'counts': {'statements': len(nodes), 'edges': sum(len(x['dp']) for x in nodes),
                       'doors': sum(1 for x in nodes if x['d']), 'open': sum(1 for x in nodes if x['o'])}}
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    html = TEMPLATE.replace('/*__DATA__*/', blob)
    os.makedirs(P('dag', 'viewer'), exist_ok=True)
    out = P('dag', 'viewer', 'index.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(html)
    print(f'viewer: {len(nodes)} statements, {data["counts"]["edges"]} direct edges, {data["counts"]["doors"]} doors, '
          f'{data["counts"]["open"]} open; {len(Y)} registry entries; '
          f'{missing_graph} statements missing from graph.jsonl (rerun scripts/graph.lean if > 0); '
          f'wrote dag/viewer/index.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>RH proof DAG</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3; --loose:#8a8f98;
  --edge:#b9bbc0; --edge-hi:#2a5bd7; --shadow:0 1px 2px rgba(0,0,0,.06);
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root{
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f; --loose:#80868f;
    --edge:#4a4f57; --edge-hi:#7aa2ff; --shadow:none;
  }
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:10px 16px;
  display:flex;flex-wrap:wrap;gap:10px 18px;align-items:center}
header h1{font-size:16px;margin:0;font-weight:650;white-space:nowrap}
nav{display:flex;gap:4px;flex-wrap:wrap}
nav a{padding:5px 10px;border-radius:6px;color:var(--ink);font-size:14px}
nav a.on{background:var(--soft);font-weight:600}
nav a:hover{text-decoration:none;background:var(--soft)}
.hist{display:flex;gap:4px}
.hist button,.btn{font:inherit;font-size:13px;padding:4px 10px;border:1px solid var(--line);background:var(--panel);
  color:var(--ink);border-radius:6px;cursor:pointer}
.hist button:hover,.btn:hover{background:var(--soft)}
.btn.on{background:var(--soft);font-weight:600}
#q{font:inherit;font-size:14px;padding:5px 10px;border:1px solid var(--line);border-radius:6px;background:var(--bg);
  color:var(--ink);width:min(320px,100%)}
.spacer{flex:1}
#wrap{display:grid;grid-template-columns:minmax(0,1fr) 440px;gap:0;min-height:calc(100vh - 54px)}
#main{padding:18px 20px 60px;min-width:0}
#side{border-left:1px solid var(--line);background:var(--panel);padding:16px 18px 60px;position:sticky;top:54px;
  height:calc(100vh - 54px);overflow:auto}
@media (max-width:1000px){#wrap{grid-template-columns:1fr}#side{position:static;height:auto;border-left:0;border-top:1px solid var(--line)}}
h2{font-size:20px;margin:4px 0 6px;font-weight:650}
h3{font-size:15px;margin:22px 0 8px;font-weight:650}
.sub{color:var(--muted);font-size:14px;margin:0 0 14px}
.mono,code,pre{font-family:var(--mono);font-size:12.5px}
pre{white-space:pre-wrap;word-break:break-word;margin:0;line-height:1.45}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin-right:4px;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-loose{color:var(--loose);border-color:var(--loose)}
.b-rests{color:var(--open);border-color:var(--open)}
.card{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px;margin:0 0 10px;box-shadow:var(--shadow)}
.card .title{font-family:var(--mono);font-size:13.5px;font-weight:600;word-break:break-all}
.card .meta{color:var(--muted);font-size:13px;margin:2px 0 6px}
.hyp{border-left:3px solid var(--line);padding:2px 0 2px 10px;margin:4px 0}
.goal{border-left:3px solid var(--door);padding:2px 0 2px 10px;margin:6px 0 0}
.inputs{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:8px}
.input{border:1.5px dashed var(--open);background:var(--open-bg);border-radius:8px;padding:8px 10px}
.input.inst{border-color:var(--line);background:var(--soft)}
.input .k{font-size:11.5px;color:var(--muted);font-family:var(--sans);margin-bottom:3px}
.chip{display:inline-block;font-family:var(--mono);font-size:12px;padding:2px 8px;margin:2px 4px 2px 0;border-radius:6px;
  background:var(--soft);border:1px solid var(--line);color:var(--ink);cursor:pointer;word-break:break-all;text-align:left}
.chip:hover{border-color:var(--accent);text-decoration:none}
.chip.open{border-color:var(--open);color:var(--open)}
.chip.door{border-color:var(--door)}
.chip.sel{outline:2px solid var(--accent)}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:12px}
@media (max-width:700px){.grid2{grid-template-columns:1fr}}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{font-size:12.5px;color:var(--muted);font-weight:600}
td.num,th.num{text-align:right;font-variant-numeric:tabular-nums}
tr.ns-top{cursor:pointer} tr.ns-top:hover td{background:var(--soft)}
details{margin:4px 0} summary{cursor:pointer;color:var(--ink)} summary::marker{color:var(--muted)}
.tree ul{list-style:none;margin:0;padding-left:18px;border-left:1px solid var(--line)}
.tree>ul{padding-left:0;border-left:0}
.tree li{margin:2px 0}
.tree .chip{word-break:normal;overflow-wrap:anywhere}
.tree .tog{display:inline-block;width:16px;color:var(--muted);cursor:pointer;user-select:none;font-family:var(--mono)}
.tree .seen{color:var(--muted);font-size:12px}
.gbox{background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:auto;max-height:72vh;position:relative}
.gbox svg{display:block}
.gtools{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin:0 0 8px;font-size:13px;color:var(--muted)}
svg .nd rect{fill:var(--panel);stroke:var(--line);stroke-width:1.2}
svg .nd.sealed rect{fill:var(--sealed-bg);stroke:var(--sealed)}
svg .nd.open rect{fill:var(--open-bg);stroke:var(--open);stroke-width:2}
svg .nd.door rect{stroke:var(--door);stroke-width:2}
svg .nd.equiv rect{fill:var(--equiv-bg);stroke:var(--equiv)}
svg .nd.live rect{stroke-dasharray:0}
svg .nd.focus rect{stroke:var(--accent);stroke-width:3}
svg .nd.sel rect{stroke:var(--accent);stroke-width:3}
svg .nd text{fill:var(--ink);font-family:var(--mono);font-size:11.5px}
svg .nd text.ns{fill:var(--muted);font-size:10px}
svg .nd{cursor:pointer}
svg .nd .livebar{fill:var(--live)}
svg path.e{fill:none;stroke:var(--edge);stroke-width:1.2}
svg path.e.hi{stroke:var(--edge-hi);stroke-width:2}
svg path.e.tw{stroke-dasharray:4 3}
svg .more text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.legend{display:flex;flex-wrap:wrap;gap:8px 16px;font-size:13px;color:var(--muted);align-items:center}
.sw{display:inline-block;width:22px;height:13px;border-radius:3px;vertical-align:-2px;margin-right:5px;border:1.5px solid var(--line);background:var(--panel)}
.sw.open{background:var(--open-bg);border-color:var(--open)} .sw.sealed{background:var(--sealed-bg);border-color:var(--sealed)}
.sw.door{border-color:var(--door);border-width:2px} .sw.equiv{background:var(--equiv-bg);border-color:var(--equiv)}
.sw.live{border-left:5px solid var(--live)}
#side h2{font-size:15px;font-family:var(--mono);word-break:break-all;margin-top:0}
#side .sec{margin:14px 0 4px;font-size:12px;font-weight:650;color:var(--muted);text-transform:uppercase;letter-spacing:.04em}
#side .empty{color:var(--muted);font-size:13.5px}
.prose{font-size:14px;line-height:1.55}
.note{font-size:12.5px;color:var(--muted)}
.list{columns:2 280px;column-gap:16px}
.list>div{break-inside:avoid}
.kpi{display:flex;gap:10px;flex-wrap:wrap;margin:6px 0 16px}
.kpi div{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:6px 12px;font-size:13px;color:var(--muted)}
.kpi b{display:block;font-size:18px;color:var(--ink);font-variant-numeric:tabular-nums}
</style>
</head>
<body>
<header>
  <h1>RH proof DAG</h1>
  <nav id="nav">
    <a href="#/live" data-v="live">0 · Live path</a>
    <a href="#/routes" data-v="routes">1 · Routes</a>
    <a href="#/ns" data-v="ns">Namespaces</a>
    <a href="#/loose" data-v="loose">Loose</a>
    <a href="#/legend" data-v="legend">Legend</a>
  </nav>
  <div class="hist"><button onclick="history.back()" title="Back">&larr;</button><button onclick="history.forward()" title="Forward">&rarr;</button></div>
  <div class="spacer"></div>
  <input id="q" type="search" placeholder="Search names (substring)…" autocomplete="off">
</header>
<div id="wrap"><main id="main"></main><aside id="side"></aside></div>
<script id="data" type="application/json">/*__DATA__*/</script>
<script>
'use strict';
const D = JSON.parse(document.getElementById('data').textContent);
const N = D.nodes, BY = new Map(N.map((x, i) => [x.n, i]));
const RD = N.map(() => []);                       // direct dependents
N.forEach((x, i) => x.dp.forEach(j => RD[j].push(i)));
const USES = N.map(() => []);                     // door -> everything it reaches (from used_by_doors)
N.forEach((x, i) => x.ub.forEach(d => USES[d].push(i)));
const ROOT = BY.get(D.root);
const isHelper = x => !x.d && !x.e;
const isLoose = x => isHelper(x) && x.ub.length === 0;
// open statements reachable along direct edges (cached)
const OR = new Array(N.length);
function openReach(i){
  if (OR[i]) return OR[i];
  const seen = new Set([i]), st = [i], res = [];
  while (st.length){ const v = st.pop(); if (N[v].o) res.push(v); for (const w of N[v].dp) if (!seen.has(w)){ seen.add(w); st.push(w); } }
  return OR[i] = res;
}
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => { const p = n.split('.'); return p[p.length-1]; };
const tail = (s, k) => s.length > k ? '…' + s.slice(s.length - k + 1) : s;
const cut = (s, k) => s.length > k ? s.slice(0, k - 1) + '…' : s;
const enc = encodeURIComponent;
const prose = t => esc(tex(t)).replace(/`([^`]+)`/g, '<code>$1</code>');
function tex(s){ // light-touch LaTeX-to-text; registry prose only
  const M = {'\\zeta':'ζ','\\Gamma':'Γ','\\xi':'ξ','\\pi':'π','\\rho':'ρ','\\sigma':'σ','\\lambda':'λ','\\mu':'μ','\\chi':'χ',
    '\\Lambda':'Λ','\\varepsilon':'ε','\\epsilon':'ε','\\alpha':'α','\\beta':'β','\\gamma':'γ','\\delta':'δ','\\theta':'θ',
    '\\kappa':'κ','\\phi':'φ','\\varphi':'φ','\\psi':'ψ','\\omega':'ω','\\Phi':'Φ','\\Psi':'Ψ','\\neq':'≠','\\ne':'≠','\\le':'≤','\\leq':'≤',
    '\\ge':'≥','\\geq':'≥','\\to':'→','\\infty':'∞','\\in':'∈','\\notin':'∉','\\mathbb N':'ℕ','\\mathbb Z':'ℤ','\\mathbb Q':'ℚ',
    '\\mathbb R':'ℝ','\\mathbb C':'ℂ','\\cdot':'·','\\times':'×','\\sum':'Σ','\\prod':'Π','\\int':'∫','\\sqrt':'√','\\pm':'±',
    '\\subseteq':'⊆','\\subset':'⊂','\\cap':'∩','\\cup':'∪','\\forall':'∀','\\exists':'∃','\\iff':'⇔','\\Rightarrow':'⇒',
    '\\implies':'⇒','\\langle':'⟨','\\rangle':'⟩','\\|':'‖','\\ldots':'…','\\dots':'…','\\circ':'∘','\\mapsto':'↦','\\approx':'≈'};
  s = s.replace(/\\operatorname\{([^}]*)\}/g, '$1').replace(/\\mathrm\{([^}]*)\}/g, '$1').replace(/\\text\{([^}]*)\}/g, '$1')
       .replace(/\\(?:left|right|big|Big|,|;|!|quad)/g, ' ').replace(/\\frac\{([^}]*)\}\{([^}]*)\}/g, '($1)/($2)')
       .replace(/\\mathbb\{([NZQRC])\}/g, '\\mathbb $1');
  s = s.replace(/\\[A-Za-z]+(?: [NZQRC](?![A-Za-z]))?|\\\|/g, m => M[m] !== undefined ? M[m] : m);
  return s.replace(/\$/g, '').replace(/[{}]/g, '').replace(/ {2,}/g, ' ');
}

// ---------- routing ----------
let SEL = null;
function parseHash(){
  const h = location.hash.replace(/^#\/?/, '');
  const [path, qs] = h.split('&sel=');
  const k = path.indexOf('/');
  const view = (k < 0 ? path : path.slice(0, k)) || 'live';
  const arg = k < 0 ? '' : decodeURIComponent(path.slice(k + 1));
  return {view, arg, sel: qs ? decodeURIComponent(qs) : null};
}
function viewHash(view, arg){ return '#/' + view + (arg ? '/' + enc(arg) : ''); }
function go(view, arg){ location.hash = viewHash(view, arg); }
function select(i){ // select keeps the current view, adds &sel= to the hash (so back/forward work)
  const {view, arg} = parseHash();
  location.hash = viewHash(view, arg) + '&sel=' + enc(N[i].n);
}
function openNode(i){ go(N[i].d || N[i].e ? 'door' : 'node', N[i].n); }
window.addEventListener('hashchange', render);
document.addEventListener('click', ev => {
  const a = ev.target.closest('[data-i]');
  if (!a) return;
  ev.preventDefault();
  const i = +a.dataset.i;
  if (a.dataset.go || ev.metaKey || ev.ctrlKey) return openNode(i);
  clearTimeout(clickT); clickT = setTimeout(() => select(i), ev.detail > 1 ? 1e9 : 220);
});
let clickT = null;
document.addEventListener('dblclick', ev => { const a = ev.target.closest('[data-i]'); if (a){ ev.preventDefault(); clearTimeout(clickT); openNode(+a.dataset.i); } });
const qEl = document.getElementById('q');
let qT = null;
qEl.addEventListener('input', () => { clearTimeout(qT); qT = setTimeout(() => { if (qEl.value.trim()) go('search', qEl.value.trim()); }, 250); });
qEl.addEventListener('keydown', e => { if (e.key === 'Enter' && qEl.value.trim()) go('search', qEl.value.trim()); });

function chip(i, opts){
  const x = N[i]; const cls = ['chip']; if (x.o) cls.push('open'); if (x.d || x.e) cls.push('door'); if (SEL === i) cls.push('sel');
  const label = opts && opts.full ? x.n : (opts && opts.label) || x.n;
  return `<a href="${viewHash(x.d||x.e?'door':'node', x.n)}" class="${cls.join(' ')}" data-i="${i}" title="${esc(x.n)}">${esc(label)}</a>`;
}
function badges(x){
  let b = '';
  b += x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (x.d) b += '<span class="badge b-door">door</span>';
  if (x.e) b += '<span class="badge b-equiv">≡ RH</span>';
  if (x.l) b += '<span class="badge b-live">live</span>';
  if (!x.o && (x.d || x.e) && x.ro.filter(j => j !== BY.get(x.n)).length) b += '<span class="badge b-rests">rests on open</span>';
  if (isLoose(x)) b += '<span class="badge b-loose">loose</span>';
  return b;
}
function stmtPre(x, maxHyp){
  let hs = x.h;
  let more = '';
  if (maxHyp && hs.length > maxHyp){ more = `<div class="note">… ${hs.length - maxHyp} more hypotheses</div>`; hs = hs.slice(0, maxHyp); }
  return (hs.length ? hs.map(h => `<div class="hyp"><pre>${esc(h)}</pre></div>`).join('') : '<div class="note">(no explicit hypotheses)</div>') + more +
    `<div class="goal"><pre>⊢ ${esc(x.c)}</pre></div>`;
}

// ---------- side panel ----------
function renderSide(){
  const S = document.getElementById('side');
  if (SEL === null){
    S.innerHTML = `<div class="sec">Details</div><p class="empty">Click any statement to see it here. Double-click (or ⌘/Ctrl-click) opens its own view.</p>
      <div class="sec">This build</div><p class="note">${D.counts.statements} frozen statements, ${D.counts.edges} direct edges,
      ${D.counts.doors} doors, ${D.counts.open} open. Status is read from Lean (<code>dag/routes.jsonl</code>, <code>dag/graph.jsonl</code>);
      the plain-English lines come from <code>dag/nodes.yaml</code> and carry no status.</p>` + legendHTML();
    return;
  }
  const i = SEL, x = N[i];
  const deps = x.dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const tw = new Set(x.tw);
  const rd = RD[i].slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const orc = openReach(i).filter(j => j !== i);
  let h = `<h2>${esc(x.n)}</h2><div>${badges(x)}</div>
    <div style="margin-top:8px;display:flex;gap:6px;flex-wrap:wrap">
      <a class="btn" href="${viewHash('node', x.n)}">Neighbourhood graph</a>
      ${x.d || x.e ? `<a class="btn" href="${viewHash('door', x.n)}">Route view</a>` : ''}
    </div>
    <div class="sec">Lean statement</div>${stmtPre(x)}`;
  if (x.en || x.rt){
    h += `<div class="sec">Plain English <span style="text-transform:none;font-weight:400">(nodes.yaml)</span></div>`;
    if (x.en) h += `<div class="prose">${prose(x.en)}</div>`;
    if (x.rt) h += `<div class="note" style="margin-top:4px">Route note: ${prose(x.rt)}</div>`;
  }
  h += `<div class="sec">Status (from Lean)</div><div class="prose">${x.o ? 'Open: its proof uses <code>sorry</code>.' : 'Sealed: its proof is closed.'}
    ${x.l ? ' On the live path from <code>RH.riemann_hypothesis</code>.' : ''}
    ${orc.length ? `<br>Its proof reaches ${orc.length} open statement${orc.length>1?'s':''}: ` + orc.map(j => chip(j)).join('') : ''}</div>`;
  h += `<div class="sec">Used by routes (${x.ub.length})</div>` + (x.ub.length ? x.ub.map(j => chip(j)).join('') : `<div class="empty">${x.d||x.e ? '—' : 'No route uses it (loose).'}</div>`);
  h += `<div class="sec">Direct dependencies (${deps.length})</div>` + (deps.length ? deps.map(j => chip(j) + (tw.has(j) ? '<span class="note"> via vendored copy</span>' : '')).join(' ') : '<div class="empty">None: uses no other frozen statement.</div>');
  h += `<div class="sec">Direct dependents (${rd.length})</div>` + (rd.length ? rd.map(j => chip(j)).join('') : '<div class="empty">No frozen statement uses it directly.</div>');
  if (x.df.length) h += `<div class="sec">Definitions in its type</div><div>${x.df.map(d => `<code class="chip" style="cursor:default">${esc(d)}</code>`).join('')}</div>`;
  h += `<div class="sec">Files</div><div class="mono"><a href="../../${esc(x.f)}">${esc(x.f)}</a>${x.s ? `<br><a href="../../${esc(x.s)}">${esc(x.s)}</a>` : ''}</div>`;
  h += `<div class="note" style="margin-top:4px">namespace <code>${esc(x.ns)}</code>${x.ti ? ` · tier ${esc(x.ti)}` : ''}${x.bp ? ` · <code>${esc(x.bp)}</code>` : ''}</div>`;
  if (x.src) h += `<details><summary class="note">Source (registry)</summary><div class="note mono" style="word-break:break-word">${esc(x.src)}</div></details>`;
  S.innerHTML = h;
  S.scrollTop = 0;
}

// ---------- graph drawing (layered, on demand) ----------
const BW = 236, BH = 42, GX = 18, GY = 64, PAD = 16;
function drawGraph(el, ids, opts){
  opts = opts || {};
  const set = new Set(ids);
  const E = [];
  for (const u of ids) for (const v of N[u].dp) if (set.has(v)) E.push([u, v]);
  const inn = new Map(ids.map(i => [i, []])), out = new Map(ids.map(i => [i, []]));
  for (const [u, v] of E){ out.get(u).push(v); inn.get(v).push(u); }
  // layers: fixed if given, else longest path from the top
  const L = new Map();
  if (opts.layer) ids.forEach(i => L.set(i, opts.layer.get(i)));
  else {
    const indeg = new Map(ids.map(i => [i, inn.get(i).length])); const q = ids.filter(i => indeg.get(i) === 0);
    ids.forEach(i => L.set(i, 0));
    const order = []; while (q.length){ const u = q.shift(); order.push(u); for (const v of out.get(u)){ L.set(v, Math.max(L.get(v), L.get(u) + 1)); indeg.set(v, indeg.get(v) - 1); if (indeg.get(v) === 0) q.push(v); } }
  }
  const nl = Math.max(0, ...ids.map(i => L.get(i))) + 1;
  let layers = Array.from({length: nl}, () => []);
  ids.forEach(i => layers[L.get(i)].push(i));
  layers.forEach(l => l.sort((a, b) => (N[a].n < N[b].n ? -1 : 1)));
  const pos = new Map();
  const setPos = () => layers.forEach(l => l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1))));
  setPos();
  for (let it = 0; it < 6; it++){
    const down = it % 2 === 0;
    const seq = down ? layers.slice(1) : layers.slice(0, -1).reverse();
    for (const l of seq){
      const bc = new Map(l.map(v => { const nb = down ? inn.get(v) : out.get(v); return [v, nb.length ? nb.reduce((s, w) => s + pos.get(w), 0) / nb.length : pos.get(v)]; }));
      l.sort((a, b) => bc.get(a) - bc.get(b)); l.forEach((v, k) => pos.set(v, k / Math.max(1, l.length - 1)));
    }
  }
  // wrap wide layers into rows
  const avail = Math.max(480, (el.clientWidth || 900) - 2 * PAD);
  const perRow = Math.max(4, Math.floor((avail + GX) / (BW + GX)));
  const rows = [];
  layers.forEach(l => { for (let k = 0; k < l.length; k += perRow) rows.push(l.slice(k, k + perRow)); if (!l.length) {} });
  const xy = new Map();
  const W = Math.max(...rows.map(r => r.length), 1) * (BW + GX) - GX + 2 * PAD;
  rows.forEach((r, ri) => { const rw = r.length * (BW + GX) - GX; const x0 = PAD + (W - 2 * PAD - rw) / 2; r.forEach((v, k) => xy.set(v, [x0 + k * (BW + GX), PAD + ri * (BH + GY)])); });
  const H = rows.length * (BH + GY) - GY + 2 * PAD + (opts.more ? 24 : 0);
  let s = `<svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" xmlns="http://www.w3.org/2000/svg">`;
  for (const [u, v] of E){
    const [x1, y1] = xy.get(u), [x2, y2] = xy.get(v);
    const ax = x1 + BW / 2, ay = y1 + BH, bx = x2 + BW / 2, by = y2;
    let d;
    if (by > ay) { const m = (by - ay) / 2; d = `M${ax},${ay} C${ax},${ay + m} ${bx},${by - m} ${bx},${by}`; }
    else { d = `M${ax},${ay} C${ax},${ay + 40} ${bx},${by - 40} ${bx},${by}`; }
    const tw = N[u].tw.includes(v) ? ' tw' : '';
    s += `<path class="e${tw}" data-u="${u}" data-v="${v}" d="${d}"/>`;
  }
  for (const v of ids){
    const x = N[v], [px, py] = xy.get(v);
    const cls = ['nd', x.o ? 'open' : 'sealed']; if (x.d) cls.push('door'); if (x.e && !x.d) cls.push('equiv'); if (opts.focus === v) cls.push('focus'); if (SEL === v) cls.push('sel');
    const ns = x.ns.replace(/^RH\./, '');
    s += `<g class="${cls.join(' ')}" data-i="${v}" transform="translate(${px},${py})"><title>${esc(x.n)}${x.o ? ' (open)' : ''}</title>
      <rect width="${BW}" height="${BH}" rx="7"/>${x.l ? `<rect class="livebar" x="0" y="0" width="5" height="${BH}" rx="2" style="stroke:none"/>` : ''}
      <text x="10" y="17">${esc(cut(short(x.n), 31))}</text><text class="ns" x="10" y="32">${esc(tail(ns, 36))}</text></g>`;
  }
  if (opts.more) s += `<g class="more"><text x="${PAD}" y="${H - 8}">${esc(opts.more)}</text></g>`;
  s += '</svg>';
  el.innerHTML = s;
  const svg = el.querySelector('svg');
  svg.addEventListener('mouseover', ev => { const g = ev.target.closest('.nd'); if (!g) return; const i = g.dataset.i; svg.querySelectorAll('path.e').forEach(p => p.classList.toggle('hi', p.dataset.u === i || p.dataset.v === i)); });
  svg.addEventListener('mouseleave', () => svg.querySelectorAll('path.e.hi').forEach(p => p.classList.remove('hi')));
}

// ---------- views ----------
const M = () => document.getElementById('main');
function legendHTML(){
  return `<div class="sec">Legend</div><div class="legend">
    <span><span class="sw open"></span>open (<code>sorry</code>)</span><span><span class="sw sealed"></span>sealed</span>
    <span><span class="sw door"></span>door (concludes RH / leaf / ζ ≠ 0)</span><span><span class="sw equiv"></span>≡ RH (an Iff)</span>
    <span><span class="sw live"></span>live (root reaches it)</span><span><span class="badge b-loose">loose</span> no route uses it</span>
    <span>— edge: “uses”, top uses bottom; dashed = via a vendored copy</span></div>`;
}
function vLegend(){
  M().innerHTML = `<h2>Legend and how to read this</h2>
  <p class="sub">Every box is a frozen statement (one <code>Theorems/Thm_*.lean</code>). An edge A → B means A's statement or proof
  uses B, following through solutions, vendored theorems and definitions to the next frozen statement.</p>${legendHTML()}
  <h3>Levels</h3><div class="prose"><p><b>0 · Live path</b>: the root <code>RH.riemann_hypothesis</code> and the chain down to the open inputs it still needs.</p>
  <p><b>1 · Routes</b>: every door (a statement concluding RH, the thesis RH, the leaf, or ζ s ≠ 0), grouped live / rests on open / sealed reduction, with its hypotheses; equivalences with RH listed apart.</p>
  <p><b>2 · A route</b>: click a door: its hypotheses are the missing inputs; below them the statements its proof uses, as a tree and a graph.</p>
  <p><b>Any statement</b>: click to see it in the side panel; double-click or “Neighbourhood graph” for its own view. Back/forward work.</p></div>
  <h3>Where the data comes from</h3><p class="note">Regenerate with <code>lake env lean scripts/routes.lean</code>, <code>lake env lean scripts/graph.lean</code>, then
  <code>/usr/bin/python3 scripts/viewer.py</code>. Open / sealed / live / door are read off the kernel environment; nothing here is typed by hand.</p>`;
}

function liveSpine(){
  // live statements on a path from the root to an open live statement
  const live = N.map((x, i) => i).filter(i => N[i].l);
  const liveSet = new Set(live);
  const toOpen = new Set();
  const memo = new Map();
  const reachesOpen = v => { if (memo.has(v)) return memo.get(v); memo.set(v, false); let r = N[v].o; for (const w of N[v].dp) if (liveSet.has(w) && reachesOpen(w)) r = true; memo.set(v, r); return r; };
  live.forEach(v => { if (reachesOpen(v)) toOpen.add(v); });
  // plus the doors / equivalences those statements apply directly (the reductions that consume the open inputs)
  const spine = new Set(toOpen);
  toOpen.forEach(v => N[v].dp.forEach(w => { if (N[w].d || N[w].e) spine.add(w); }));
  return {live, spine: [...spine]};
}
function vLive(){
  const {live, spine} = liveSpine();
  const openLive = live.filter(i => N[i].o);
  const showAll = parseHash().arg === 'all';
  const ids = showAll ? live : (spine.length ? spine : [ROOT]);
  const liveDoors = live.filter(i => N[i].d || N[i].e).sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  M().innerHTML = `<h2>Level 0 · The live proof path</h2>
    <p class="sub">What <code>RH.riemann_hypothesis</code> rests on today. ${openLive.length ? `The root reaches ${openLive.length} open statement${openLive.length>1?'s':''}; every <code>sorryAx</code> in FinalCheck comes from ${openLive.length>1?'them':'it'}.` : 'The root reaches no open statement.'}</p>
    <div class="kpi"><div><b>${live.length}</b>live statements</div><div><b>${openLive.length}</b>open on the live path</div><div><b>${liveDoors.length}</b>live doors</div><div><b>${D.counts.statements}</b>frozen statements</div></div>
    <h3>Open inputs</h3>${openLive.map(i => `<div class="card"><div class="title">${chip(i, {full: true})}</div><div class="meta">${badges(N[i])}</div>${stmtPre(N[i])}</div>`).join('') || '<p class="note">None: the root is closed.</p>'}
    <h3>The chain</h3>
    <div class="gtools"><a class="btn ${showAll ? '' : 'on'}" href="#/live">Root → open inputs (${spine.length})</a><a class="btn ${showAll ? 'on' : ''}" href="#/live/all">All live statements (${live.length})</a><span>Click a box for details; double-click to open it.</span></div>
    <div class="gbox" id="g"></div>
    <h3>Doors on the live path</h3><div>${liveDoors.map(i => chip(i)).join('')}</div>`;
  drawGraph(document.getElementById('g'), ids, {focus: ROOT});
}

function doorGroups(){
  const doors = N.map((x, i) => i).filter(i => N[i].d);
  const equivs = N.map((x, i) => i).filter(i => N[i].e && !N[i].d);
  const restsOpen = i => N[i].o || N[i].ro.some(j => j !== i);
  const live = doors.filter(i => N[i].l), rest = doors.filter(i => !N[i].l);
  const open = rest.filter(restsOpen), sealed = rest.filter(i => !restsOpen(i));
  const byN = (a, b) => (N[a].n < N[b].n ? -1 : 1);
  return {live: live.sort(byN), open: open.sort(byN), sealed: sealed.sort(byN), equivs: equivs.sort(byN)};
}
function routeCard(i){
  const x = N[i];
  const ro = x.ro.filter(j => j !== i);
  return `<div class="card"><div class="title"><a href="${viewHash('door', x.n)}">${esc(x.n)}</a></div>
    <div class="meta">${badges(x)} uses ${USES[i].length} frozen statement${USES[i].length === 1 ? '' : 's'}${ro.length ? ' · rests on open ' + ro.map(j => chip(j)).join('') : ''}</div>
    ${stmtPre(x, 8)}</div>`;
}
function vRoutes(){
  const g = doorGroups();
  const proofs = [...g.live, ...g.open, ...g.sealed].filter(i => !N[i].o && !N[i].h.length && !N[i].ro.length);
  M().innerHTML = `<h2>Level 1 · Every route to RH</h2>
    <p class="sub">A door concludes <code>RiemannHypothesis</code>, the thesis RH, the leaf, or <code>ζ s ≠ 0</code>. When a door is sealed, its explicit hypotheses are exactly what that route still needs. Click a door to open it.</p>
    ${proofs.length ? `<div class="card" style="border-color:var(--open)"><b>Sealed doors with no hypotheses and no open input:</b> ${proofs.map(i => chip(i)).join('')}</div>` : ''}
    <div class="kpi"><div><b>${g.live.length}</b>live</div><div><b>${g.open.length}</b>rest on open</div><div><b>${g.sealed.length}</b>sealed reductions</div><div><b>${g.equivs.length}</b>equivalences</div></div>
    <h3>Live (${g.live.length}) — the root reaches these</h3>${g.live.map(routeCard).join('')}
    <h3>Open or resting on open (${g.open.length})</h3>${g.open.map(routeCard).join('') || '<p class="note">None.</p>'}
    <h3>Sealed reductions (${g.sealed.length}) — proof closed; the hypotheses are the gap</h3>${g.sealed.map(routeCard).join('')}
    <h3>Equivalences with RH (${g.equivs.length})</h3>${g.equivs.map(i => `<div class="card"><div class="title">${chip(i, {full: true})}</div><div class="meta">${badges(N[i])}</div><div class="goal"><pre>${esc(N[i].c)}</pre></div></div>`).join('')}`;
}

function treeHTML(i, depth, seen, budget){
  const x = N[i];
  const kids = x.dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const again = seen.has(i);
  seen.add(i);
  let h = `<li><span class="tog" data-t="${i}">${kids.length && !again ? (depth > 0 ? '▾' : '▸') : '·'}</span>${chip(i)}`;
  if (again && kids.length) h += ` <span class="seen">(shown above)</span>`;
  if (kids.length && !again){
    if (depth > 0 && budget.n > 0){ budget.n -= kids.length; h += '<ul>' + kids.map(k => treeHTML(k, depth - 1, seen, budget)).join('') + '</ul>'; }
    else h += `<ul data-lazy="${i}" hidden></ul>`;
  }
  return h + '</li>';
}
function wireTree(el){
  el.addEventListener('click', ev => {
    const t = ev.target.closest('.tog'); if (!t) return;
    ev.stopPropagation();
    const li = t.parentElement; const ul = li.querySelector(':scope > ul'); if (!ul) return;
    if (ul.dataset.lazy){ const i = +ul.dataset.lazy; delete ul.dataset.lazy; const kids = N[i].dp.slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1); ul.innerHTML = kids.map(k => treeHTML(k, 0, new Set(), {n: 0})).join(''); }
    ul.hidden = !ul.hidden; t.textContent = ul.hidden ? '▸' : '▾';
  }, true);
}
function neighbourhood(i, depth, cap, dir){
  const seen = new Map([[i, 0]]); const q = [i];
  while (q.length){
    const v = q.shift(); const d = seen.get(v); if (d >= depth) continue;
    const nb = dir === 'up' ? RD[v] : N[v].dp;
    for (const w of nb) if (!seen.has(w)){ if (seen.size >= cap) return {ids: [...seen.keys()], capped: true}; seen.set(w, d + 1); q.push(w); }
  }
  return {ids: [...seen.keys()], capped: false};
}
function vDoor(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  const ro = x.ro.filter(j => j !== i);
  let depth = +(sessionStorage.getItem('depth') || 2);
  const inst = h => /^\(inst|^\[/.test(h);
  const uses = USES[i].slice().sort((a, b) => N[a].n < N[b].n ? -1 : 1);
  const usesNs = {};
  uses.forEach(j => (usesNs[N[j].ns] = usesNs[N[j].ns] || []).push(j));
  M().innerHTML = `<div class="note"><a href="#/routes">Routes</a> ›</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${badges(x)} <span class="note">${esc(x.m)}</span></div>
    <p class="sub" style="margin-top:8px">${x.o ? 'This door is itself open: its proof uses <code>sorry</code>.' : ro.length ? 'Sealed, but its proof reaches open statements: ' + ro.map(j => chip(j)).join('') : x.h.length ? 'Sealed: its proof is closed, so these hypotheses are exactly what this route still needs.' : 'Sealed with no hypotheses.'}</p>
    <h3>Missing inputs (${x.h.length})</h3>
    <div class="inputs">${x.h.map(h => `<div class="input${inst(h) ? ' inst' : ''}"><div class="k">hypothesis</div><pre>${esc(h)}</pre></div>`).join('') || '<p class="note">None.</p>'}</div>
    <div class="goal" style="margin-top:10px"><pre>⊢ ${esc(x.c)}</pre></div>
    ${x.en ? `<p class="prose" style="margin-top:12px">${prose(x.en)} <span class="note">(nodes.yaml)</span></p>` : ''}
    <h3>What its proof uses</h3>
    <div><div><div class="note" style="margin-bottom:4px">Direct-use tree (click ▸ to expand)</div><div class="tree card" id="tree"><ul>${treeHTML(i, 2, new Set(), {n: 200})}</ul></div></div>
    <div><div class="note" style="margin-bottom:4px">Everything it reaches (${uses.length}), by namespace</div><div class="card">${Object.keys(usesNs).sort().map(k => `<details><summary><code>${esc(k)}</code> <span class="note">${usesNs[k].length}</span></summary>${usesNs[k].map(j => chip(j, {label: short(N[j].n)})).join('')}</details>`).join('') || '<span class="note">No frozen statements.</span>'}</div></div></div>
    <h3>Focused graph</h3>
    <div class="gtools">Depth: ${[1, 2, 3, 99].map(d => `<button class="btn ${d === depth ? 'on' : ''}" data-depth="${d}">${d === 99 ? 'all' : d}</button>`).join('')}<span id="gnote"></span></div>
    <div class="gbox" id="g"></div>`;
  wireTree(document.getElementById('tree'));
  const draw = () => {
    const {ids, capped} = neighbourhood(i, depth, 150, 'down');
    drawGraph(document.getElementById('g'), ids, {focus: i, more: capped ? 'Capped at 150 statements: lower the depth or open a box.' : ''});
    document.getElementById('gnote').textContent = `${ids.length} statements`;
  };
  M().querySelectorAll('[data-depth]').forEach(b => b.onclick = () => { depth = +b.dataset.depth; try { sessionStorage.setItem('depth', depth); } catch (e) {} M().querySelectorAll('[data-depth]').forEach(c => c.classList.toggle('on', +c.dataset.depth === depth)); draw(); });
  draw();
  if (SEL === null){ SEL = i; renderSide(); }
}
function vNode(name){
  const i = BY.get(name);
  if (i === undefined) return vMissing(name);
  const x = N[i];
  const up = RD[i].slice(0, 40), down = x.dp;
  const ids = [...new Set([i, ...up, ...down])];
  const layer = new Map(); ids.forEach(v => layer.set(v, 1)); up.forEach(v => layer.set(v, 0)); down.forEach(v => layer.set(v, 2)); layer.set(i, 1);
  // a statement that is both a dependent and a dependency cannot happen in a DAG; keep the focus alone in the middle
  M().innerHTML = `<div class="note"><a href="#/ns/${enc(x.ns)}">${esc(x.ns)}</a> ›</div><h2 class="mono" style="font-size:17px;word-break:break-all">${esc(x.n)}</h2>
    <div>${badges(x)}</div>
    <h3>Neighbourhood</h3><div class="gtools">Top: statements that use it (${RD[i].length}${RD[i].length > 40 ? ', first 40 shown' : ''}). Middle: this statement. Bottom: what it uses (${down.length}).</div>
    <div class="gbox" id="g"></div>
    <h3>Statement</h3><div class="card">${stmtPre(x)}</div>
    ${x.ub.length ? `<h3>Routes that use it (${x.ub.length})</h3><div>${x.ub.map(j => chip(j)).join('')}</div>` : `<p class="note">${x.d || x.e ? '' : 'No route uses this statement (loose).'}</p>`}`;
  drawGraph(document.getElementById('g'), ids, {layer, focus: i});
  if (SEL === null){ SEL = i; renderSide(); }
}
function vMissing(name){ M().innerHTML = `<h2>Not found</h2><p class="sub">No frozen statement named <code>${esc(name)}</code> in this build.</p>`; }

const top2 = n => n.startsWith('RH.') ? n.split('.').slice(0, 2).join('.') : n.split('.')[0];
function nsStats(ids){
  let st = 0, dr = 0, used = 0, loose = 0, op = 0;
  ids.forEach(i => { const x = N[i]; st++; if (x.d || x.e) dr++; else if (x.ub.length) used++; else loose++; if (x.o) op++; });
  return {st, dr, used, loose, op};
}
function vNs(arg){
  const groups = {};
  N.forEach((x, i) => (groups[top2(x.ns || x.n)] = groups[top2(x.ns || x.n)] || []).push(i));
  if (arg){
    const ids = N.map((x, i) => i).filter(i => N[i].ns === arg || N[i].ns.startsWith(arg + '.'));
    const sub = {};
    ids.forEach(i => (sub[N[i].ns] = sub[N[i].ns] || []).push(i));
    const s = nsStats(ids);
    M().innerHTML = `<div class="note"><a href="#/ns">Namespaces</a> ›</div><h2 class="mono" style="font-size:17px">${esc(arg)}</h2>
      <div class="kpi"><div><b>${s.st}</b>statements</div><div><b>${s.dr}</b>doors / ≡</div><div><b>${s.used}</b>used by a route</div><div><b>${s.loose}</b>loose</div><div><b>${s.op}</b>open</div></div>
      ${Object.keys(sub).sort().map(k => { const t = nsStats(sub[k]); return `<div class="card"><div class="title">${esc(k)}</div><div class="meta">${t.st} statements · ${t.dr} doors · ${t.used} used · ${t.loose} loose${t.op ? ` · ${t.op} open` : ''}</div>
        ${sub[k].sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(j => chip(j, {label: short(N[j].n)}) + (isLoose(N[j]) ? '<span class="badge b-loose">loose</span>' : '')).join('')}</div>`; }).join('')}
      ${ids.length <= 60 ? '<h3>Graph</h3><div class="gbox" id="g"></div>' : `<p class="note">${ids.length} statements: graph not drawn; open a statement for its neighbourhood.</p>`}`;
    if (ids.length <= 60) drawGraph(document.getElementById('g'), ids, {});
    return;
  }
  const keys = Object.keys(groups).map(k => [k, nsStats(groups[k])]).sort((a, b) => b[1].st - a[1].st);
  M().innerHTML = `<h2>Namespaces</h2><p class="sub">Statements grouped by namespace. “Used” counts non-door statements some route's proof reaches; “loose” are the ones no route uses (ROUTES.md §4). Click a row.</p>
    <div class="card" style="padding:4px 6px;overflow-x:auto"><table><thead><tr><th>namespace</th><th class="num">statements</th><th class="num">doors / ≡</th><th class="num">used</th><th class="num">loose</th><th class="num">open</th></tr></thead><tbody>
    ${keys.map(([k, s]) => `<tr class="ns-top" onclick="go('ns','${esc(k)}')"><td><code>${esc(k)}</code></td><td class="num">${s.st}</td><td class="num">${s.dr}</td><td class="num">${s.used}</td><td class="num">${s.loose || ''}</td><td class="num" style="color:var(--open)">${s.op || ''}</td></tr>`).join('')}
    </tbody></table></div>`;
}
function vLoose(){
  const ids = N.map((x, i) => i).filter(i => isLoose(N[i]));
  const g = {};
  ids.forEach(i => (g[top2(N[i].ns || N[i].n)] = g[top2(N[i].ns || N[i].n)] || []).push(i));
  const keys = Object.keys(g).sort((a, b) => g[b].length - g[a].length);
  M().innerHTML = `<h2>Loose statements</h2><p class="sub">${ids.length} non-door statements that no route's proof reaches: to be wired into a route or explained (ROUTES.md §4).</p>
    ${keys.map(k => `<details class="card"><summary><code>${esc(k)}</code> <span class="note">${g[k].length}</span></summary><div style="margin-top:6px">${g[k].sort((a, b) => N[a].n < N[b].n ? -1 : 1).map(j => chip(j, {label: N[j].n.replace(k + '.', '')})).join('')}</div></details>`).join('')}`;
}
function vSearch(q){
  qEl.value = q;
  const ql = q.toLowerCase();
  const hits = N.map((x, i) => i).filter(i => N[i].n.toLowerCase().includes(ql));
  hits.sort((a, b) => { const sa = short(N[a].n).toLowerCase().startsWith(ql) ? 0 : 1, sb = short(N[b].n).toLowerCase().startsWith(ql) ? 0 : 1; return sa - sb || (N[a].n < N[b].n ? -1 : 1); });
  M().innerHTML = `<h2>Search: <code>${esc(q)}</code></h2><p class="sub">${hits.length} statement${hits.length === 1 ? '' : 's'} whose name contains it${hits.length > 300 ? ' (first 300 shown)' : ''}.</p>
    ${hits.slice(0, 300).map(i => `<div class="card" style="padding:8px 12px"><div>${chip(i, {full: true})} ${badges(N[i])}</div><div class="note mono" style="margin-top:2px">⊢ ${esc(cut(N[i].c, 200))}</div></div>`).join('')}`;
}

function render(){
  const {view, arg, sel} = parseHash();
  const ns = sel !== null ? BY.get(sel) : undefined;
  SEL = ns === undefined ? null : ns;
  document.querySelectorAll('#nav a').forEach(a => a.classList.toggle('on', a.dataset.v === view || (view === 'door' && a.dataset.v === 'routes')));
  if (view !== 'search') qEl.value = '';
  const sy = window.scrollY, same = render.last === view + '/' + arg;
  render.last = view + '/' + arg;
  if (!same || !sel){
    ({live: vLive, routes: vRoutes, door: () => vDoor(arg), node: () => vNode(arg), ns: () => vNs(arg), loose: vLoose, search: () => vSearch(arg), legend: vLegend}[view] || vLive)();
    if (!same) window.scrollTo(0, 0);
  } else {
    // same view, new selection: just refresh highlights
    document.querySelectorAll('#main .nd').forEach(g => g.classList.toggle('sel', +g.dataset.i === SEL));
    document.querySelectorAll('#main .chip[data-i]').forEach(c => c.classList.toggle('sel', +c.dataset.i === SEL));
    window.scrollTo(0, sy);
  }
  renderSide();
  if (SEL !== null && window.innerWidth <= 1000 && same) document.getElementById('side').scrollIntoView({behavior: 'smooth'});
}
render();
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
