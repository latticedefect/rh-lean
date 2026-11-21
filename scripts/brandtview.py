#!/usr/bin/env python3
"""scripts/brandtview.py — write dag/viewer/brandt.html, which Brandt levels can map into which.

A map from level q to level q′ that commutes with T₂ and with the Fricke involution (the shape of the sealed map23_67) can only
exist if every T₂-block of q, with its Fricke sign, occurs in q′: the characteristic polynomial of T₂ on each Fricke sector of q
divides the one of q′. This script computes those polynomials exactly (integers, Faddeev–LeVerrier over ℚ) from the level data
`c<q> : BrandtCert n` in Definitions/Def_RH_Tower_FillM8.lean, decides every pair by exact polynomial division, splits each
polynomial into blocks (exact factors of degree ≤ 4 found from the numerical roots and checked by exact division; what is left
stays one block), and reads the joins recorded in LIVE_PROOF.md for comparison. Statuses come from dag/routes.jsonl.
The 167·N levels' spectra on the page are float64 in the browser. No library. Run from the repo root with /usr/bin/python3."""
import itertools, json, math, os, re, sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cuspview import levels, SRC  # noqa: E402  (the same parse and integer re-checks as the cusp page)

NAMED = ['RH.FillM8.Map23.map23_67', 'RH.FillM8.Map23.emb_isom', 'RH.FillM8.Map23.emb_comm', 'RH.FillM8.Map23.emb_basis',
         'RH.FillM8.Map23.fricke67', 'RH.FillM8.chain_photon_sq', 'RH.FillM8.tower_levels',
         'RH.FillM8.Deg501.map167_501', 'RH.FillM8.Deg501.map167_835', 'RH.FillM8.Deg501.hecke501', 'RH.FillM8.Deg501.hecke835',
         'RH.FillM8.Deg501.fr501', 'RH.FillM8.Deg501.fr835', 'RH.FillM8.Deg501.fib501', 'RH.FillM8.Deg501.fib835',
         'RH.FillM8.Deg501.pull_hecke', 'RH.FillM8.Deg501.pull_fricke', 'RH.FillM8.Deg501.pull_photon']


# ---------- exact polynomials (integer coefficient lists, leading coefficient first) ----------
def charpoly(M):
    n = len(M)
    if n == 0:
        return [1]
    A = [[Fraction(x) for x in r] for r in M]
    c, Mk = [Fraction(1)], [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = [[sum(A[i][l] * Mk[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(sum(A[i][l] * Mk[l][i] for l in range(n)) for i in range(n)) / k)
    assert all(x.denominator == 1 for x in c)
    return [int(x) for x in c]


def pdiv(p, d):
    """Exact division of monic integer polynomials; returns the quotient or None."""
    p, q = list(p), []
    while len(p) >= len(d):
        c = p[0]
        q.append(c)
        for i in range(len(d)):
            p[i] -= c * d[i]
        p.pop(0)
    return q if all(x == 0 for x in p) else None


def from_roots(rs):
    c = [1.0]
    for r in rs:
        c = [a - r * b for a, b in zip(c + [0.0], [0.0] + c)]
    return c


# ---------- Fricke sectors and numerical roots ----------
def jacobi(A):
    n, a = len(A), [r[:] for r in A]
    for _ in range(100):
        if sum(a[i][j] ** 2 for i in range(n) for j in range(i + 1, n)) < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-300:
                    continue
                th = (a[q][q] - a[p][p]) / (2 * a[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1)); c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    akp, akq = a[k][p], a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = a[p][k], a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk
    return [a[i][i] for i in range(n)]


def sectors(L):
    """For each Fricke sign: the integer matrix of T₂ on the sector basis e_i ± e_fr(i), and its eigenvalues (from the
    mass-symmetrised matrix, which is similar)."""
    n, B, fr, m = L['n'], L['B'], L['fr'], L['m']
    orb, seen = [], set()
    for i in range(n):
        if i not in seen:
            j = fr[i]; seen |= {i, j}; orb.append((i, j))
    act = lambda v: [sum(B[i][k] * v[i] for i in range(n)) for k in range(n)]   # v ↦ vB, which preserves each sector
    sm = [math.sqrt(x) for x in m]
    S = [[sm[i] * B[i][j] / sm[j] for j in range(n)] for i in range(n)]
    out = {}
    for sg in (1, -1):
        reps = [o for o in orb if o[0] != o[1] or sg == 1]
        basis = []
        for (i, j) in reps:
            v = [0] * n
            if i == j:
                v[i] = 1
            else:
                v[i], v[j] = 1, sg
            basis.append(v)
        M = [[act(v)[i] for (i, _) in reps] for v in basis]
        Q = [[x / math.sqrt(sum(y * y for y in v)) for x in v] for v in basis]
        k = len(Q)
        Ssec = [[sum(Q[a][i] * S[i][j] * Q[b][j] for i in range(n) if Q[a][i] for j in range(n) if Q[b][j]) for b in range(k)] for a in range(k)]
        out[sg] = {'poly': charpoly(M), 'roots': sorted(jacobi(Ssec), reverse=True) if k else []}
    return out


def blocks_of(poly, roots):
    """Split poly into exact factors of degree ≤ 4 guided by the roots; the rest stays one block."""
    rem, rs, out = list(poly), list(roots), []
    found = True
    while found and len(rem) > 1:
        found = False
        for k in range(1, min(4, len(rs)) + 1):
            for comb in itertools.combinations(range(len(rs)), k):
                c = from_roots([rs[i] for i in comb])
                ci = [round(x) for x in c]
                if any(abs(x - y) > 1e-6 for x, y in zip(c, ci)):
                    continue
                q = pdiv(rem, ci)
                if q is not None:
                    out.append({'c': ci, 'r': sorted([rs[i] for i in comb], reverse=True)})
                    rem = q
                    rs = [r for i, r in enumerate(rs) if i not in comb]
                    found = True
                    break
            if found:
                break
    if len(rem) > 1:
        out.append({'c': rem, 'r': rs, 'rest': True})
    return out


def composite():
    with open(P(*SRC.split('/')), encoding='utf-8') as f:
        txt = f.read()
    out = []
    for q in (501, 835):
        m = re.search(rf'def c{q} : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[([^\]]*)\],\s*!\[([^\]]*)\]⟩', txt, re.S)
        d = re.search(rf'def deg{q} : Fin \d+ → Fin 15 := !\[([^\]]*)\]', txt)
        if not m:
            continue
        n = int(m.group(1)); rows = json.loads(m.group(2))
        B = [[(rows[i][j] if i < len(rows) and j < len(rows[i]) else 0) for j in range(n)] for i in range(n)]
        mass = [int(x) for x in m.group(3).split(',')]
        ok = all(sum(r) == 3 for r in B) and all(mass[i] * B[i][j] == mass[j] * B[j][i] for i in range(n) for j in range(n))
        out.append({'q': q, 'n': n, 'B': B, 'm': mass, 'deg': [int(x) for x in d.group(1).split(',')] if d else [], 'ok': ok})
    return out


def recorded():
    """The joins LIVE_PROOF.md records for the 58 levels: the original line, and a later correction if there is one."""
    out = None
    try:
        with open(P('LIVE_PROOF.md'), encoding='utf-8') as f:
            lines = f.read().split('\n')
    except OSError:
        return None
    for k, line in enumerate(lines, 1):
        if out is None and 'join;' in line and '23 → 67' in line:
            out = {'line': k, 'joins': [[int(a), int(b)] for a, b in re.findall(r'`(\d+) → (\d+)`', line)]}
        if out is not None and line.startswith('### ') and 'Brandt joins, recomputed' in line:
            body = ' '.join(lines[k:k + 6])
            m = re.search(r'besides level 13 are (.*?), not only', body)
            if m:
                out['corr'] = {'line': k, 'joins': [[int(a), int(b)] for a, b in re.findall(r'`(\d+) → (\d+)`', m.group(1))]}
    return out


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    L, bad, primes = levels()
    lev = []
    for x in L:
        s = sectors(x)
        lev.append({'q': x['q'], 'n': x['n'], 'fixed': sum(1 for i in range(x['n']) if x['fr'][i] == i), 'sec': {str(sg): {'poly': s[sg]['poly'], 'blocks': blocks_of(s[sg]['poly'], s[sg]['roots'])} for sg in (1, -1)}})
    # every ordered pair q < q′: exact divisibility in both sectors, and which blocks of q are missing at q′
    joins, near = [], {}
    for a in lev:
        for b in lev:
            if a['q'] >= b['q']:
                continue
            ok = all(pdiv(b['sec'][sg]['poly'], a['sec'][sg]['poly']) is not None for sg in ('1', '-1'))
            if ok:
                joins.append([a['q'], b['q']])
            miss, have = [], 0
            for sg in ('1', '-1'):
                rem = b['sec'][sg]['poly']
                for k, blk in enumerate(a['sec'][sg]['blocks']):
                    q = pdiv(rem, blk['c'])
                    if q is None:
                        miss.append([int(sg), k])
                    else:
                        rem = q; have += len(blk['c']) - 1
            near[f"{a['q']}-{b['q']}"] = [have, miss]
    # blocks that occur at more than one level
    occ = {}
    for x in lev:
        for sg in ('1', '-1'):
            for blk in x['sec'][sg]['blocks']:
                if blk.get('rest'):
                    continue
                key = (int(sg), tuple(blk['c']))
                occ.setdefault(key, {'s': int(sg), 'c': list(blk['c']), 'r': blk['r'], 'at': []})['at'].append(x['q'])
    shared = sorted([v for v in occ.values() if len(set(v['at'])) > 1 and v['c'] != [1, -3]], key=lambda v: (len(v['c']), -len(v['at']), v['c']))
    nodes = {n: (None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open']}) for n in NAMED}
    rec = recorded()
    data = {'src': SRC, 'levels': lev, 'joins': joins, 'near': near, 'shared': shared, 'composite': composite(),
            'c167': next(({'B': x['B'], 'm': x['m']} for x in L if x['q'] == 167), None), 'recorded': rec, 'nodes': nodes}
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'brandt.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    nontriv = [j for j in joins if j[0] != 13]
    extra = [j for j in nontriv if rec and j not in rec['joins']]
    print(f'brandtview: {len(lev)} levels, {len(joins)} joins ({len(nontriv)} not from level 13: {nontriv}); recorded in LIVE_PROOF.md '
          f'line {rec["line"] if rec else "?"}: {rec["joins"] if rec else "?"}; computed but not recorded: {extra}; '
          f'{len(shared)} shared blocks; composite levels {[c["q"] for c in data["composite"]]}; wrote dag/viewer/brandt.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Brandt tower joins</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --even:#2a78d6; --odd:#e87ba4; --odd-ink:#b0406b; --lean:#1d1f23; --spec:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --even:#3987e5; --odd:#d55181; --odd-ink:#ee8db0; --lean:#e6e7e9; --spec:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --even:#3987e5; --odd:#d55181; --odd-ink:#ee8db0; --lean:#e6e7e9; --spec:#3987e5;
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
main{max-width:1200px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:880px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.math{font-family:var(--serif);font-size:15.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.ax text{fill:var(--muted);font-size:10.5px;font-family:var(--sans)}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.sw{display:inline-block;width:18px;height:3px;border-radius:2px;margin-right:6px;vertical-align:3px}
.callout{border-left:3px solid var(--live);background:var(--live-bg);padding:10px 14px;border-radius:0 10px 10px 0;margin:12px 0 0;font-size:14px}
.callout .mono{font-size:12px}
table{border-collapse:collapse;width:100%;font-size:13.5px}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--muted);font-weight:600;font-size:12.5px}
.chip{display:inline-block;font:12px var(--mono);padding:1px 7px;border:1px solid var(--line);border-radius:999px;margin:1px 3px 1px 0}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
@media (max-width:900px){.grid2{grid-template-columns:1fr}}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Brandt tower joins</h1>
  <nav class="sec"><a href="#arcs-s">The joins</a><a href="#grid-s">Every pair</a><a href="#shared-s">Shared blocks</a><a href="#n-s">The 167·N tower</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="arcs-s">
  <h2>Which prime levels can map into which</h2>
  <p class="lede" id="lede"></p>
  <div class="chart"><h4>Joins between the prime levels, and the 167·N tower</h4>
    <div class="cap">arcs above: prime level q into q′ where every T₂-block of q, with its Fricke sign, divides q′'s; arcs below: 167 into the Eichler levels 167·3 and 167·5</div>
    <div id="arcs"></div>
    <div class="legend"><span><i class="sw" style="background:var(--lean);height:3px"></i>a map built in Lean</span><span><i class="sw" style="background:var(--spec)"></i>the block condition holds; no map in Lean yet</span><span>level 13 (photon only) maps into every level: not drawn</span></div>
  </div>
  <div class="callout" id="callout"></div>
</section>

<section id="grid-s">
  <h2>Every pair, and how close it comes</h2>
  <p class="lede">Row q, column q′ &gt; q. A filled square is a join. Otherwise the shade is the share of q's T₂-polynomial
  (by degree, both Fricke sectors) that divides q′'s: how much of q already sits inside q′. Hover for what is missing.</p>
  <div class="chart"><div id="grid"></div></div>
</section>

<section id="shared-s">
  <h2>The blocks that recur</h2>
  <p class="lede">Each level's T₂ splits, sector by sector, into blocks: exact factors over ℚ. A join needs every block of q at q′.
  These are the blocks that occur at more than one level (the photon x − 3 is at all of them and is left out).</p>
  <div class="card" style="overflow-x:auto"><table id="shared"></table></div>
</section>

<section id="n-s">
  <h2>The 167·N tower: going up through Eichler levels instead</h2>
  <p class="lede" id="n-lede"></p>
  <div class="chart"><h4>T₂ eigenvalues at 167, 167·3 and 167·5</h4><div class="cap">one row per level; a ring marks each eigenvalue of 167 found again above, the count is how many times</div><div id="nstrip"></div></div>
  <div class="note" id="n-note"></div>
</section>

<footer id="foot"></footer>
</main>
<div id="tip"></div>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'index.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(n){ const x = NODE(n); if (!x) return '<span class="badge b-missing">not in Lean data</span>';
  let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>'; return s; }
const ref = n => `<a class="mono" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else tip.style.display = 'none'; });

// ---------- block labels ----------
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹';
const sup = k => String(k).split('').map(d => SUP[+d]).join('');
function polyStr(c){ const d = c.length - 1; let s = '';
  c.forEach((a, i) => { const e = d - i; if (a === 0) return; const sg = a < 0 ? ' − ' : (s ? ' + ' : ''); const m = Math.abs(a);
    const coef = (m === 1 && e > 0) ? '' : String(m); s += sg + coef + (e > 1 ? 'x' + sup(e) : e === 1 ? 'x' : ''); });
  return s || '0'; }
function blockName(b){ const d = b.c.length - 1;
  if (d === 1) return `λ = ${-b.c[1]}`;
  if (d === 2){ const [, a, c] = b.c, disc = a * a - 4 * c; return `${polyStr(b.c)}  (λ = (${-a} ± √${disc})/2)`; }
  return polyStr(b.c); }
const sgn = s => s > 0 ? '<span style="color:var(--even)">Fricke-even</span>' : '<span style="color:var(--odd-ink)">Fricke-odd</span>';
const LEV = Object.fromEntries(D.levels.map(l => [l.q, l]));
const isJoin = (a, b) => D.joins.some(j => j[0] === a && j[1] === b);
const LEANMAPS = {'23-67': 'RH.FillM8.Map23.map23_67'};

// ---------- arcs ----------
function renderArcs(){
  const box = $('arcs'), W = Math.max(320, box.clientWidth), qs = D.levels.map(l => l.q), extra = D.composite.map(c => c.q);
  const m = {l: 14, r: 22}, gap = (W - m.l - m.r) / (qs.length + 1 + 2.5 * extra.length);
  const X = q => { const i = qs.indexOf(q); return i >= 0 ? m.l + gap * (i + 0.5) : m.l + gap * (qs.length + 1 + 2.5 * extra.indexOf(q)); };
  const ys = 150, H = 270;
  let s = `<svg viewBox="0 0 ${W} ${H}">`;
  s += `<line x1="${X(qs[0])}" x2="${X(qs[qs.length - 1])}" y1="${ys}" y2="${ys}" style="stroke:var(--line);stroke-width:1.5"/>`;
  const nontriv = D.joins.filter(j => j[0] !== 13);
  nontriv.forEach(([a, b], k) => { const x1 = X(a), x2 = X(b), r = (x2 - x1) / 2, lean = LEANMAPS[a + '-' + b];
    const t = `<b>${a} → ${b}</b><br>every T₂-block of ${a}, with its Fricke sign, divides ${b}'s (exact)<br>${lean ? 'built in Lean: ' + esc(short(lean)) : 'no map built in Lean'}`;
    s += `<path data-tip="${esc(t)}" d="M${x1},${ys} A${r},${Math.min(r, ys - 20)} 0 0 1 ${x2},${ys}" style="fill:none;stroke:${lean ? 'var(--lean)' : 'var(--spec)'};stroke-width:${lean ? 3 : 2.2}"/>`;
    s += `<text x="${(x1 + x2) / 2}" y="${ys - Math.min(r, ys - 20) - 6 - (k % 2) * 13}" text-anchor="middle" class="lbl" style="font-size:11px">${a} → ${b}</text>`; });
  for (const c of D.composite){ const x1 = X(167), x2 = X(c.q), r = (x2 - x1) / 2, lean = c.q === 501 ? 'RH.FillM8.Deg501.map167_501' : 'RH.FillM8.Deg501.map167_835';
    s += `<path data-tip="${esc(`<b>167 → 167·${c.q / 167}</b><br>the degeneracy pullback; built in Lean: ${short(lean)} (a certificate of the integer data)`)}" d="M${x1},${ys} A${r},${Math.min(r, H - ys - 40)} 0 0 0 ${x2},${ys}" style="fill:none;stroke:var(--lean);stroke-width:3"/>`; }
  qs.forEach((q, i) => { const x = X(q), inJ = nontriv.some(j => j.includes(q)) || q === 167;
    s += `<circle data-tip="${esc(`<b>level ${q}</b>: ${LEV[q].n} classes`)}" cx="${x}" cy="${ys}" r="${inJ ? 4.5 : 3}" style="fill:${inJ ? 'var(--ink)' : 'var(--muted)'}"/>`;
    if (inJ || i % 4 === 0) s += `<text x="${x}" y="${ys + 16}" text-anchor="middle" class="ax" style="font-size:10px;fill:var(--muted)">${q}</text>`; });
  for (const c of D.composite){ const x = X(c.q); s += `<rect x="${x - 5}" y="${ys - 5}" width="10" height="10" style="fill:var(--ink)"/><text x="${x}" y="${ys + 18}" text-anchor="middle" class="lbl" style="font-size:10.5px">167·${c.q / 167}</text>`; }
  box.innerHTML = s + '</svg>';
}

// ---------- the grid ----------
function renderGrid(){
  const box = $('grid'), qs = D.levels.map(l => l.q), n = qs.length, W = Math.max(320, box.clientWidth), lab = 30, cell = Math.max(5, Math.floor((W - lab - 6) / n)), H = lab + cell * n + 4;
  let s = `<svg viewBox="0 0 ${W} ${H}">`;
  qs.forEach((q, i) => { if (i % 4 === 0) { s += `<text x="${lab - 4}" y="${lab + i * cell + cell * 0.8}" text-anchor="end" class="ax">${q}</text>`; s += `<text x="${lab + i * cell + cell / 2}" y="${lab - 6}" text-anchor="middle" class="ax">${q}</text>`; } });
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++){
    const a = qs[i], b = qs[j], [have, miss] = D.near[a + '-' + b], tot = LEV[a].n, join = isJoin(a, b), share = tot ? have / tot : 0;
    const missTxt = miss.slice(0, 6).map(([sg, k]) => `${blockName(LEV[a].sec[sg].blocks[k])} (${sg > 0 ? 'even' : 'odd'})`).join('<br>');
    const t = `<b>${a} → ${b}</b>: ${join ? 'joins' : `does not join; ${have} of ${tot} dimensions of ${a} divide ${b}`}${miss.length ? '<br>missing at ' + b + ':<br>' + missTxt + (miss.length > 6 ? '<br>…' : '') : ''}`;
    const fill = join ? (a === 13 ? 'var(--muted)' : 'var(--spec)') : `rgba(127,127,127,${(0.06 + 0.55 * share).toFixed(3)})`;
    s += `<rect data-tip="${esc(t)}" x="${lab + j * cell}" y="${lab + i * cell}" width="${cell - 1}" height="${cell - 1}" style="fill:${fill}"/>`; }
  box.innerHTML = s + '</svg>';
}

// ---------- shared blocks ----------
function renderShared(){
  $('shared').innerHTML = `<thead><tr><th>block (exact factor of T₂'s polynomial)</th><th>sector</th><th>levels where it occurs</th></tr></thead><tbody>` +
    D.shared.map(b => `<tr><td class="math">${esc(blockName(b))}<div class="note" style="margin:0">λ = ${b.r.map(x => x.toFixed(4)).join(', ')}</div></td><td>${sgn(b.s)}</td><td>${[...new Set(b.at)].map(q => `<span class="chip">${q}</span>`).join('')}</td></tr>`).join('') + '</tbody>';
}

// ---------- the 167·N tower ----------
function jacobi(A){ const n = A.length, a = A.map(r => r.slice());
  for (let sw = 0; sw < 100; sw++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j]; if (off < 1e-22) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(a[p][q]) < 1e-300) continue;
      const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
      for (let k = 0; k < n; k++){ const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; } } }
  return a.map((r, i) => r[i]).sort((x, y) => y - x); }
const eig = (B, m) => { const sm = m.map(Math.sqrt); return jacobi(B.map((r, i) => r.map((b, j) => sm[i] * b / sm[j]))); };
function renderTower(){
  if (!D.c167 || !D.composite.length){ $('n-s').style.display = 'none'; return; }
  const rows = [{q: 167, ev: eig(D.c167.B, D.c167.m)}].concat(D.composite.map(c => ({q: c.q, ev: eig(c.B, c.m), ok: c.ok, n: c.n})));
  const base = rows[0].ev;
  const count = (ev, l) => ev.filter(v => Math.abs(v - l) < 1e-6).length;
  const box = $('nstrip'), W = Math.max(320, box.clientWidth), m = {l: 64, r: 16, t: 14, b: 26}, rh = 46, H = m.t + m.b + rh * rows.length, x0 = -3.1, x1 = 3.2;
  const sx = v => m.l + (v - x0) / (x1 - x0) * (W - m.l - m.r);
  let s = `<svg viewBox="0 0 ${W} ${H}">`;
  s += `<rect x="${sx(-2 * Math.SQRT2)}" y="${m.t - 4}" width="${sx(2 * Math.SQRT2) - sx(-2 * Math.SQRT2)}" height="${H - m.t - m.b + 8}" style="fill:rgba(42,120,214,.08)"/>`;
  for (const v of [-3, -2, -1, 0, 1, 2, 3]) s += `<text x="${sx(v)}" y="${H - 6}" text-anchor="middle" class="ax">${v}</text>`;
  rows.forEach((r, k) => { const Y = m.t + rh * k + rh / 2;
    s += `<text x="${m.l - 8}" y="${Y + 4}" text-anchor="end" class="lbl">${r.q === 167 ? '167' : '167·' + (r.q / 167)}</text>`;
    s += `<line x1="${sx(x0)}" x2="${sx(x1)}" y1="${Y}" y2="${Y}" style="stroke:var(--grid)"/>`;
    for (const v of r.ev){ const old = k > 0 && base.some(b => Math.abs(b - v) < 1e-6);
      s += `<circle data-tip="${esc(`${r.q === 167 ? '167' : '167·' + r.q / 167}: λ = ${v.toFixed(6)}${old ? '<br>also an eigenvalue at 167' : ''}`)}" cx="${sx(v)}" cy="${Y}" r="${old ? 4.5 : 3}" style="fill:${old ? 'var(--panel)' : 'var(--muted)'};stroke:${old ? 'var(--ink)' : 'none'};stroke-width:1.6"/>`; }
    if (k > 0){ const uniq = [...new Set(base.map(b => b.toFixed(6)))].map(Number).filter(b => Math.abs(b - 3) > 1e-6);
      const mult = uniq.map(b => Math.floor(count(r.ev, b) / Math.max(1, count(base, b)))), mn = Math.min(...mult), mx = Math.max(...mult), ph = count(r.ev, 3);
      s += `<text x="${W - m.r}" y="${Y - 12}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${r.n} classes; photon ${ph}×, every other eigenvalue of 167 ${mn === mx ? mn + '×' : mn + '–' + mx + '×'}</text>`; } });
  box.innerHTML = s + '</svg>';
  $('n-lede').innerHTML = `Distinct prime levels barely join. The tower goes up instead through the Eichler levels 167·N, where the degeneracy map
    (E, C) ↦ E pulls level 167 back inside: ${ref('RH.FillM8.Deg501.map167_501')}, ${ref('RH.FillM8.Deg501.map167_835')}, with
    ${ref('RH.FillM8.Deg501.hecke501')} (T₂ commutes with the fibre sums), ${ref('RH.FillM8.Deg501.fr501')} (Fricke), ${ref('RH.FillM8.Deg501.fib501')} (masses ×4).
    The general pieces are proved without data: ${ref('RH.FillM8.Deg501.pull_hecke')}, ${ref('RH.FillM8.Deg501.pull_fricke')}, ${ref('RH.FillM8.Deg501.pull_photon')}.`;
  $('n-note').innerHTML = `As LIVE_PROOF records (correction of 2026-11-06), the 167·N statements are kernel-checked certificates of the integer data: they show the
    integers behave, not that they are Sage's Brandt modules. Integer checks re-run here: ${D.composite.map(c => `167·${c.q / 167}: row sums 3 and mass-self-adjoint ${c.ok ? 'pass' : 'FAIL'}`).join('; ')}.`;
}

// ---------- the Fricke-fixed levels ----------
function fixedLine(){
  const all = D.levels.filter(l => l.fixed === l.n).map(l => l.q), J = D.joins.filter(j => j[0] !== 13);
  const src = [...new Set(J.map(j => j[0]))], tgt = [...new Set(J.map(j => j[1]))];
  const srcIn = src.every(q => all.includes(q)), tgtOut = tgt.every(q => !all.includes(q));
  return `<div style="margin-top:8px"><b>Where the joins start.</b> The levels whose Fricke involution fixes every class (no Fricke-odd sector) are
    ${all.join(', ')}. ${srcIn ? 'Every join starts at one of them' : 'Not every join starts at one of them'} (${src.join(', ')})${tgtOut ? ', and no join ends at one' : ''}:
    the blocks that move are all Fricke-even.</div>`;
}

// ---------- text ----------
function renderText(){
  const nontriv = D.joins.filter(j => j[0] !== 13), rec = D.recorded;
  $('lede').innerHTML = `A map from level q to level q′ that is an isometry of the Hodge forms, sends photon to photon and commutes with the
    Fricke involution and T₂ is what ${ref('RH.FillM8.Map23.map23_67')} builds from 23 to 67. Such a map sends each T₂-eigenline of q to an
    eigenline of q′ with the same eigenvalue and Fricke sign, so it needs every block of q's T₂-polynomial, sector by sector, to divide q′'s.
    Computed exactly from the integer data of the ${D.levels.length} prime levels in <span class="mono">${esc(D.src)}</span>: ${nontriv.length} pairs pass,
    besides level 13 (photon only) going into every level. ${ref('RH.FillM8.Map23.emb_isom')} and ${ref('RH.FillM8.Map23.emb_comm')} are the general eigenline pieces.`;
  if (rec){
    const extra = nontriv.filter(j => !rec.joins.some(r => r[0] === j[0] && r[1] === j[1])), missingRec = rec.joins.filter(r => r[0] !== 13 && !nontriv.some(j => j[0] === r[0] && j[1] === r[1]));
    const ev = j => { const a = LEV[j[0]], bl = ['1', '-1'].flatMap(sg => a.sec[sg].blocks.filter(b => b.c.join() !== '1,-3').map(b => `${blockName(b)} (${sg === '1' ? 'even' : 'odd'})`)); return `${j[0]} → ${j[1]}: ${bl.join(', ') || 'photon only'}`; };
    const corr = rec.corr, same = (A, B) => A.length === B.length && A.every(j => B.some(k => k[0] === j[0] && k[1] === j[1]));
    if (corr && same(corr.joins.filter(j => j[0] !== 13), nontriv)){
      $('callout').innerHTML = `<b>Agrees with the corrected record.</b> <span class="mono">LIVE_PROOF.md</span> line ${rec.line} (2026-11-06) listed ${rec.joins.map(j => j.join(' → ')).join(', ')};
        the correction at line ${corr.line} (2026-11-07) adds ${extra.map(ev).join('; ')}, each kernel-checked in <span class="mono">intake/raw/plans_2026-11-07/brandt_joins/Joins.lean</span>.
        Nothing leaves 67, 107, 167 or 199.` + fixedLine();
      return;
    }
    $('callout').innerHTML = extra.length || missingRec.length
      ? `<b>Different from the record.</b> <span class="mono">LIVE_PROOF.md</span> line ${rec.line} (2026-11-06) lists ${rec.joins.map(j => j.join(' → ')).join(', ')} under the same criterion.
         Computed here by exact division, ${extra.length ? 'these also pass: ' + extra.map(ev).join('; ') + ' (the blocks of q listed, each dividing q′\'s polynomial in its sector)' : ''}${missingRec.length ? ' and these recorded ones fail: ' + missingRec.map(j => j.join(' → ')).join(', ') : ''}.
         Nothing leaves 67, 107, 167 or 199 in either account.` + fixedLine()
      : `Agrees with <span class="mono">LIVE_PROOF.md</span> line ${rec.line}: ${rec.joins.map(j => j.join(' → ')).join(', ')}.` + fixedLine();
  } else $('callout').style.display = 'none';
}
function renderFoot(){
  $('foot').innerHTML = `Generated by <span class="mono">scripts/brandtview.py</span>: the characteristic polynomials of T₂ on each Fricke sector are exact integers
    (Faddeev–LeVerrier over ℚ), joins and shares are exact polynomial divisions, blocks are exact factors of degree ≤ 4 (a block marked by its full polynomial may
    split further). The 167·N eigenvalues are float64 in this browser. Statuses from <span class="mono">dag/routes.jsonl</span>.`;
}

renderText(); renderFoot(); renderArcs(); renderGrid(); renderShared(); renderTower();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(() => { renderArcs(); renderGrid(); renderTower(); }, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
