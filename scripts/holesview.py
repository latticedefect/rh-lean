#!/usr/bin/env python3
"""scripts/holesview.py — write dag/viewer/holes.html, the open statements of the DAG and what surrounds each.

Reads dag/routes.jsonl and dag/graph.jsonl (Lean's own output: every status, every hypothesis, what rests on what),
compute/INDEX.md (which receipts name a statement), and the receipt compute/receipts/2026-11-01_widen_budget/ (the live
hole's measured margin λ(n) and the budget of the step 2 → 3, with its 1 % control). Which hole is live, which is an open
door, which reaches RH through a sealed door, and every way into the live hole are read off the Lean data; the one-line
glosses and the relation labels are fixed text keyed to frozen names. No library: HTML, CSS and JS inline.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import collections, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mathview import GLOSS  # noqa: E402  (one line of plain mathematics per open statement)

BUDGET = 'compute/receipts/2026-11-01_widen_budget'
ROOT_NAME = 'RH.riemann_hypothesis'
CORE = 'RH.Stitch.TransferStep.widen_core'

# Sealed statements that tie a hole to RH or to the base, with what each says (fixed text; statuses come from Lean).
REL = {
    CORE: [('RH.ConnectLeeYang.widen_core_iff_riemannHypothesis', 'the core at every n ⟺ RiemannHypothesis'),
           ('RH.Stitch.TransferStep.widen_core_iff', 'the core at n ⟺ PFLevel (n + 1)')],
    'RH.RungRoute.rungMap_all': [('RH.RungRoute.rungMap_of_zeroFree', 'every zero has Re ρ ≤ D/4 ⇒ RungMap D'),
                                 ('RH.RungRoute.zeroFree_of_rungMap', 'RungMap D ⇒ every zero has Re ρ ≤ D/4'),
                                 ('RH.RungRoute.rungMap_four', 'RungMap 4, i.e. Re ρ ≤ 1')],
    'RH.Golden.goldenRH': [('RH.Golden.goldenRH_iff', 'GoldenRH ⟺ no zero of ζ and none of L(χ₅, s) with Re s > ½')],
    'RH.Thesis.CC.Skel.sonin_trace_identity': [('RH.Thesis.CC.Skel.cc_theorem1_translated', 'with N2: W ≥ 0 on photon-free windows of level ≤ 2 with ∫g = 0'),
                                               ('RH.Stitch.B2.photonFree_le_two', 'the base 1 < x ≤ 2, by another method')],
    'RH.Thesis.CC.Skel.eps_form_bound': [('RH.Thesis.CC.Skel.cc_theorem1_translated', 'with N1: W ≥ 0 on photon-free windows of level ≤ 2 with ∫g = 0'),
                                         ('RH.Stitch.B2.photonFree_le_two', 'the base 1 < x ≤ 2, by another method')],
}
STRENGTH = {
    CORE: 'equivalent to RH',
    'RH.RungRoute.rungMap_all': 'equivalent to RH: zero-free to Re s ≤ D/4 for every D > 2',
    'RH.Golden.goldenRH': 'stronger than RH: RH plus GRH for χ₅',
    'RH.NaturalHodgeWiring.windowRealisation_tower': 'implies RH',
    'RH.PhotonRenorm.riemannHypothesis_of_renormalized': 'an open door: its own step to RH is the missing proof',
    'RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels': 'an open door: its own step to RH is the missing proof',
    'RH.Thesis.CC.Skel.sonin_trace_identity': 'below RH: a published base-case theorem (Connes–Consani, Theorem 7)',
    'RH.Thesis.CC.Skel.eps_form_bound': 'below RH: a published base-case theorem (Connes–Consani, Theorem 11)',
}
NOTES = {  # findings written in intake, not proved in Lean; shown as such
    'RH.NaturalHodgeWiring.windowRealisation_tower': ('intake/raw/plans_2026-11-07/zq_switch/NOTES.md',
        'a rank argument says the structure is empty as frozen: a finite-rank v x would give a nonzero photon-free window with '
        'W = 0 at a level where the band base gives W > 0. Not proved in Lean.'),
}
WAY_GLOSS = {
    'RH.ZQSwitch.Rung.widen_core_of_rungMagic': 'a RungMagic n certificate: the level-n kernel plus cosines at frequencies ≥ log(n+1) plus c × the photon kernel, ≥ 0 pointwise',
    'RH.ZQSwitch.OneWindow.widen_core_of_bddBelow': 'any lower bound for W_n on level-(n+1) windows with M₀ = 1',
    'RH.Thesis.BanachWiden.widen_core_of_banach_approx': 'nonnegative approximations Q n k of W_n that contract to it',
    'RH.Stitch.TransferStep.widen_core_of_step': 'the transfer step itself (the core restated)',
    'RH.ConnectLeeYang.widenCore_of_leeYang_stages': 'Lee–Yang stages with a_p² ≤ 4p converging to an L that vanishes at the zeros of ζ',
    'RH.Flips.widenCore_of_dilation_galerkin': 'a dilated Galerkin basis, continuous and nondegenerate, whose spans approximate every level-(n+1) window',
    'RH.Hammer.WeilCohnElkies.pfLevel_of_magic': 'a magic function at level x (WeilMagic x) gives PFLevel x',
    'RH.Hammer.WeilCohnElkies.pfLevel_of_magic2': 'a magic certificate WeilMagic2 x gives PFLevel x',
    'RH.Hammer.WeilCohnElkies.pfLevel_of_magicD': 'a decaying cosine density WeilMagicD x gives PFLevel x',
    'RH.Hammer.WeilCohnElkies.pfLevel_of_magicE': 'a magic certificate WeilMagicE x gives PFLevel x',
    'RH.Hammer.WeilCohnElkies.pfLevel_of_magicP': 'a magic certificate with a photon multiple, WeilMagicP x, gives PFLevel x',
    'RH.Stitch.TransferStep.widen_core_iff': 'the core at n ⟺ PFLevel (n + 1)',
    'RH.ConnectLeeYang.widen_core_iff_riemannHypothesis': 'the core at every n ⟺ RiemannHypothesis',
    'RH.ConnectWeil.widenCore_iff_allSpans_all': 'the core at n ⟺ the Gram matrix is photon-free positive on every finite span of level-(n+1) windows',
    'RH.ZQSwitch.OneWindow.widenCore_iff_energy': 'the core at n ⟺ on every finite span, the photon energy decides between “one negative square at most” and “positive semidefinite”',
    'RH.Hammer.WidenTwo.widenCore_two_iff': 'the core at n = 2 ⟺ ∫ ĝ² K₂ ≥ 0 on photon-free level-3 windows',
    'RH.Stitch.riemannHypothesis_of_widen_core': 'the core at every n ⇒ RiemannHypothesis (the stitch)',
    'RH.Stitch.TransferStep.step_succ_of_widen_core': 'the core ⇒ (PFLevel n ⇒ PFLevel (n + 1))',
    'RH.Stitch.TransferStep.transfer_step_of_widen_core': 'the core ⇒ the transfer step x → y ≤ x + 1',
    'RH.Thesis.Transfer.pfLevel_mono': 'PFLevel x ⇒ PFLevel y for 1 < y ≤ x',
}
STD_HYP = re.compile(r'^\((n|hn|h|g|x|y|_) : (ℕ|ℝ|ℝ → ℝ|2 ≤ n|1 ≤ n|1 < x|RH\.Thesis\.Transfer\.PFLevel ↑n|RH\.Thesis\.IsWindow \(↑n \+ 1\) g|RH\.Thesis\.poleMoment g = 0)\)$')


def read_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def head_symbol(concl):
    m = re.match(r'\s*(RH\.[\w.]+)', concl)
    return m.group(1) if m else None


def receipts_index():
    rows = []
    try:
        with open(P('compute', 'INDEX.md'), encoding='utf-8') as f:
            for l in f:
                if l.startswith('| 20'):
                    c = [x.strip() for x in l.strip().strip('|').split('|')]
                    if len(c) >= 6:
                        m = re.search(r'\((receipts/[^)]+)\)', c[5])
                        rows.append({'date': c[0], 'run': c[1], 'verdict': c[3].strip('*'), 'text': l,
                                     'path': ('compute/' + m.group(1)).rstrip('/') if m else ''})
    except OSError:
        pass
    return rows


def budget():
    d = P(*BUDGET.split('/'))
    try:
        Z = read_jsonl(os.path.join(d, 'data', 'widen_budget.jsonl'))
        C = read_jsonl(os.path.join(d, 'data', 'control_comb101.jsonl'))
        with open(os.path.join(d, 'RESULTS.md'), encoding='utf-8') as f:
            verdict = re.search(r'^VERDICT:\s*(\S+)', f.read(), re.M)
    except (OSError, ValueError):
        return None
    by = lambda rows, J, dps: {r['n']: r for r in rows if r['J'] == J and r['dps'] == dps}
    z80, z60, z100 = by(Z, 80, 150), by(Z, 60, 150), by(Z, 80, 100)
    c80 = by(C, 80, 150)
    rel = lambda a, b: abs(float(a) - float(b)) / abs(float(a)) if float(a) != 0 else 0.0
    lam = []
    for n in sorted(z80):   # the receipt's rule: J = 60 vs 80 at dps 150 and dps 100 vs 150 at J = 80, rel < 5e-4
        conv = n in z60 and n in z100 and rel(z80[n]['lam_n'], z60[n]['lam_n']) < 5e-4 and rel(z80[n]['lam_n'], z100[n]['lam_n']) < 5e-4
        lam.append({'n': n, 'lam': float(z80[n]['lam_n']), 'conv': conv, 'pp': bool(z80[n].get('new_is_pp'))})
    def step(rows):
        r, nxt = rows.get(2), rows.get(3)
        if not r or not nxt:
            return None
        return {'Wn_h': float(r['Wn_h']), 'd_arch': float(r['d_arch']), 'd_old': float(r['d_old']), 'E_new': float(r['E_new']),
                'lam3': float(nxt['lam_n']), 'lam2': float(r['lam_n'])}
    return {'path': BUDGET, 'verdict': verdict.group(1) if verdict else '', 'lam': lam, 'zeta': step(z80), 'control': step(c80)}


def main():
    R = {r['name']: r for r in read_jsonl(P('dag', 'routes.jsonl'))}
    G = {g['name']: g for g in read_jsonl(P('dag', 'graph.jsonl'))}
    rev = collections.defaultdict(set)
    for n, g in G.items():
        for d in g['deps']:
            rev[d].add(n)
    rx = receipts_index()
    root_ro = set(R.get(ROOT_NAME, {}).get('reaches_open', []))
    pack = lambda n: None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'],
                                              'ro': R[n]['reaches_open'], 'h': R[n]['hyps'], 'c': R[n]['concl']}
    nodes, holes = {}, []
    for h in sorted(n for n, r in R.items() if r['open']):
        r = R[h]
        seen, st = set(), [h]
        while st:
            x = st.pop()
            for y in rev[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        sym = head_symbol(r['concl'])
        doors = sorted(n for n, q in R.items() if q['door'] and not q['open'] and n != h and sym and sym in ' '.join(q['hyps'])) if sym else []
        kind = 'live' if h in root_ro else 'door' if r['door'] else 'route' if doors else 'input'
        short = h.split('.')[-1]
        keys = [short] + ([sym.split('.')[-1]] if sym else [])
        rec = [{k: v for k, v in x.items() if k != 'text'} for x in rx if any(re.search(r'(?<![\w])' + re.escape(k) + r'(?![\w])', x['text']) for k in keys)]
        holes.append({'n': h, 'kind': kind, 'gloss': GLOSS.get(h, ''), 'strength': STRENGTH.get(h, ''), 'doors': doors,
                      'rel': [{'n': a, 't': b} for a, b in REL.get(h, [])], 'dep': sorted(seen), 'rec': rec,
                      'note': NOTES.get(h)})
        for n in [h] + doors + list(seen) + [a for a, _ in REL.get(h, [])]:
            nodes[n] = pack(n)
    # every sealed way into, around and out of the live hole, read off the Lean conclusions and hypotheses
    ways = []
    for n, r in sorted(R.items()):
        if r['open']:
            continue
        c, hy = r['concl'].replace('\n', ' ').strip(), [x.replace('\n', ' ') for x in r['hyps']]
        hs = ' '.join(hy)
        is_core = re.fullmatch(r'0 ≤ RH\.Thesis\.weilForm \(↑n\) g', c) and 'IsWindow (↑n + 1) g' in hs
        is_pfl = c.startswith('RH.Thesis.Transfer.PFLevel ')
        is_wc = 'RH.ConnectWeil.WidenCore' in c and '↔' not in c
        named = 'widen_core' in n or 'widenCore' in n
        if not (is_core or is_pfl or is_wc or named):
            continue
        kind = ('same' if '↔' in c else 'out' if re.search(r'\(hcore :', hs) else 'tool' if n.endswith('pfLevel_mono') else 'in')
        need = [x for x in hy if not STD_HYP.match(x.strip())]
        types = sorted(set(t.split('.')[-1] for t in re.findall(r'RH\.[\w.]*\.([A-Z]\w+)', ' '.join(need))) - {'Thesis', 'PFLevel', 'IsWindow'})
        keys = [n.split('.')[-1]] + types
        rec = [{k: v for k, v in x.items() if k != 'text'} for x in rx if any(re.search(r'(?<![\w])' + re.escape(k) + r'(?![\w])', x['text']) for k in keys)]
        ways.append({'n': n, 'kind': kind, 'gloss': WAY_GLOSS.get(n, ''), 'need': need, 'rec': rec})
        nodes[n] = pack(n)
    for n in [ROOT_NAME, CORE]:
        nodes[n] = pack(n)
    data = {'root': ROOT_NAME, 'core': CORE, 'holes': holes, 'ways': ways, 'nodes': nodes, 'budget': budget(),
            'counts': {'statements': len(R), 'open': len(holes)}}
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'holes.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    kinds = collections.Counter(h['kind'] for h in holes)
    wk = collections.Counter(w['kind'] for w in ways)
    print(f'holesview: {len(holes)} holes {dict(kinds)}; {len(ways)} ways around the core {dict(wk)}; '
          f'budget {"found" if data["budget"] else "absent"}; wrote dag/viewer/holes.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Holes in the proof</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --pos:#2a78d6; --neg:#e34948;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --pos:#3987e5; --neg:#e66767;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --pos:#3987e5; --neg:#e66767;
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
main{max-width:1240px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
h3{font-size:15px;margin:18px 0 8px;font-weight:650}
.lede{color:var(--muted);margin:0 0 14px;max-width:880px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.b-neg{color:var(--neg);border-color:var(--neg)}
.b-pos{color:var(--pos);border-color:var(--pos)}
.b-other{color:var(--muted);border-color:var(--line)}
.rh{background:var(--panel);border:1.5px solid var(--ink);border-radius:12px;padding:10px 16px;text-align:center;font-weight:650;max-width:560px;margin:0 auto}
.rh small{display:block;font-weight:400;color:var(--muted);font-size:13px}
.cols{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:14px;margin-top:0}
@media (max-width:1100px){.cols{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media (max-width:640px){.cols{grid-template-columns:1fr}}
.col h4{margin:0 0 4px;font-size:14px;font-weight:650}
.col .ch{color:var(--muted);font-size:12.5px;margin:0 0 8px;min-height:2.6em}
.stem{display:flex;justify-content:center;height:26px}
.stem i{width:2px;background:var(--line)}
.stem.hot i{background:var(--open)}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px;margin:0 0 12px}
.card.live{border:2px solid var(--open)}
.card .nm{font-family:var(--mono);font-size:12.5px;font-weight:600;word-break:break-all;margin:6px 0 4px}
.card .gl{font-size:14px;margin:0 0 6px}
.card .st{font-size:13px;margin:6px 0;padding:4px 8px;border-radius:6px;background:var(--soft)}
.card .row{font-size:12.5px;color:var(--muted);margin:3px 0}
.card .row a.mono{font-size:11.5px}
.card .lean{font-family:var(--mono);font-size:11.5px;color:var(--muted);white-space:pre-wrap;word-break:break-word;max-height:5.6em;overflow:hidden;margin-top:6px}
.card .note{font-size:12.5px;border-left:3px solid var(--live);padding:2px 0 2px 8px;margin:6px 0 0;color:var(--muted)}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.grid3{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px}
@media (max-width:900px){.grid2,.grid3{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.note2{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.dot{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:6px;vertical-align:-1px}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:340px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Holes in the proof</h1>
  <nav class="sec"><a href="#map-s">The holes</a><a href="#margin-s">The live hole's margin</a><a href="#ways-s">Ways in</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="map-s">
  <h2>The holes, and where each one sits</h2>
  <p class="lede" id="lede"></p>
  <div class="rh">RiemannHypothesis<small id="rh-sub"></small></div>
  <div class="cols" id="cols"></div>
</section>

<section id="margin-s">
  <h2>The live hole's margin</h2>
  <p class="lede">The core at rung n is PFLevel (n + 1): the Weil form stays ≥ 0 on photon-free windows of level n + 1. The
  receipt <span class="mono" id="bpath"></span> measured the smallest value λ(n) of W on normalised photon-free level-n windows
  (a high-precision Rayleigh quotient), and split the step 2 → 3 into its pieces. Its verdict: <b id="bverdict"></b>.</p>
  <div class="grid2">
    <div class="chart"><h4>λ(n), the margin at each level</h4><div class="cap">log scale; filled: converged under the receipt's rule; hollow: the basis cannot resolve it</div><div id="c-lam"></div>
      <div class="legend"><span><i class="dot" style="background:var(--ink)"></i>converged (J = 60 vs 80 and dps 100 vs 150 agree to 5e−4)</span><span><i class="dot" style="border:1.5px solid var(--muted)"></i>not converged</span></div></div>
    <div class="chart"><h4>The step 2 → 3, term by term</h4><div class="cap">left: ζ; right: the control with the prime-2 weight × 1.01</div><div id="c-step"></div>
      <div class="note2" id="step-note"></div></div>
  </div>
</section>

<section id="ways-s">
  <h2>Every sealed way into the live hole</h2>
  <p class="lede">Read off the Lean: each sealed statement that concludes the core (or PFLevel at a level, or WidenCore n) from
  something else, each sealed reformulation of it, and each sealed statement that consumes it. A way in closes the hole the moment
  its hypothesis is supplied; the receipts listed are the runs that named it.</p>
  <div class="grid3">
    <div><h3>Ways in: supply this, the hole closes</h3><div id="w-in"></div></div>
    <div><h3>The same hole in another shape</h3><div id="w-same"></div></div>
    <div><h3>What it unlocks</h3><div id="w-out"></div></div>
  </div>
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
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>'; return s; }
const ref = n => `<a class="mono" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const vbadge = v => { const w = v.toLowerCase(); const c = /^neg/.test(w) ? 'b-neg' : /^pos/.test(w) ? 'b-pos' : 'b-other'; return `<span class="badge ${c}">${esc(v)}</span>`; };
const recs = list => list.length ? `<div class="row">receipts naming it: ${list.map(r => `${esc(r.date)} <span class="mono">${esc(r.run)}</span> ${vbadge(r.verdict)}`).join(' · ')}</div>` : '';
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else tip.style.display = 'none'; });

// ---------- the map of holes ----------
const KINDS = [
  ['live', 'On the live path', 'the root rests on it: every sorryAx in FinalCheck comes from here'],
  ['route', 'Routes of their own', 'a sealed door turns the hole\'s statement into RH; the root does not use it'],
  ['door', 'Open doors', 'the hole is a door itself: the step from its hypothesis to RH is what is missing'],
  ['input', 'Inputs below RH', 'statements that feed a sealed result short of RH'],
];
function renderMap(){
  const rootN = NODE(D.root), ro = rootN ? rootN.ro : [];
  $('lede').innerHTML = `${D.counts.open} frozen statements are open out of ${D.counts.statements}. Grouped by how they reach
    <span class="mono">RiemannHypothesis</span>, all read off <span class="mono">dag/routes.jsonl</span> and <span class="mono">dag/graph.jsonl</span>:
    which one the root rests on, which ones a sealed door turns into RH, which are doors themselves, and which feed something below RH.`;
  $('rh-sub').innerHTML = `reached from <span class="mono">${esc(D.root)}</span> ${badges(D.root)}`;
  $('cols').innerHTML = KINDS.map(([k, title, sub]) => {
    const hs = D.holes.filter(h => h.kind === k);
    return `<div class="col"><div class="stem${k === 'live' ? ' hot' : ''}"><i></i></div><h4>${title} (${hs.length})</h4><div class="ch">${sub}</div>${hs.map(card).join('') || '<div class="note2">none</div>'}</div>`;
  }).join('');
}
function card(h){
  const x = NODE(h.n);
  return `<div class="card${h.kind === 'live' ? ' live' : ''}"><div>${badges(h.n)}</div>
    <div class="nm"><a href="${vlink(h.n)}">${esc(h.n)}</a></div>
    ${h.gloss ? `<div class="gl">${esc(h.gloss)}</div>` : ''}
    ${h.strength ? `<div class="st">${esc(h.strength)}</div>` : ''}
    ${h.doors.length ? `<div class="row">reaches RH through: ${h.doors.map(ref).join(' ')}</div>` : ''}
    ${h.rel.map(r => `<div class="row">${esc(r.t)}: ${ref(r.n)}</div>`).join('')}
    <div class="row">statements resting on it: ${h.dep.length ? h.dep.map(d => `<a class="mono" href="${vlink(d)}">${esc(short(d))}</a>`).join(', ') : 'none'}</div>
    ${recs(h.rec)}
    ${h.note ? `<div class="note"><b>Intake note</b> (<span class="mono">${esc(h.note[0])}</span>): ${esc(h.note[1])}</div>` : ''}
    <div class="lean">${esc((x.h.length ? x.h.join(' ') + '\n' : '') + '⊢ ' + x.c)}</div></div>`;
}

// ---------- the margin ----------
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
function renderMargin(){
  const B = D.budget; if (!B){ $('margin-s').style.display = 'none'; return; }
  $('bpath').textContent = B.path; $('bverdict').textContent = B.verdict;
  // λ(n) on a log axis
  const box = $('c-lam'), W = Math.max(280, box.clientWidth), H = 260, m = {l: 54, r: 12, t: 12, b: 30};
  const NMAX = 10, pts = B.lam.filter(p => p.lam > 0 && p.n <= NMAX), ns = pts.map(p => p.n), ly = pts.map(p => Math.log10(p.lam));
  const hidden = B.lam.filter(p => p.n > NMAX).length;
  const x0 = Math.min(...ns) - 0.5, x1 = Math.max(...ns) + 0.5, y0 = Math.floor(Math.min(...ly) / 5) * 5, y1 = 1;
  const sx = v => m.l + (v - x0) / (x1 - x0) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y0) / (y1 - y0)) * (H - m.t - m.b);
  let s = `<svg viewBox="0 0 ${W} ${H}"><g class="ax">`;
  for (let v = y0; v <= 0; v += 5){ s += `<line x1="${m.l}" x2="${W - m.r}" y1="${sy(v)}" y2="${sy(v)}"/><text x="${m.l - 6}" y="${sy(v) + 3.5}" text-anchor="end">1e${v}</text>`; }
  for (const v of niceTicks(x0 + 1, x1 - 1, 6)) s += `<text x="${sx(v)}" y="${H - m.b + 16}" text-anchor="middle">${v}</text>`;
  s += `</g><text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">level n</text>`;
  let d = ''; pts.forEach((p, i) => { d += (i ? 'L' : 'M') + sx(p.n).toFixed(1) + ',' + sy(Math.log10(p.lam)).toFixed(1); });
  s += `<path d="${d}" style="fill:none;stroke:var(--muted);stroke-width:1;stroke-dasharray:3 3"/>`;
  for (const p of pts){ const X = sx(p.n), Y = sy(Math.log10(p.lam)), t = `<b>λ(${p.n}) = ${p.lam.toExponential(4)}</b><br>${p.conv ? 'converged under the receipt\'s rule' : 'not converged: the basis sizes disagree'}${p.pp ? '' : '<br>Λ(' + (p.n - 1) + ') = 0: no new prime entered on the way here'}`;
    s += p.conv ? `<circle data-tip="${esc(t)}" cx="${X}" cy="${Y}" r="5" style="fill:var(--ink);stroke:var(--panel);stroke-width:2"/>`
      : `<circle data-tip="${esc(t)}" cx="${X}" cy="${Y}" r="3.5" style="fill:var(--panel);stroke:var(--muted);stroke-width:1.3"/>`; }
  const c = pts.filter(p => p.conv);
  c.forEach((p, i) => { s += `<text x="${sx(p.n) + 10}" y="${sy(Math.log10(p.lam)) + 4 + i * 12}" class="lbl">λ(${p.n}) = ${p.lam < 0.01 ? p.lam.toExponential(3) : p.lam.toFixed(4)}</text>`; });
  if (hidden) s += `<text x="${W - m.r - 4}" y="${m.t + 12}" text-anchor="end" class="lbl muted" style="font-size:10.5px">n = ${NMAX + 1} … ${NMAX + hidden + 1} not shown: basis sizes disagree by orders of magnitude</text>`;
  box.innerHTML = s + '</svg>';
  // the step 2 → 3: two waterfalls on one axis
  const sb = $('c-step'), W2 = Math.max(280, sb.clientWidth), H2 = 280, m2 = {l: 46, r: 10, t: 14, b: 54};
  const cases = [['ζ', B.zeta], ['control', B.control]].filter(c => c[1]);
  const steps = c => [['W₂(Πg₀)', c.Wn_h, 'start'], ['Δ arch', c.d_arch], ['Δ old primes', c.d_old], ['E new: prime 2', c.E_new], ['λ(3)', c.lam3, 'end']];
  const ymax = Math.max(...cases.map(c => c[1].Wn_h)) * 1.12, ymin = -0.03;
  const sy2 = v => m2.t + (1 - (v - ymin) / (ymax - ymin)) * (H2 - m2.t - m2.b);
  const groupW = (W2 - m2.l - m2.r) / cases.length, bw = Math.min(34, groupW / 6.5);
  let t2 = `<svg viewBox="0 0 ${W2} ${H2}"><g class="ax">`;
  for (const v of niceTicks(ymin, ymax, 4)) t2 += `<line x1="${m2.l}" x2="${W2 - m2.r}" y1="${sy2(v)}" y2="${sy2(v)}"/><text x="${m2.l - 6}" y="${sy2(v) + 3.5}" text-anchor="end">${+v.toPrecision(3)}</text>`;
  t2 += `</g><line x1="${m2.l}" x2="${W2 - m2.r}" y1="${sy2(0)}" y2="${sy2(0)}" style="stroke:var(--muted)"/>`;
  cases.forEach(([lab, c], gi) => {
    const gx = m2.l + gi * groupW; let run = 0;
    steps(c).forEach(([name, v, role], k) => {
      const X = gx + groupW * (k + 0.75) / 5.5;
      let a, b; if (role === 'start'){ a = 0; b = v; run = v; } else if (role === 'end'){ a = 0; b = v; } else { a = run; b = run + v; run = b; }
      const top = sy2(Math.max(a, b)), bot = sy2(Math.min(a, b)), col = role === 'end' ? (v >= 0 ? 'var(--pos)' : 'var(--neg)') : role === 'start' ? 'var(--ink)' : v < 0 ? 'var(--neg)' : 'var(--pos)';
      const t = `<b>${lab}: ${name}</b><br>${v >= 0 ? '+' : ''}${Math.abs(v) < 0.01 && v !== 0 ? v.toExponential(4) : v.toFixed(4)}`;
      t2 += `<rect data-tip="${esc(t)}" x="${X - bw / 2}" y="${top}" width="${bw}" height="${Math.max(1.5, bot - top)}" rx="3" style="fill:${col};opacity:${role ? 1 : .8}"/>`;
      if (role === 'end') t2 += `<text x="${X}" y="${Math.min(top, sy2(0)) - 6}" text-anchor="middle" class="lbl" style="font-weight:650">${v >= 0 ? '+' : '−'}${Math.abs(v).toExponential(2)}</text>`;
      t2 += `<text x="${X}" y="${H2 - m2.b + 14}" text-anchor="end" transform="rotate(-35 ${X} ${H2 - m2.b + 14})" class="lbl muted" style="font-size:10px">${name}</text>`;
    });
    t2 += `<text x="${gx + groupW / 2}" y="${m2.t + 2}" text-anchor="middle" class="lbl" style="font-weight:650">${lab}</text>`;
  });
  sb.innerHTML = t2 + '</svg>';
  if (B.zeta && B.control) $('step-note').innerHTML = `ζ: ${B.zeta.Wn_h.toFixed(4)} ${B.zeta.d_arch.toFixed(4)} ${B.zeta.d_old >= 0 ? '+ ' + B.zeta.d_old.toFixed(4) : B.zeta.d_old.toFixed(4)} ${B.zeta.E_new.toFixed(4)} = λ(3) = <b>${B.zeta.lam3.toExponential(3)}</b>.
    The margin is what is left of terms of size 0.4. The control raises the prime-2 weight by 1 %: its new-prime term moves by ${(B.control.E_new - B.zeta.E_new).toFixed(4)}
    and its λ(3) = <b>${B.control.lam3.toExponential(3)}</b>, negative. The rung at n = 2 holds for ζ, by a margin smaller than a 1 % change in one prime's weight.`;
}

// ---------- ways around the core ----------
function wayCard(w){
  return `<div class="card"><div>${badges(w.n)}</div><div class="nm"><a href="${vlink(w.n)}">${esc(short(w.n))}</a></div>
    ${w.gloss ? `<div class="gl">${esc(w.gloss)}</div>` : ''}
    ${w.need.length && w.kind === 'in' ? `<div class="lean">needs: ${esc(w.need.join(' '))}</div>` : ''}
    ${recs(w.rec)}</div>`;
}
function renderWays(){
  const by = k => D.ways.filter(w => w.kind === k);
  $('w-in').innerHTML = by('in').map(wayCard).join('') || '<div class="note2">none</div>';
  $('w-same').innerHTML = by('same').map(wayCard).join('') || '<div class="note2">none</div>';
  $('w-out').innerHTML = by('out').concat(by('tool')).map(wayCard).join('') || '<div class="note2">none</div>';
  $('foot').innerHTML = `Generated by <span class="mono">scripts/holesview.py</span> from <span class="mono">dag/routes.jsonl</span>, <span class="mono">dag/graph.jsonl</span>,
    <span class="mono">compute/INDEX.md</span> and the receipt <span class="mono">${esc(D.budget ? D.budget.path : '')}</span>. Statuses, hypotheses and what rests on what are Lean's;
    glosses, strength labels and the intake note are fixed text keyed to frozen names. λ(n) and the step budget are the receipt's numbers, J = 80, dps 150.`;
}

renderMap(); renderMargin(); renderWays();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(renderMargin, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
