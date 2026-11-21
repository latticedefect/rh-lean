#!/usr/bin/env python3
"""scripts/mathview.py — write dag/viewer/math.html, the live proof path drawn as mathematics.

Reads dag/routes.jsonl (`lake env lean scripts/routes.lean`) and, when present, the receipt folder compute/receipts/2026-11-07_rung_two_magic/. Every status on the page (open / sealed / live / door / rests on)
comes from dag/routes.jsonl; the sealed base-case range on the ladder is read off the conclusions of sealed statements of the
shape `1 < x → x ≤ c → IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g`. The window explorer computes one test window's
Weil form in the browser (float64): an illustration of the definitions, not a receipt and not a status.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

RECEIPT = 'compute/receipts/2026-11-07_rung_two_magic'

# Statements the page names. Their statuses are looked up in dag/routes.jsonl; a name missing there is shown as missing.
NAMED = [
    'RH.riemann_hypothesis', 'RH.riemann_hypothesis_of_zeta_ne_zero', 'RH.zeta_ne_zero_of_half_lt_re',
    'RH.Stitch.riemannHypothesis_of_widen_core', 'RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer',
    'RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree', 'RH.Thesis.PhotonFree.photonFree_iff_rh',
    'RH.Thesis.Transfer.photonFree_of_base_and_transfer', 'RH.Stitch.B2.photonFree_le_two',
    'RH.Stitch.B2.primeComb_eq_zero_of_le_two', 'RH.Stitch.B2.autocorr_endpoint_zero',
    'RH.Stitch.TransferStep.transfer_step_of_widen_core', 'RH.Stitch.TransferStep.widen_core',
    'RH.Stitch.TransferStep.widen_core_iff', 'RH.ConnectLeeYang.widen_core_iff_riemannHypothesis',
    'RH.Stitch.TransferStep.weilForm_succ_eq', 'RH.Thesis.CC.exists_Qpre', 'RH.Thesis.CC.cosTransform_Q',
    'RH.Thesis.CC.plancherel_window', 'RH.Thesis.CC.archKernel_zero_gt2',
    'RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic', 'RH.ZQSwitch.Rung.widen_core_of_rungMagic',
    'RH.ZQSwitch.OneWindow.widen_core_of_bddBelow', 'RH.RungRoute.riemannHypothesis_of_rungMaps',
    'RH.RungRoute.rungMap_all', 'RH.RungRoute.rungMap_four', 'RH.RungRoute.rungMap_of_zeroFree',
    'RH.RungRoute.zeroFree_of_rungMap', 'RH.Hammer.WeilCohnElkies.pfLevel_of_magicD',
]


# One plain-mathematics line per open statement, keyed by its frozen name (a frozen statement never changes, so the line
# cannot drift). Glosses say what the Lean says and carry no status; an open statement without a gloss shows its Lean only.
GLOSS = {
    'RH.Stitch.TransferStep.widen_core': 'The core at rung n: photon-free positivity at level n gives W_n(g) ≥ 0 on the wider photon-free level-(n+1) windows.',
    'RH.RungRoute.rungMap_all': 'The rung kernel is a Gram kernel (RungMap D) at every D ∈ (2, 4]; riemannHypothesis_of_rungMaps turns that into RH.',
    'RH.Thesis.CC.Skel.sonin_trace_identity': "Connes–Consani's Theorem 7: a continuous even ε with sonTr(g) = archPart(g) + ∫A_g ε on photon-free windows of level 1 < x ≤ 2.",
    'RH.Thesis.CC.Skel.eps_form_bound': "Connes–Consani's Theorem 11: given that ε, ∫A_g ε ≤ 17(∫g)² on photon-free windows of level 1 < x ≤ 2.",
    'RH.NaturalHodgeWiring.windowRealisation_tower': 'A window realisation on a tower of Brandt levels exists (the input of the natural Hodge route).',
    'RH.Golden.goldenRH': 'ζ(s)·L(χ₅, s), the Dedekind zeta of ℚ(√5), has no zero with Re s > ½: RH plus GRH for χ₅.',
    'RH.PhotonRenorm.riemannHypothesis_of_renormalized': 'A renormalized tower of photon levels that is locally zero-free gives RH.',
    'RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels': 'A tower of symmetric photon levels gives RH.',
}


def read_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def num(s):
    """A Lean numeral as printed (`2`, `7 / 5`, `1.7`) -> float, else None."""
    s = s.strip()
    m = re.fullmatch(r'(\d+)\s*/\s*(\d+)', s)
    if m:
        return int(m.group(1)) / int(m.group(2))
    m = re.fullmatch(r'\d+(?:\.\d+)?', s)
    return float(s) if m else None


def level_bound(r):
    """For a sealed statement `∀ x, 1 < x → x ≤ c → ∀ g, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g` (no other
    hypothesis) return c; for the sealed `∃ x₀, 1 < x₀ ∧ ...` base return 1.0 (an unquantified foothold); else None."""
    if r['open']:
        return None
    c, h = r['concl'].replace('\n', ' '), r['hyps']
    if not h and c.startswith('∃ x₀,') and '1 < x₀' in c and 'RH.Thesis.weilForm' in c and 'RH.Thesis.poleMoment' in c:
        return 1.0
    m = re.fullmatch(r'0 ≤ RH\.Thesis\.weilForm (\w+) (\w+)', c.strip())
    if not m or len(h) != 6:
        return None
    x, g = m.group(1), m.group(2)
    pairs = [re.fullmatch(r'\((\S+) : (.*)\)', s) for s in h]
    if not all(pairs):
        return None
    body = [(p.group(1), p.group(2)) for p in pairs]
    binders = {(x, 'ℝ'), (g, 'ℝ → ℝ')}
    facts = {f'1 < {x}', f'RH.Thesis.IsWindow {x} {g}', f'RH.Thesis.poleMoment {g} = 0'}
    rest = [t for (v, t) in body if (v, t) not in binders and t not in facts]
    if len(rest) != 1 or not binders <= set(body) or not facts <= {t for _, t in body}:
        return None
    mm = re.fullmatch(rf'{x} ≤ (.+)', rest[0])
    return num(mm.group(1)) if mm else None


def receipt():
    d = P(*RECEIPT.split('/'))
    if not os.path.isdir(d):
        return None
    try:
        with open(os.path.join(d, 'RESULTS.md'), encoding='utf-8') as f:
            res = f.read()
        with open(os.path.join(d, 'proposal.md'), encoding='utf-8') as f:
            prop = f.read()
    except OSError:
        return None
    verdict = re.search(r'^VERDICT:\s*(\S+)', res, re.M)
    T = {k: float(v) for k, v in re.findall(r'(S\d) = \([^,]+,\s*([\d.]+)\s*,', prop)}
    rows = []
    for s in sorted(T):
        row = {'size': s, 'T': T[s]}
        for lab in ('zeta', 'control'):
            try:
                with open(os.path.join(d, 'data', f'{s}_{lab}.json'), encoding='utf-8') as f:
                    row[lab] = json.load(f)['eps_ver']
            except (OSError, KeyError, ValueError):
                row[lab] = None
        rows.append(row)
    ceil = re.search(r'at most λ\(3\) = ([0-9.]+)·10⁻([⁰¹²³⁴⁵⁶⁷⁸⁹]+)', res)
    expo = int(ceil.group(2).translate(str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789'))) if ceil else 0
    return {'path': RECEIPT, 'verdict': verdict.group(1) if verdict else '', 'rows': rows,
            'ceiling': float(ceil.group(1)) * 10 ** -expo if ceil else None}


def main():
    R = {r['name']: r for r in read_jsonl(P('dag', 'routes.jsonl'))}
    def pack(n):
        r = R.get(n)
        if r is None:
            return None
        return {'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'], 'ro': r['reaches_open'],
                'h': r['hyps'], 'c': r['concl']}

    frontier = []
    for n, r in R.items():
        b = level_bound(r)
        if b is not None:
            frontier.append({'n': n, 'x': b})
    frontier.sort(key=lambda f: (f['x'], f['n']))
    opens = sorted(n for n, r in R.items() if r['open'])
    names = sorted(set(NAMED) | set(opens) | {f['n'] for f in frontier})
    nodes = {n: pack(n) for n in names}
    missing = [n for n in NAMED if nodes.get(n) is None]
    root = 'RH.riemann_hypothesis'
    data = {
        'root': root,
        'counts': {'statements': len(R), 'doors': sum(r['door'] for r in R.values()),
                   'equiv': sum(r['equiv'] for r in R.values()), 'open': len(opens),
                   'live': sum(r['live'] for r in R.values())},
        'nodes': nodes,
        'frontier': frontier,
        'opens': [{'n': n, 'en': GLOSS.get(n, '')} for n in opens],
        'receipt': receipt(),
    }
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'math.html')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    top = max((f['x'] for f in frontier), default=None)
    print(f'mathview: {len(R)} statements, {len(opens)} open; root rests on {R[root]["reaches_open"] if root in R else "?"}; '
          f'sealed level range up to x = {top} ({len(frontier)} statements); '
          f'receipt {"found" if data["receipt"] else "absent"}; missing named: {missing or "none"}; '
          f'wrote dag/viewer/math.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>RH as mathematics</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --arch:#2a78d6; --prime:#e87ba4; --prime-ink:#b0406b; --band:rgba(98,102,110,.10);
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --arch:#3987e5; --prime:#d55181; --prime-ink:#ee8db0; --band:rgba(154,160,168,.12);
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --arch:#3987e5; --prime:#d55181; --prime-ink:#ee8db0; --band:rgba(154,160,168,.12);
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
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
h3{font-size:15px;margin:18px 0 6px;font-weight:650}
.lede{color:var(--muted);margin:0 0 14px;max-width:820px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.math{font-family:var(--serif);font-size:16px}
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
.stats{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 16px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:120px}
.stat b{display:block;font-size:22px;font-weight:650;font-variant-numeric:tabular-nums}
.stat span{color:var(--muted);font-size:13px}
.stat.hot b{color:var(--open)}
/* ladder */
#ladder{width:100%}
#ladder svg{display:block;width:100%;height:auto;overflow:visible}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0}
.legend i{display:inline-block;width:14px;height:10px;border-radius:3px;margin-right:6px;vertical-align:-1px}
.lg-sealed{background:var(--sealed-bg);border:1.5px solid var(--sealed)}
.lg-open{border:1.5px solid var(--open);background:repeating-linear-gradient(45deg,var(--open-bg) 0 3px,transparent 3px 6px)}
.lg-prime{background:var(--prime);width:3px!important;height:12px!important;border-radius:2px!important}
.lg-you{width:0!important;height:0!important;border-left:6px solid transparent;border-right:6px solid transparent;border-top:9px solid var(--ink);border-radius:0!important}
/* spine */
.spine{display:flex;flex-direction:column;align-items:center;gap:0}
.node{width:min(680px,100%);background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 16px}
.node.open{border:1.5px dashed var(--open);background:var(--open-bg)}
.node .t{font-weight:650;font-size:15.5px;margin:0 0 2px}
.node .m{font-family:var(--serif);font-size:16px;margin:2px 0 6px}
.node .n{font-family:var(--mono);font-size:12px;color:var(--muted);word-break:break-all}
.node .side{margin:8px 0 0;padding:8px 0 0;border-top:1px solid var(--line);font-size:13.5px;color:var(--muted)}
.node .side div{margin:2px 0}
.via{display:flex;flex-direction:column;align-items:center;color:var(--muted);font-size:13px;padding:4px 0;text-align:center;max-width:680px}
.via .arrow{font-size:20px;line-height:1;color:var(--muted)}
.via .vn{font-family:var(--mono);font-size:11.5px}
.fork{display:grid;grid-template-columns:1fr 1fr;gap:14px;width:min(900px,100%)}
.fork .col{display:flex;flex-direction:column;align-items:center}
.fork .node{width:100%}
@media (max-width:720px){.fork{grid-template-columns:1fr}}
/* explorer */
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:0 0 14px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:240px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.presets{display:flex;flex-wrap:wrap;gap:6px}
.btn{font:inherit;font-size:13px;padding:4px 10px;border:1px solid var(--line);background:var(--panel);color:var(--ink);
  border-radius:6px;cursor:pointer}
.btn:hover{background:var(--soft)}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
@media (max-width:860px){.grid2{grid-template-columns:1fr}}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 8px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart .plot{position:relative}
.chart svg{display:block;width:100%;overflow:visible}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.ledger{display:grid;grid-template-columns:auto 1fr auto;gap:6px 12px;align-items:center;font-size:14px}
.ledger .v{font-family:var(--mono);font-size:13px;text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
.ledger .bar{height:12px;position:relative;background:transparent}
.ledger .bar span{position:absolute;top:0;height:12px;border-radius:3px}
.ledger .sep{grid-column:1/-1;border-top:1px solid var(--line)}
.ledger .tot{font-weight:650}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
table{border-collapse:collapse;width:100%;font-size:13px}
th,td{text-align:right;padding:3px 8px;border-bottom:1px solid var(--line);font-variant-numeric:tabular-nums}
th{color:var(--muted);font-weight:600}
td:first-child,th:first-child{text-align:left}
/* frontier */
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(330px,1fr));gap:12px}
.ocard .nm{font-family:var(--mono);font-size:12.5px;font-weight:600;word-break:break-all}
.ocard .cc{font-family:var(--mono);font-size:12px;color:var(--muted);margin:6px 0 0;white-space:pre-wrap;word-break:break-word;
  max-height:6.2em;overflow:hidden}
.ocard .en{font-size:13.5px;margin:6px 0 0}
.ocard.live{border-color:var(--open);border-width:1.5px}
.route{display:flex;flex-direction:column;gap:6px}
.route .row{display:flex;gap:8px;align-items:baseline;flex-wrap:wrap}
.route .row .mono{word-break:break-all}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:340px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
#tip .mono{font-size:11.5px;color:var(--muted);word-break:break-all}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>RH as mathematics</h1>
  <nav class="sec">
    <a href="#ladder-s">Ladder</a><a href="#chain-s">Chain</a><a href="#explore-s">One window</a><a href="#frontier-s">Frontier</a>
  </nav>
  <details><summary>Pages ▾</summary><nav><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="ladder-s">
  <h2>Where the proof stands</h2>
  <p class="lede" id="lede"></p>
  <div class="stats" id="stats"></div>
  <div class="card">
    <div id="ladder"></div>
    <div class="legend">
      <span><i class="lg-sealed"></i>sealed range of levels (read off sealed statements)</span>
      <span><i class="lg-open"></i>rung covered by an open statement</span>
      <span><i class="lg-prime"></i>prime power n at height Λ(n)/√n, its weight in the prime sum</span>
      <span><i class="lg-you"></i>level shown in the explorer below</span>
    </div>
  </div>
  <p class="note">RH is turned into one inequality per level x &gt; 1: the Weil form W<sub>x</sub>(g) is ≥ 0 on every
  photon-free window of level x. A level-x window lives on |w| ≤ ½ log x, so raising the level widens the window. The prime
  sum reads the window's autocorrelation at log n for n ≤ x. Hover over the ladder for the Lean statement behind each piece;
  click a rung to open that level in the explorer.</p>
  <div class="card"><b>The same in φ exponents.</b> A zero pair of ζ with real part β has the ratio x<sup>2β−1</sup> at the scale x;
  write it φ<sup>2m</sup>, so m = (2β − 1) log x / (2 log φ) is its rung on the golden ladder, and squaring the scale doubles m
  (intake <span class="mono">RH.ChessboardRungs.OnRung</span>, <span class="mono">onRung_double</span>, no <span class="mono">sorry</span>,
  standard axioms). Rung 0 is the critical line: for x &gt; 1 a pair is on rung 0 exactly when β = ½
  (<span class="mono">onRung_zero_iff</span>). So RH says every zero pair of ζ sits on rung 0 at every scale; the photon (β = 1) sits on
  rung log x / (2 log φ) and climbs with the scale, and a zero off the line would climb with it. Drawn on
  <a href="new.html#phi">New in Lean → φ exponents</a>.</div>
</section>

<section id="defs-s">
  <h2>The objects</h2>
  <p class="lede">From <span class="mono">Definitions/Def_RH_Thesis_WeilForm.lean</span>, in the centred log coordinate w.</p>
  <div class="card math" style="line-height:1.9">
    <div><b>window of level x</b>: g even, smooth, g(w) = 0 for |w| &gt; ½ log x</div>
    <div><b>pole moment</b>: M₀(g) = ∫ g(w) e<sup>−w/2</sup> dw  · photon-free means M₀(g) = 0</div>
    <div><b>transform</b>: ĝ(τ) = ∫ g(w) cos(τw) dw  · <b>autocorrelation</b>: A<sub>g</sub>(t) = ∫ g(w) g(w+t) dw</div>
    <div><b>archimedean kernel</b>: k(τ) = Re ψ(¼ + iτ/2) − log π</div>
    <div style="margin-top:6px"><b>Weil form</b>: W<sub>x</sub>(g) = 2M₀(g)² + <span style="color:var(--arch)">(1/π)∫<sub>0</sub><sup>∞</sup> ĝ(τ)² k(τ) dτ</span> − <span style="color:var(--prime-ink)">2 Σ<sub>n≤x</sub> Λ(n) n<sup>−1/2</sup> A<sub>g</sub>(log n)</span></div>
    <div class="note" style="font-family:var(--sans)">PFLevel x: W<sub>x</sub>(g) ≥ 0 on every level-x window with M₀(g) = 0.
    PhotonFreePositivity: PFLevel x for every x &gt; 1.</div>
  </div>
</section>

<section id="chain-s">
  <h2>The chain to Mathlib's RiemannHypothesis</h2>
  <p class="lede">Top to bottom: each box is a frozen statement, each arrow the sealed statement that carries it. Badges come from
  <span class="mono">dag/routes.jsonl</span>.</p>
  <div class="spine" id="spine"></div>
</section>

<section id="explore-s">
  <h2>One window, up close</h2>
  <p class="lede">A photon-free window built the way the proof builds them: g = h/4 − h″ for a bump h of the same level
  (<span class="mono">exists_Qpre</span>), so ĝ = (τ² + ¼)ĥ (<span class="mono">cosTransform_Q</span>) and M₀(g) = 0.
  Computed in your browser for this one window, normalised to ∫g² = 1. It shows how the terms trade off; it says nothing
  about all windows at once, which is what each rung asks for.</p>
  <div class="card" style="margin-bottom:14px">
    <div class="controls">
      <div class="ctl"><label for="xs">level x = <b id="xv"></b> · window on |w| ≤ <b id="av"></b></label>
        <input id="xs" type="range" min="1.1" max="13" step="0.01" value="3"></div>
      <div class="ctl"><label for="ws">oscillation of h: cos(ωw), ω = <b id="wv"></b></label>
        <input id="ws" type="range" min="0" max="12" step="0.1" value="0"></div>
    </div>
    <div class="presets" id="presets"></div>
  </div>
  <div class="grid2">
    <div class="chart"><h4>The window g</h4><div class="cap">g = h/4 − h″ on |w| ≤ ½ log x (dashed: h, rescaled)</div><div class="plot" id="c-win"></div></div>
    <div class="chart"><h4>Where the primes read it</h4><div class="cap">A<sub>g</sub>(t) for 0 ≤ t ≤ log x; the prime sum samples it at t = log n</div><div class="plot" id="c-ac"></div></div>
    <div class="chart"><h4>Fourier side: where the window's mass sits</h4><div class="cap">ĝ(τ)²; shaded where k(τ) &lt; 0</div><div class="plot" id="c-ft"></div></div>
    <div class="chart"><h4>The archimedean kernel k(τ)</h4><div class="cap">k(τ) = Re ψ(¼ + iτ/2) − log π, same τ axis</div><div class="plot" id="c-k"></div></div>
    <div class="chart"><h4>The ledger at this level</h4><div class="cap">W<sub>x</sub>(g) term by term (∫g² = 1)</div><div id="ledger"></div>
      <div id="primes-t" style="margin-top:10px"></div><div class="note" id="checks"></div></div>
    <div class="chart"><h4>W<sub>x</sub> along the ladder for this shape</h4><div class="cap">the same h, stretched to fill each level x</div><div class="plot" id="c-wx"></div>
      <div class="note">One shape only. A positive curve here is not evidence for a rung: the rung needs W ≥ 0 on every photon-free window of the wider level.</div></div>
  </div>
</section>

<section id="frontier-s">
  <h2>The frontier</h2>
  <p class="lede" id="frontier-lede"></p>
  <div class="cards" id="opens"></div>
  <h3>Reformulations of the rung</h3>
  <div class="cards" id="routes"></div>
  <div id="receipt-wrap"></div>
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

// ---------- status, from dag/routes.jsonl only ----------
function badges(n){
  const x = NODE(n);
  if (!x) return '<span class="badge b-missing">not in Lean data</span>';
  let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests" title="${esc(x.ro.join(', '))}">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>';
  return s;
}
const statusWord = n => { const x = NODE(n); return !x ? 'not in Lean data' : x.o ? 'open' : x.ro.length ? 'sealed, rests on ' + x.ro.map(short).join(', ') : 'sealed'; };
const lname = n => `<a class="mono" href="${vlink(n)}">${esc(n)}</a>`;

// ---------- the numbers behind the ladder ----------
const LOG = Math.log;
function vonM(n){ for (let p = 2; p * p <= n; p++) if (n % p === 0){ let m = n; while (m % p === 0) m /= p; return m === 1 ? LOG(p) : 0; } return n >= 2 ? LOG(n) : 0; }
function ppName(n){ for (let p = 2; p <= n; p++) if (n % p === 0){ let m = n, k = 0; while (m % p === 0){ m /= p; k++; } return k === 1 ? String(p) : p + '<sup>' + k + '</sup>'; } return String(n); }
const frontierTop = () => D.frontier.reduce((m, f) => Math.max(m, f.x), 1);
const CORE = 'RH.Stitch.TransferStep.widen_core';
function rungStatus(n){ // rung n -> n+1 is sealed when a sealed level statement reaches n+1; else it is the core's status
  if (frontierTop() >= n + 1) return 'sealed';
  const c = NODE(CORE); return !c ? 'missing' : c.o ? 'open' : 'sealed';
}

// ---------- numerics: digamma, the window, the Weil form ----------
const LNPI = Math.log(Math.PI);
function digammaRe(x, y){            // Re ψ(x + iy): shift to Re z ≥ 12, then the Stirling series
  let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2;
  let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i;
  for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; }
  return re + acc;
}
const kArch = t => digammaRe(0.25, t / 2) - LNPI;
const K_ZERO = (() => { let lo = 0, hi = 20; for (let i = 0; i < 70; i++){ const m = (lo + hi) / 2; if (kArch(m) < 0) lo = m; else hi = m; } return lo; })();

function makeWindow(x, om){
  const a = Math.log(x) / 2;
  const hf = w => { const u = w / a; if (Math.abs(u) >= 1) return 0; return Math.exp(-1 / (1 - u * u)) * Math.cos(om * w); };
  const gf = w => {
    const u = w / a; if (Math.abs(u) >= 1) return 0;
    const q = 1 - u * u, f = Math.exp(-1 / q), f1 = f * (-2 * u / (q * q)), f2 = f * (4 * u * u / (q ** 4) - 2 / (q * q) - 8 * u * u / (q ** 3));
    const c = Math.cos(om * w), s = Math.sin(om * w);
    return f * c / 4 - (f2 / (a * a) * c + 2 * f1 / a * (-om * s) - om * om * f * c);
  };
  return {a, hf, gf};
}
function weil(x, om, opt){
  opt = opt || {};
  const {a, hf, gf} = makeWindow(x, om), M = opt.M || 400, dw = a / M;
  const H = new Float64Array(M + 1), G = new Float64Array(M + 1);
  for (let j = 0; j <= M; j++){ H[j] = hf(j * dw); G[j] = gf(j * dw); }
  let g2 = 0, m0 = 0;
  for (let j = 0; j <= M; j++){ const wt = j === 0 ? 1 : 2; g2 += wt * G[j] * G[j]; m0 += wt * G[j] * Math.cosh(j * dw / 2); }
  g2 *= dw; m0 *= dw;
  const sc = 1 / Math.sqrt(g2);
  // ĝ = (τ² + ¼) ĥ on a τ grid scaled to the window (alias-free: 2πM/a ≫ τ_max)
  const dt = Math.min(0.04 / a, opt.dtMax || 0.25), Tm = (320 + om * a) / a;
  let NT = Math.ceil(Tm / dt); if (NT % 2) NT++;
  const tau = new Float64Array(NT + 1), gh2 = new Float64Array(NT + 1);
  let arch = 0, planch = 0;
  for (let i = 0; i <= NT; i++){
    const t = i * dt, th = t * dw, c1 = Math.cos(th);
    let s = 0.5 * H[0], cm = 1, cc = c1;
    for (let j = 1; j <= M; j++){ s += H[j] * cc; const cn = 2 * c1 * cc - cm; cm = cc; cc = cn; }
    const gh = (t * t + 0.25) * 2 * s * dw * sc, v = gh * gh, w = (i === 0 || i === NT) ? 1 : (i % 2 ? 4 : 2);
    tau[i] = t; gh2[i] = v; arch += w * v * kArch(t); planch += w * v;
  }
  arch *= dt / 3 / Math.PI; planch *= dt / 3;
  const A = t => { if (t >= 2 * a) return 0; let s = 0; for (let j = -M; j <= M; j++){ const w = j * dw; s += gf(w) * gf(w + t); } return s * dw * sc * sc; };
  const terms = [];
  let comb = 0;
  for (let n = 2; n <= Math.floor(x + 1e-12); n++){
    const L = vonM(n); if (!L) continue;
    const t = Math.log(n), av = t >= 2 * a - 1e-12 ? 0 : A(t);
    comb += L / Math.sqrt(n) * av; terms.push({n, L, t, av, edge: t >= 2 * a - 1e-12});
  }
  const M0 = m0 * sc;
  return {x, om, a, sc, M0, photon: 2 * M0 * M0, arch, prime: -2 * comb, W: 2 * M0 * M0 + arch - 2 * comb,
          planchErr: planch / Math.PI - 1, terms, tau, gh2, A, gf, hf, dt};
}

// ---------- tooltip ----------
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; moveTip(ev); }
function moveTip(ev){ const pad = 14, r = tip.getBoundingClientRect(); let L = ev.clientX + pad, T = ev.clientY + pad;
  if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => {
  const el = ev.target.closest && ev.target.closest('[data-tip]');
  if (el) showTip(el.getAttribute('data-tip'), ev); else if (!ev.target.closest('.plot')) hideTip();
});

// ---------- the ladder ----------
let XNOW = 3;
function renderLadder(){
  const box = $('ladder'), W = Math.max(320, box.clientWidth), narrow = W < 640;
  const XMAX = narrow ? 8 : 13, padL = 14, padR = 14, H = 250;
  const sx = v => padL + (v - 1) / (XMAX - 1) * (W - padL - padR);
  const yStick0 = 104, stickH = 78, yBar = 128, barH = 40;
  const lam = n => vonM(n) / Math.sqrt(n);
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Ladder of levels x from 1 to ${XMAX}">`;
  s += `<defs><pattern id="hatch" patternUnits="userSpaceOnUse" width="7" height="7" patternTransform="rotate(45)">
        <rect width="7" height="7" style="fill:var(--open-bg)"/><line x1="0" y1="0" x2="0" y2="7" style="stroke:var(--open);stroke-width:1.4;opacity:.45"/></pattern></defs>`;
  // prime powers: sticks at x = n, height Λ(n)/√n (max over n is log(e²)/e ≈ 0.736)
  for (let n = 2; n <= XMAX; n++){
    const L = vonM(n); if (!L) continue;
    const h = lam(n) / 0.74 * stickH, X = sx(n);
    const t = `<b>n = ${n} = ${ppName(n)}</b><br>Λ(n) = log ${ppName(n).replace(/<sup>.*<\/sup>/, '')} = ${L.toFixed(3)}, weight Λ(n)/√n = ${lam(n).toFixed(3)}<br>Enters the prime sum once the level passes x = ${n} (at x = ${n} it sits on the edge, where A<sub>g</sub> = 0).`;
    s += `<g data-tip="${esc(t)}" style="cursor:default"><rect x="${X - 8}" y="${yStick0 - stickH - 16}" width="16" height="${stickH + 18}" fill="transparent"/>
          <line x1="${X}" x2="${X}" y1="${yStick0}" y2="${yStick0 - h}" style="stroke:var(--prime);stroke-width:3;stroke-linecap:round"/>
          <text x="${X}" y="${yStick0 - h - 6}" text-anchor="middle" class="lbl">${ppName(n).replace(/<sup>(\d+)<\/sup>/, (m, k) => '^' + k)}</text></g>`;
  }
  s += `<text x="${padL}" y="14" class="lbl muted">prime powers n ≤ x enter W<sub>x</sub> with weight Λ(n)/√n</text>`.replace(/<\/?sub>/g, '');
  // track background
  s += `<rect x="${sx(1)}" y="${yBar}" width="${sx(XMAX) - sx(1)}" height="${barH}" rx="8" style="fill:var(--soft)"/>`;
  // rungs n -> n+1
  for (let n = 2; n < XMAX; n++){
    const st = rungStatus(n), x0 = sx(n) + 1, x1 = sx(n + 1) - 1, L = vonM(n);
    const enters = L ? `The term at n = ${n} = ${ppName(n)} becomes live: Λ(${n})/√${n} · A<sub>g</sub>(log ${n}).` : `No new term: Λ(${n}) = 0. The window still widens, from ½ log ${n} to ½ log ${n + 1}.`;
    const t = `<b>Rung ${n} → ${n + 1}</b><br>From W ≥ 0 on photon-free windows of level ${n}, get it on the wider level-${n + 1} windows. ${enters}<br><span class="mono">${esc(CORE)}</span> · ${esc(statusWord(CORE))}<br><i>Click: open level ${n + 1} in the explorer.</i>`;
    const fill = st === 'sealed' ? 'fill:var(--sealed-bg);stroke:var(--sealed)' : 'fill:url(#hatch);stroke:var(--open)';
    s += `<g data-tip="${esc(t)}" data-rung="${n}" style="cursor:pointer"><rect x="${x0}" y="${yBar + 2}" width="${x1 - x0}" height="${barH - 4}" rx="6" style="${fill};stroke-width:1.3"/>`;
    if (x1 - x0 > 46) s += `<text x="${(x0 + x1) / 2}" y="${yBar + barH / 2 + 4}" text-anchor="middle" class="lbl" style="font-size:11px">${n}→${n + 1}</text>`;
    s += `<text x="${(x0 + x1) / 2}" y="${yBar + barH + 16}" text-anchor="middle" class="lbl ${L ? '' : 'muted'}" style="font-size:11px;${L ? 'fill:var(--prime-ink)' : ''}">${L ? '+' + ppName(n).replace(/<sup>(\d+)<\/sup>/, (m, k) => '^' + k) : '·'}</text></g>`;
  }
  // sealed range (1, top]
  const top = Math.min(frontierTop(), XMAX);
  const base = D.frontier.filter(f => f.x === frontierTop()).map(f => f.n);
  const tb = `<b>Sealed: every 1 &lt; x ≤ ${fmtLevel(frontierTop())}</b><br>W<sub>x</sub>(g) ≥ 0 on every photon-free level-x window. The prime sum is 0 here: log 2 is the edge of A<sub>g</sub>'s support at x = 2 (primeComb_eq_zero_of_le_two).<br>${base.map(n => '<span class="mono">' + esc(n) + '</span> · ' + esc(statusWord(n))).join('<br>')}`;
  s += `<g data-tip="${esc(tb)}"><rect x="${sx(1) + 1}" y="${yBar + 2}" width="${sx(top) - sx(1) - 2}" height="${barH - 4}" rx="6" style="fill:var(--sealed-bg);stroke:var(--sealed);stroke-width:1.5"/>`;
  s += `<text x="${(sx(1) + sx(top)) / 2}" y="${yBar + barH / 2 + 4}" text-anchor="middle" class="lbl" style="font-size:11px;fill:var(--sealed);font-weight:600">${sx(top) - sx(1) > 70 ? 'sealed' : '✓'}</text></g>`;
  // the history of the sealed range: one tick per sealed level statement
  for (const f of D.frontier){
    if (f.x > XMAX) continue;
    const X = sx(f.x), t = `<b>${f.x === 1 ? '∃ x₀ &gt; 1' : 'up to x = ' + fmtLevel(f.x)}</b><br><span class="mono">${esc(f.n)}</span> · ${esc(statusWord(f.n))}`;
    s += `<g data-tip="${esc(t)}"><rect x="${X - 6}" y="${yBar - 12}" width="12" height="14" fill="transparent"/><line x1="${X}" x2="${X}" y1="${yBar - 7}" y2="${yBar + 3}" style="stroke:var(--sealed);stroke-width:2;stroke-linecap:round"/></g>`;
  }
  // axis
  for (let v = 1; v <= XMAX; v++){
    const X = sx(v);
    s += `<g class="ax"><line x1="${X}" x2="${X}" y1="${yBar + barH + 22}" y2="${yBar + barH + 27}" style="stroke:var(--muted)"/><text x="${X}" y="${yBar + barH + 40}" text-anchor="middle">${v}</text></g>`;
  }
  s += `<text x="${(sx(1) + sx(XMAX)) / 2}" y="${yBar + barH + 58}" text-anchor="middle" class="lbl muted">level x  (a level-x window lives on |w| ≤ ½ log x)</text>`;
  // explorer marker
  if (XNOW <= XMAX){ const X = sx(XNOW); s += `<path d="M${X - 6},${yBar - 18} L${X + 6},${yBar - 18} L${X},${yBar - 9} Z" style="fill:var(--ink)"/>`; }
  s += '</svg>';
  box.innerHTML = s;
  box.querySelectorAll('[data-rung]').forEach(g => g.addEventListener('click', () => { setX(+g.getAttribute('data-rung') + 1); $('explore-s').scrollIntoView({behavior: 'smooth'}); }));
}
function fmtLevel(v){ const fr = [[7,5],[8,5],[17,10],[3,2]]; for (const [p, q] of fr) if (Math.abs(v - p / q) < 1e-12) return p + '/' + q; return Number.isInteger(v) ? String(v) : v.toFixed(3); }

// ---------- header, stats ----------
function renderTop(){
  const c = D.counts, rootN = NODE(D.root), ro = rootN ? rootN.ro : [];
  $('lede').innerHTML = `Mathlib's <span class="mono">RiemannHypothesis</span> is reached from <span class="mono">${esc(D.root)}</span>, which
    ${rootN && rootN.o ? 'is itself open.' : ro.length ? `rests on ${ro.length} open statement${ro.length > 1 ? 's' : ''}: ${ro.map(n => lname(n)).join(', ')}. Every <span class="mono">sorryAx</span> in <span class="mono">FinalCheck</span> comes from ${ro.length > 1 ? 'them' : 'it'}.` : 'rests on no open statement.'}
    The picture: a sealed base of levels, then one rung per integer, all covered by ${ro.length === 1 ? 'that one statement' : 'those statements'}.`;
  const top = frontierTop();
  $('stats').innerHTML = [
    [c.statements, 'frozen statements'], [c.doors, 'doors (routes to RH)'], [c.equiv, 'equivalences with RH'],
    [c.open, 'open statements', true], [ro.length, 'open on the live path', true], ['1 < x ≤ ' + fmtLevel(top), 'sealed levels'],
  ].map(([v, l, hot]) => `<div class="stat${hot ? ' hot' : ''}"><b>${esc(v)}</b><span>${esc(l)}</span></div>`).join('');
}

// ---------- the chain ----------
function nodeBox(n, title, math, side, defn){
  // n: a frozen statement (badges from Lean); or null with defn: a Lean definition (a property, no status of its own)
  const x = n ? NODE(n) : null;
  const tail = n ? `<div class="n"><a href="${vlink(n)}">${esc(n)}</a></div>`
    : `<div class="n">definition <span>${esc(defn)}</span>: a property, not a statement; it has no status of its own</div>`;
  return `<div class="node${x && x.o ? ' open' : ''}"><div class="t">${title} ${n ? badges(n) : ''}</div>${math ? `<div class="m">${math}</div>` : ''}
    ${tail}${side ? `<div class="side">${side}</div>` : ''}</div>`;
}
const via = (n, text) => `<div class="via"><span class="arrow">⇑</span><span>${text}</span><span class="vn"><a href="${vlink(n)}">${esc(short(n))}</a> · ${badges(n)}</span></div>`;
const fact = (n, text) => `<div>${text} <a class="mono" style="font-size:11.5px" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}</div>`;
function renderSpine(){
  let s = '';
  s += nodeBox('RH.riemann_hypothesis', 'RiemannHypothesis', 'every zero of ζ other than the trivial ones and s = 1 has Re s = ½');
  s += via('RH.riemann_hypothesis_of_zeta_ne_zero', '(∀ s, ½ &lt; Re s → ζ(s) ≠ 0) ⇒ RiemannHypothesis');
  s += nodeBox('RH.zeta_ne_zero_of_half_lt_re', 'No zeros right of the line', '½ &lt; Re s ⇒ ζ(s) ≠ 0');
  s += via('RH.Stitch.riemannHypothesis_of_widen_core', 'the stitch: the core at every rung n ≥ 2 ⇒ RiemannHypothesis');
  s += nodeBox(null, 'Photon-free positivity at every level',
      'W<sub>x</sub>(g) ≥ 0 for every x &gt; 1 and every level-x window g with M₀(g) = 0',
      fact('RH.Thesis.PhotonFree.photonFree_iff_rh', 'equivalent to RH (thesis form):') + fact('RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree', 'gives ζ(s) ≠ 0 for ½ &lt; Re s:'),
      'RH.Thesis.PhotonFree.PhotonFreePositivity');
  s += via('RH.Thesis.Transfer.photonFree_of_base_and_transfer', 'base on (1, 2] plus a step x → [x, x + 1] ⇒ photon-free positivity');
  s += `<div class="fork"><div class="col">` +
    nodeBox('RH.Stitch.B2.photonFree_le_two', 'Base: every level 1 &lt; x ≤ 2', 'W<sub>x</sub>(g) ≥ 0 on photon-free level-x windows',
      fact('RH.Stitch.B2.primeComb_eq_zero_of_le_two', 'no prime term up to x = 2:') + fact('RH.Thesis.CC.archKernel_zero_gt2', 'k(0) &gt; −5.39:') + fact('RH.Thesis.CC.plancherel_window', 'Plancherel ∫ĝ² = π∫g²:')) +
    `</div><div class="col">` +
    nodeBox('RH.Stitch.TransferStep.transfer_step_of_widen_core', 'Step: x → y ≤ x + 1', 'x ≥ 2, PFLevel x, x ≤ y ≤ x + 1 ⇒ PFLevel y (from the core)') +
    `<div class="via"><span class="arrow">⇑</span><span>needs, for every n ≥ 2</span></div>` +
    nodeBox(CORE, 'The core at rung n', 'n ≥ 2, PFLevel n, g a level-(n+1) window, M₀(g) = 0 ⇒ W<sub>n</sub>(g) ≥ 0',
      fact('RH.Stitch.TransferStep.widen_core_iff', 'the core at n ⟺ PFLevel (n + 1):') +
      fact('RH.ConnectLeeYang.widen_core_iff_riemannHypothesis', 'the core at every n ⟺ RiemannHypothesis:') +
      fact('RH.Stitch.TransferStep.weilForm_succ_eq', 'W<sub>n+1</sub>(g) = W<sub>n</sub>(g) on level-(n+1) windows (the prime n + 1 sits on the edge):')) +
    `</div></div>`;
  $('spine').innerHTML = s;
}

// ---------- small chart kit (one y-axis per chart) ----------
function niceTicks(lo, hi, n){
  const span = hi - lo || 1, step0 = span / n, p = Math.pow(10, Math.floor(Math.log10(step0))), e = step0 / p;
  const step = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = [];
  for (let v = Math.ceil(lo / step) * step; v <= hi + 1e-12; v += step) out.push(+v.toPrecision(12));
  return out;
}
const fmtT = v => Math.abs(v) >= 1000 || (Math.abs(v) < 0.01 && v !== 0) ? v.toExponential(1) : +v.toPrecision(3) + '';
function chart(el, o){
  // o: {x:[lo,hi], y:[lo,hi], series:[{pts:[[x,y]], style, name}], bands:[{x0,x1,label}], vlines:[{x,label,style}],
  //     sticks:[{x,y,label,tip}], xlab, h, readout(x) -> html}
  const W = Math.max(260, el.clientWidth), H = o.h || 190, m = {l: 44, r: 12, t: 10, b: 30};
  const sx = v => m.l + (v - o.x[0]) / (o.x[1] - o.x[0]) * (W - m.l - m.r);
  const sy = v => m.t + (1 - (v - o.y[0]) / (o.y[1] - o.y[0])) * (H - m.t - m.b);
  let s = `<svg viewBox="0 0 ${W} ${H}" height="${H}">`;
  for (const b of o.bands || []){ const x0 = sx(Math.max(b.x0, o.x[0])), x1 = sx(Math.min(b.x1, o.x[1])); if (x1 > x0){
    s += `<rect x="${x0}" y="${m.t}" width="${x1 - x0}" height="${H - m.t - m.b}" style="fill:var(--band)"/>`;
    if (b.label) s += `<text x="${x0 + 4}" y="${m.t + 12}" class="lbl muted" style="font-size:10.5px">${b.label}</text>`; } }
  const yt = niceTicks(o.y[0], o.y[1], 4), xt = niceTicks(o.x[0], o.x[1], Math.max(3, Math.floor(W / 80)));
  s += '<g class="ax">';
  for (const v of yt){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${fmtT(v)}</text>`; }
  for (const v of xt){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${fmtT(v)}</text>`; }
  s += '</g>';
  if (o.y[0] < 0 && o.y[1] > 0) s += `<line class="zero" x1="${m.l}" x2="${W - m.r}" y1="${sy(0)}" y2="${sy(0)}"/>`;
  if (o.xlab) s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${o.xlab}</text>`;
  for (const v of o.vlines || []){ const X = sx(v.x); if (X < m.l - 1 || X > W - m.r + 1) continue;
    s += `<line x1="${X}" x2="${X}" y1="${m.t}" y2="${H - m.b}" style="${v.style || 'stroke:var(--muted);stroke-dasharray:3 3'}"/>`;
    if (v.label) s += `<text x="${X + (v.anchor === 'end' ? -4 : 4)}" y="${m.t + (v.dy || 22)}" text-anchor="${v.anchor || 'start'}" class="lbl muted" style="font-size:10.5px">${v.label}</text>`; }
  for (const se of o.series || []){
    if (!se.pts.length) continue;
    let d = ''; for (let i = 0; i < se.pts.length; i++){ const [a, b] = se.pts[i]; d += (i ? 'L' : 'M') + sx(a).toFixed(1) + ',' + sy(Math.max(o.y[0], Math.min(o.y[1], b))).toFixed(1); }
    if (se.area){ const z = sy(Math.max(o.y[0], 0)); s += `<path d="${d}L${sx(se.pts[se.pts.length - 1][0])},${z}L${sx(se.pts[0][0])},${z}Z" style="${se.area}"/>`; }
    s += `<path d="${d}" style="fill:none;stroke-width:2;stroke-linejoin:round;${se.style}"/>`;
    for (const p of se.dots || []) s += `<circle cx="${sx(p[0])}" cy="${sy(p[1])}" r="4" style="${se.dotStyle || se.style};stroke:var(--panel);stroke-width:2"/>`;
    if (se.label){ const [a, b] = se.pts[se.pts.length - 1]; s += `<text x="${sx(a) - 4}" y="${sy(b) - 8}" text-anchor="end" class="lbl">${se.label}</text>`; }
  }
  for (const k of o.sticks || []){ const X = sx(k.x), Y0 = sy(0), Y = sy(k.y);
    s += `<g data-tip="${esc(k.tip || '')}"><rect x="${X - 7}" y="${m.t}" width="14" height="${H - m.t - m.b}" fill="transparent"/>
      <line x1="${X}" x2="${X}" y1="${m.t + 14}" y2="${H - m.b}" style="stroke:var(--prime);stroke-width:1.3;${k.ghost ? 'stroke-dasharray:2 3;opacity:.7' : ''}"/>
      ${k.ghost ? '' : `<circle cx="${X}" cy="${Y}" r="4.5" style="fill:var(--prime);stroke:var(--panel);stroke-width:2"/>`}
      <text x="${X}" y="${m.t + 10}" text-anchor="middle" class="lbl" style="font-size:10.5px;fill:var(--prime-ink)">${k.label}</text></g>`; }
  s += `<line class="xh" x1="0" x2="0" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--muted);stroke-width:1;display:none"/></svg>`;
  el.innerHTML = s;
  if (o.readout){
    const svg = el.querySelector('svg'), xh = svg.querySelector('.xh');
    svg.addEventListener('pointermove', ev => {
      if (ev.target.closest('[data-tip]')) { xh.style.display = 'none'; return; }
      const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width;
      if (px < m.l || px > W - m.r){ xh.style.display = 'none'; hideTip(); return; }
      const xv = o.x[0] + (px - m.l) / (W - m.l - m.r) * (o.x[1] - o.x[0]);
      xh.setAttribute('x1', px); xh.setAttribute('x2', px); xh.style.display = '';
      showTip(o.readout(xv), ev);
    });
    svg.addEventListener('pointerleave', () => { xh.style.display = 'none'; hideTip(); });
  }
}

// ---------- the explorer ----------
let OM = 0, CUR = null;
function nearestIdx(arr, v){ let lo = 0, hi = arr.length - 1; while (hi - lo > 1){ const mid = (lo + hi) >> 1; if (arr[mid] < v) lo = mid; else hi = mid; } return (v - arr[lo] < arr[hi] - v) ? lo : hi; }
function renderExplorer(){
  const r = weil(XNOW, OM); CUR = r;
  $('xv').textContent = XNOW.toFixed(2); $('av').textContent = r.a.toFixed(3); $('wv').textContent = OM.toFixed(1);
  // window
  const NP = 240, wpts = [], hpts = [];
  let gmax = 0, hmax = 0;
  for (let i = 0; i <= NP; i++){ const w = -r.a + 2 * r.a * i / NP; const gv = r.gf(w) * r.sc; wpts.push([w, gv]); gmax = Math.max(gmax, Math.abs(gv)); hpts.push([w, r.hf(w)]); hmax = Math.max(hmax, Math.abs(r.hf(w))); }
  const hs = hpts.map(([w, v]) => [w, v / (hmax || 1) * gmax * 0.9]);
  const pad = r.a * 0.12;
  chart($('c-win'), {x: [-r.a - pad, r.a + pad], y: [-gmax * 1.1, gmax * 1.15], xlab: 'w', h: 180,
    series: [{pts: hs, style: 'stroke:var(--muted);stroke-dasharray:4 4;stroke-width:1.5'}, {pts: wpts, style: 'stroke:var(--ink)'}],
    vlines: [{x: -r.a, label: '−½ log x'}, {x: r.a, label: '½ log x', anchor: 'end'}],
    readout: w => `w = ${w.toFixed(3)}<br>g(w) = ${(r.gf(w) * r.sc).toFixed(4)}`});
  // autocorrelation and the primes
  const L = 2 * r.a, apts = [];
  let amax = 0; for (let i = 0; i <= 160; i++){ const t = L * i / 160, v = r.A(t); apts.push([t, v]); amax = Math.max(amax, Math.abs(v)); }
  let amin = Math.min(0, ...apts.map(p => p[1]));
  const sticks = r.terms.map(tm => ({x: tm.t, y: tm.av, label: String(tm.n),
    tip: `<b>n = ${tm.n} = ${ppName(tm.n)}</b><br>A<sub>g</sub>(log ${tm.n}) = ${tm.av.toFixed(4)}${tm.edge ? ' (on the edge: zero)' : ''}<br>contribution −2·Λ/√n·A = ${(-2 * tm.L / Math.sqrt(tm.n) * tm.av).toFixed(4)}`}));
  let nn = Math.floor(XNOW) + 1; while (!vonM(nn)) nn++;
  const nextLbl = `next: ${nn} enters past x = ${nn}`;
  chart($('c-ac'), {x: [0, Math.max(L, Math.log(nn)) * 1.04], y: [amin * 1.15 - 0.02 * amax, amax * 1.12], xlab: 't', h: 180,
    series: [{pts: apts, style: 'stroke:var(--ink)'}],
    vlines: [{x: L, label: 'log x: edge, A = 0', anchor: 'end', dy: 34}],
    sticks: sticks.concat([{x: Math.log(nn), y: 0, label: String(nn), ghost: true, tip: esc(nextLbl)}]),
    readout: t => `t = ${t.toFixed(3)}  (e<sup>t</sup> = ${Math.exp(t).toFixed(2)})<br>A<sub>g</sub>(t) = ${r.A(t).toFixed(4)}`});
  // Fourier side: show τ up to where 99.5% of ∫ĝ² lies
  let tot = 0; for (const v of r.gh2) tot += v; let acc = 0, t995 = r.tau[r.tau.length - 1];
  for (let i = 0; i < r.gh2.length; i++){ acc += r.gh2[i]; if (acc >= 0.995 * tot){ t995 = r.tau[i]; break; } }
  const TV = Math.max(16, Math.min(t995 * 1.1, r.tau[r.tau.length - 1]));
  const step = Math.max(1, Math.floor(r.tau.length * (TV / r.tau[r.tau.length - 1]) / 400));
  const fpts = [], kpts = []; let fmax = 0;
  for (let i = 0; i < r.tau.length && r.tau[i] <= TV; i += step){ fpts.push([r.tau[i], r.gh2[i]]); fmax = Math.max(fmax, r.gh2[i]); }
  for (let i = 0; i <= 300; i++){ const t = TV * i / 300; kpts.push([t, kArch(t)]); }
  const band = [{x0: 0, x1: K_ZERO, label: 'k &lt; 0'}];
  const ro = t => { const i = nearestIdx(r.tau, t); return `τ = ${t.toFixed(2)}<br>ĝ(τ)² = ${r.gh2[i].toExponential(3)}<br>k(τ) = ${kArch(t).toFixed(3)}`; };
  chart($('c-ft'), {x: [0, TV], y: [0, fmax * 1.12], xlab: 'τ', h: 170, bands: band,
    series: [{pts: fpts, style: 'stroke:var(--ink);stroke-width:1.6', area: 'fill:var(--ink);opacity:.08'}], readout: ro});
  const kmin = kArch(0), kmax = kArch(TV);
  chart($('c-k'), {x: [0, TV], y: [Math.min(kmin, -1) * 1.1, Math.max(kmax, 1) * 1.15], xlab: 'τ', h: 170, bands: band,
    series: [{pts: kpts, style: 'stroke:var(--arch)', label: ''}],
    vlines: [{x: K_ZERO, label: 'k = 0 at τ ≈ ' + K_ZERO.toFixed(2), style: 'stroke:var(--arch);stroke-dasharray:2 3', dy: 46}], readout: ro});
  // ledger
  const rows = [['photon 2M₀²', r.photon, 'var(--muted)'], ['archimedean', r.arch, 'var(--arch)'], ['primes', r.prime, 'var(--prime)']];
  const big = Math.max(Math.abs(r.arch), Math.abs(r.prime), Math.abs(r.W), 1e-9);
  const bar = (v, col) => { const w = Math.abs(v) / big * 50; return `<div class="bar"><span style="left:${v >= 0 ? 50 : 50 - w}%;width:${Math.max(w, 0.4)}%;background:${col}"></span><span style="left:50%;width:1px;background:var(--muted)"></span></div>`; };
  const f4 = v => (v >= 0 ? '+' : '−') + Math.abs(v).toFixed(4);
  $('ledger').innerHTML = `<div class="ledger">${rows.map(([l, v, c]) => `<div>${l}</div>${bar(v, c)}<div class="v">${f4(v)}</div>`).join('')}
    <div class="sep"></div><div class="tot">W<sub>x</sub>(g)</div>${bar(r.W, 'var(--ink)')}<div class="v tot">${f4(r.W)}</div></div>`;
  $('primes-t').innerHTML = r.terms.length ? `<table><thead><tr><th>n</th><th>Λ(n)/√n</th><th>A<sub>g</sub>(log n)</th><th>−2·Λ/√n·A</th></tr></thead><tbody>${r.terms.map(tm =>
    `<tr><td>${ppName(tm.n)}${tm.edge ? ' <span style="color:var(--muted)">(edge)</span>' : ''}</td><td>${(tm.L / Math.sqrt(tm.n)).toFixed(4)}</td><td>${tm.av.toFixed(4)}</td><td>${(-2 * tm.L / Math.sqrt(tm.n) * tm.av).toFixed(4)}</td></tr>`).join('')}</tbody></table>`
    : '<div class="note">No prime power n ≤ x: the prime sum is empty.</div>';
  $('checks').innerHTML = `Checks on this computation: M₀(g) = ${r.M0.toExponential(1)} · Plancherel ∫ĝ² = π∫g² to ${Math.abs(r.planchErr).toExponential(1)} ·
    k(0) = ${kArch(0).toFixed(5)} (Lean: −5.39 &lt; k(0), ${badges('RH.Thesis.CC.archKernel_zero_gt2')}).`;
  renderWx();
}
// W_x along the ladder for the current shape, computed in chunks and cached per ω
const WX = {};
let wxToken = 0;
function renderWx(){
  const key = OM.toFixed(1), xs = [];
  for (let x = 1.1; x <= 13.0001; x += 0.1) xs.push(+x.toFixed(2));
  if (!WX[key]) WX[key] = {pts: []};
  const C = WX[key];
  const draw = () => {
    const pts = C.pts, ys = pts.map(p => p[1]);
    const lo = Math.min(0, ...ys, 0), hi = Math.max(0.1, ...ys);
    const vl = []; for (let n = 2; n <= 13; n++) if (vonM(n)) vl.push({x: n, style: 'stroke:var(--prime);stroke-width:1;opacity:.45'});
    vl.push({x: XNOW, style: 'stroke:var(--ink);stroke-width:1.5', label: 'x = ' + XNOW.toFixed(2), dy: 30, anchor: XNOW > 10 ? 'end' : 'start'});
    chart($('c-wx'), {x: [1, 13], y: [lo - 0.05 * (hi - lo), hi * 1.1], xlab: 'level x (pink lines: prime powers)', h: 190, vlines: vl,
      bands: frontierTop() > 1 ? [{x0: 1, x1: frontierTop(), label: 'sealed levels'}] : [],
      series: [{pts, style: 'stroke:var(--ink)'}],
      readout: x => { if (!pts.length) return 'computing…'; const i = nearestIdx(pts.map(p => p[0]), x); return `x = ${pts[i][0].toFixed(2)}<br>W<sub>x</sub>(g) = ${pts[i][1].toFixed(4)}`; }});
  };
  draw();
  if (C.pts.length >= xs.length) return;
  const tok = ++wxToken;
  const step = () => {
    if (tok !== wxToken) return;
    const t0 = performance.now();
    while (C.pts.length < xs.length && performance.now() - t0 < 30){ const x = xs[C.pts.length]; C.pts.push([x, weil(x, OM, {M: 240}).W]); }
    draw();
    if (C.pts.length < xs.length) setTimeout(step, 0);
  };
  setTimeout(step, 0);
}
let rafX = 0;
function setX(v){ XNOW = Math.max(1.1, Math.min(13, v)); $('xs').value = XNOW; renderLadder(); cancelAnimationFrame(rafX); rafX = requestAnimationFrame(renderExplorer); }
$('xs').addEventListener('input', e => setX(+e.target.value));
$('ws').addEventListener('input', e => { OM = +e.target.value; cancelAnimationFrame(rafX); rafX = requestAnimationFrame(renderExplorer); });
$('presets').innerHTML = [[1.5, 'x = 1.5: inside the base'], [2, 'x = 2: prime 2 on the edge'], [3, 'x = 3: prime 2 inside'], [5, 'x = 5'], [8, 'x = 8'], [12, 'x = 12']]
  .map(([v, l]) => `<button class="btn" data-x="${v}">${l}</button>`).join('');
$('presets').addEventListener('click', e => { const b = e.target.closest('[data-x]'); if (b) setX(+b.dataset.x); });

// ---------- the frontier ----------
function renderFrontier(){
  const c = D.counts, rootN = NODE(D.root), ro = new Set(rootN ? rootN.ro : []);
  $('frontier-lede').innerHTML = `Every open statement in the DAG (${D.opens.length}). The ${ro.size === 1 ? 'one' : ro.size} the root reaches ${ro.size === 1 ? 'is' : 'are'} outlined;
    the others are routes or inputs not on the live path.`;
  const order = D.opens.slice().sort((a, b) => (ro.has(b.n) - ro.has(a.n)) || a.n.localeCompare(b.n));
  $('opens').innerHTML = order.map(o => { const x = NODE(o.n);
    return `<div class="card ocard${ro.has(o.n) ? ' live' : ''}"><div>${badges(o.n)}${ro.has(o.n) ? '<span class="badge b-rests">the root rests on it</span>' : ''}</div>
      <div class="nm" style="margin-top:6px"><a href="${vlink(o.n)}">${esc(o.n)}</a></div>
      ${o.en ? `<div class="en">${esc(o.en)}</div>` : ''}
      <div class="cc">${esc((x.h.length ? x.h.join(' ') + '\n' : '') + '⊢ ' + x.c)}</div></div>`; }).join('');
  const R = [
    ['RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic', 'One certificate per rung: a RungMagic n (the level-n kernel plus far cosines and a photon multiple, pointwise ≥ 0) for every n ≥ 2 gives RH.',
      [['RH.ZQSwitch.Rung.widen_core_of_rungMagic', 'RungMagic n ⇒ the core at n']]],
    ['RH.ZQSwitch.OneWindow.widen_core_of_bddBelow', 'Any lower bound: if W<sub>n</sub> is bounded below on level-(n+1) windows with M₀ = 1, the core at n holds.', []],
    ['RH.RungRoute.riemannHypothesis_of_rungMaps', 'The rung kernel realised as a Gram kernel, RungMap D, for every D ∈ (2, 4] gives RH. RungMap D holds exactly when every zero has Re ρ ≤ D/4.',
      [['RH.RungRoute.rungMap_four', 'RungMap 4 (Re ρ ≤ 1)'], ['RH.RungRoute.rungMap_all', 'RungMap D for all D ∈ (2, 4]'], ['RH.RungRoute.rungMap_of_zeroFree', 'zero-free to D/4 ⇒ RungMap D'], ['RH.RungRoute.zeroFree_of_rungMap', 'RungMap D ⇒ zero-free to D/4']]],
    ['RH.Hammer.WeilCohnElkies.pfLevel_of_magicD', 'A decaying cosine density at level x (WeilMagicD x) gives PFLevel x.', []],
  ];
  $('routes').innerHTML = R.map(([n, txt, subs]) => `<div class="card route"><div class="row">${badges(n)}<a class="mono" href="${vlink(n)}">${esc(short(n))}</a></div>
    <div style="font-size:14px">${txt}</div>${subs.map(([m, t]) => `<div class="row" style="font-size:13px;color:var(--muted)">${badges(m)}<span>${t}</span> <a class="mono" style="font-size:11.5px" href="${vlink(m)}">${esc(short(m))}</a></div>`).join('')}</div>`).join('');
  const rc = D.receipt;
  if (rc && rc.rows.length){
    $('receipt-wrap').innerHTML = `<h3>The latest attempt at rung 2</h3><div class="grid2"><div class="chart"><h4>RungMagic 2: best margin ε found by the LP search</h4>
      <div class="cap">a certificate needs ε &gt; 0; verdict as registered: <b>${esc(rc.verdict)}</b></div><div class="plot" id="c-rc"></div>
      <div class="note">Receipt <span class="mono">${esc(rc.path)}</span>. Dashed: control with the prime-2 weight × 1.01.${rc.ceiling ? ` By duality no margin above λ(3) ≈ ${rc.ceiling.toExponential(3)} is possible.` : ''}
      The receipt reads the negative as a limit of this formulation (finitely many cosines, ℓ¹ tail cap), not of the rung.</div></div>
      <div class="chart"><h4>The numbers</h4><table><thead><tr><th>size</th><th>T</th><th>ε (ζ)</th><th>ε (control)</th></tr></thead><tbody>${rc.rows.map(w =>
        `<tr><td>${w.size}</td><td>${w.T}</td><td>${w.zeta == null ? '—' : w.zeta.toFixed(4)}</td><td>${w.control == null ? '—' : w.control.toFixed(4)}</td></tr>`).join('')}</tbody></table></div></div>`;
    const z = rc.rows.filter(w => w.zeta != null).map(w => [w.T, w.zeta]), cz = rc.rows.filter(w => w.control != null).map(w => [w.T, w.control]);
    const ys = z.concat(cz).map(p => p[1]), Ts = rc.rows.map(w => w.T);
    chart($('c-rc'), {x: [Math.min(...Ts) - 5, Math.max(...Ts) + 8], y: [Math.min(...ys) * 1.15, 0.06], xlab: 'T (τ range of the search)', h: 190,
      series: [{pts: cz, style: 'stroke:var(--muted);stroke-dasharray:5 4', dots: cz, dotStyle: 'fill:var(--muted)'}, {pts: z, style: 'stroke:var(--ink)', dots: z, dotStyle: 'fill:var(--ink)', label: 'ζ'}],
      vlines: [], readout: T => { const i = nearestIdx(Ts, T), w = rc.rows[i]; return `T = ${w.T}<br>ε (ζ) = ${w.zeta}<br>ε (control) = ${w.control}`; }});
    const svg = $('c-rc').querySelector('svg');
    if (svg){ const t = document.createElementNS('http://www.w3.org/2000/svg', 'text'); t.setAttribute('class', 'lbl muted'); t.setAttribute('x', '50'); t.setAttribute('y', '22'); t.setAttribute('style', 'font-size:10.5px'); t.textContent = 'ε = 0: a certificate would sit above this line'; svg.appendChild(t); }
  }
  $('foot').innerHTML = `Generated by <span class="mono">scripts/mathview.py</span> from <span class="mono">dag/routes.jsonl</span> (every status and Lean statement) and the receipt above; the one-line glosses are fixed text keyed to frozen names.
    The explorer's numbers are float64 in this browser for one window: an illustration of the definitions, not a receipt and not a status. Statuses come only from Lean; the proof's status is <span class="mono">lake build FinalCheck</span>.`;
}

renderTop(); renderLadder(); renderSpine(); renderFrontier(); setX(3);
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(() => { renderLadder(); renderExplorer(); renderFrontier(); }, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
