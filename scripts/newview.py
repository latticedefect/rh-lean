#!/usr/bin/env python3
"""scripts/newview.py — write dag/viewer/new.html: the Lean of 2026-11-20 and 11-21, read off Lean's own output.

Tom 2026-11-21: "all the new work can we go throught the viewer and upadet the notebook and vissulizations please", "I want
to make sure that its aligned with the lean every graph which we know to be true".

Every row, count, edge and badge on the page is read from dag/intake_graph.jsonl (written by scripts/intake_graph.py from the
compiled intake modules: each theorem's hypotheses, conclusion, dependencies and axiom line as Lean prints them) and
dag/routes.jsonl (the sealed statements). The modules are those whose source lies in intake/raw/plans_2026-11-20/ or
plans_2026-11-21/. A theorem is counted as proved when its axiom line has no sorryAx. The scope badge (every level / finite)
is scripts/viewer.py's scope_of, a reading of the statement's text. Nothing on the page is a number from a computation;
files that are not on the intake map (they need build paths scripts/intake_graph.py does not supply) are listed by name
with their own recorded axiom lines. No library: HTML, CSS and JS inline (scripts/receiptlib.py). Run from the repo root
with /usr/bin/python3."""
import html, json, os, re, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402
from viewer import scope_of  # noqa: E402

DATES = ('plans_2026-11-20', 'plans_2026-11-21')

# the statements shown in full, by what they are about; each is looked up in Lean's output (a missing one is said so)
GROUPS = [
    ('exp', 'The exponent form', 'An eigenvalue of T_p is a + b with ab = p; the rung x carries aˣ + bˣ, and the ladder doubles by t ↦ t² − 2.',
     ['RH.ExponentLadder.pw_double_norm', 'RH.ExponentLadder.hk_sub_pw_three', 'RH.ExponentLadder.point_counts_167',
      'RH.ExponentDeficit.deficit_eq', 'RH.ExponentDeficit.sum_deficit_eq_points', 'RH.ExponentDeficit.deficitTrace_eq_points',
      'RH.ExponentDeficit.deficit_167', 'RH.ExponentLevels.pointsF2_eq', 'RH.ExponentLevels.pointsF4_eq']),
    ('closed', 'The closed polynomial', 'The diagonal of the modular polynomial at each rung, and its supersingular roots as the coins of the level.',
     ['RH.ClosedPolynomial.phi2_diag', 'RH.ClosedPolynomial.phi4_diag', 'RH.ClosedPolynomial.phi4_of_phi2',
      'RH.ClosedPolynomial.hasse_1728', 'RH.ClosedPolynomial.hasse_8000', 'RH.ClosedPolynomial.ssRootsTwo_eq_coins',
      'RH.ClosedPolynomial.traceSqZ_ssCount', 'RH.ClosedPolynomial.trace_eq_ssRoots_167', 'RH.ClosedPolynomial.traceEight_167']),
    ('pencil', 'The levels\' pencils', 'The cusp trace of the pencil 8 − T₂² at each prime level as a count of coins, and its sum over the levels.',
     ['RH.LevelJoin.HeckeTwo.pencilTrace_167', 'RH.LevelPencil.pencilRHSZ_nonneg', 'RH.LevelPencil.levelSum_pencil_gz',
      'RH.LevelPencil.gz_le_of_pencils', 'RH.LevelJoin.HeckeTwo.Gz_eq_levels', 'RH.LevelJoin.HeckeTwo.riemannHypothesis_of_levelRiesz']),
    ('hconv', 'The convergence the deficit doors ask for', 'What hconv is, where it holds, and which maps cannot supply it.',
     ['RH.HconvCore.hconv_iff_ramanujanAt', 'RH.HconvCore.hconv_iff_rh', 'RH.HconvCore.hconv_iff_coin_pays',
      'RH.HconvCore.hconv_two_of_lt_five', 'RH.HconvCore.pointValue_not_hconv', 'RH.HconvCore.intertwining_hconv_rh',
      'RH.LatchClose.FirstRung.zetaDeficit_two_ge', 'RH.LatchClose.FirstRung.ramanujanAt_two_of_lt_five']),
    ('hodge', 'The kernel of ξ removed', 'The Weil form as the pole-free form with the kernel of ξ taken out, and its two open inputs.',
     ['RH.HodgeKernel.H0_kernel_self', 'RH.HodgeKernel.weilForm_eq_H0', 'RH.HodgeKernel.hodgeIndex_iff_stability',
      'RH.HodgeKernel.riemannHypothesis_of_hodgeIndex', 'RH.HodgeKernel.riemannHypothesis_of_relPositive',
      'RH.HodgeKernel.gram_mulVec_eq_poleVec_iff']),
    ('rungs', 'Rungs, chessboard, heat', 'The chessboard estimate and the rung doubling on our objects, and what thermal positivity does not give.',
     ['RH.ChessboardRungs.chessboard', 'RH.ChessboardRungs.onRung_iterate', 'RH.ThermalChessboard.thermal_not_reflectionPositive',
      'RH.ThermalChessboard.riemannHypothesis_of_rungs', 'RH.ThermalChessboard.weilForm_double']),
]

# files of these dates that are not on the intake map, with the output file that records their axiom lines
OFF_MAP = [('intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean', 'intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.out'),
           ('intake/raw/plans_2026-11-20/level_join/FamilyJoin.lean', 'intake/raw/plans_2026-11-20/level_join/FamilyJoin.out'),
           ('intake/raw/plans_2026-11-20/alpo_skeleton/Skeleton.lean', None), ('intake/raw/plans_2026-11-20/alpo_skeleton/Core.lean', None),
           ('intake/raw/plans_2026-11-20/alpo_formalism/ChebyshevAverage.lean', None), ('intake/raw/plans_2026-11-20/alpo_formalism/FamilyW3.lean', None)]


def esc(s):
    return html.escape(str(s))


def collect():
    rows = []
    with open(L.P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                if any(f'/{d}/' in r['source'] for d in DATES):
                    rows.append(r)
    return rows


def module_table(rows):
    by = defaultdict(list)
    for r in rows:
        by[(r['source'].split('/')[2], r['source'].split('/')[3], r['module'])].append(r)
    mods = []
    for (date, folder, mod), rs in sorted(by.items()):
        sc = Counter(scope_of(r['name'], r['hyps'], r['concl']) for r in rs)
        mods.append(dict(date=date[6:], folder=folder, mod=mod, n=len(rs), sorry=sum('sorryAx' in r['axioms'] for r in rs),
                         doors=sum(bool(r['door']) for r in rs), equiv=sum(bool(r['equiv']) for r in rs),
                         every=sc['every level'], finite=sc['finite'], src=rs[0]['source'],
                         sealed_deps=len({d for r in rs for d in r['deps']}),
                         sorry_names=[r['name'] for r in rs if 'sorryAx' in r['axioms']]))
    return mods, by


def bars_svg(mods):
    W, rowh, left = 760, 22, 170
    mx = max(m['n'] for m in mods)
    sx = lambda v: (W - left - 60) * (v ** 0.5) / (mx ** 0.5)
    H = rowh * len(mods) + 26
    s = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="theorems per module">']
    for i, m in enumerate(mods):
        y = 18 + i * rowh
        other = m['n'] - m['every'] - m['finite']
        x = left
        s.append(f'<text x="{left - 8}" y="{y + 11}" text-anchor="end" font-size="12" fill="var(--ink)">{esc(m["mod"])}</text>')
        for v, col, lab in ((m['every'], 'var(--sealed)', 'every level'), (m['finite'], 'var(--live)', 'finite'), (other, 'var(--muted)', 'neither')):
            w = sx(m['every'] + m['finite'] + other) * v / m['n'] if m['n'] else 0
            if w > 0:
                s.append(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="14" rx="2" fill="{col}" opacity="0.85"><title>{esc(m["mod"])}: {v} {lab}</title></rect>')
                x += w
        tag = f' · {m["sorry"]} sorryAx' if m['sorry'] else ''
        s.append(f'<text x="{x + 6:.1f}" y="{y + 11}" font-size="11.5" fill="var(--muted)">{m["n"]}{tag}</text>')
    s.append('</svg>')
    return ''.join(s)


def graph_svg(mods, by):
    """modules as nodes, an edge A → B when a theorem of A uses a theorem of B (intake_deps), layered by depth"""
    name_mod = {r['name']: k[2] for k, rs in by.items() for r in rs}
    edges = set()
    for k, rs in by.items():
        for r in rs:
            for d in r['intake_deps']:
                if d in name_mod and name_mod[d] != k[2]:
                    edges.add((k[2], name_mod[d]))
    names = [m['mod'] for m in mods]
    depth = {}

    def dep(n, seen=()):
        if n in depth:
            return depth[n]
        ch = [b for a, b in edges if a == n and b not in seen]
        depth[n] = 0 if not ch else 1 + max(dep(b, seen + (n,)) for b in ch)
        return depth[n]
    for n in names:
        dep(n)
    layers = defaultdict(list)
    for n in names:
        layers[depth[n]].append(n)
    W, bw, bh, gx, gy = 900, 150, 26, 18, 56
    per = (W + gx) // (bw + gx)
    rows_of = []   # deepest layer on top; a layer wider than the page wraps onto further rows
    for d in sorted(layers, reverse=True):
        ns = sorted(layers[d])
        rows_of += [ns[i:i + per] for i in range(0, len(ns), per)]
    H = len(rows_of) * gy + 10
    xy = {}
    for k, ns in enumerate(rows_of):
        tot = len(ns) * bw + (len(ns) - 1) * gx
        x0 = max(6, (W - tot) / 2)
        for i, n in enumerate(ns):
            xy[n] = (x0 + i * (bw + gx), 10 + k * gy)
    s = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="module dependencies">',
         '<defs><marker id="ah" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto">'
         '<path d="M0,0 L8,4 L0,8 z" fill="var(--muted)"/></marker></defs>']
    for a, b in sorted(edges):
        (x1, y1), (x2, y2) = xy[a], xy[b]
        down = y2 > y1
        s.append(f'<line x1="{x1 + bw / 2:.1f}" y1="{y1 + (bh if down else 0):.1f}" x2="{x2 + bw / 2:.1f}" y2="{y2 + (0 if down else bh):.1f}" stroke="var(--muted)" '
                 f'stroke-width="1.1" opacity="0.7" marker-end="url(#ah)"><title>{esc(a)} uses {esc(b)}</title></line>')
    mm = {m['mod']: m for m in mods}
    for n, (x, y) in xy.items():
        m = mm[n]
        col = 'var(--open)' if m['sorry'] else 'var(--sealed)'
        s.append(f'<g><rect x="{x:.1f}" y="{y:.1f}" width="{bw}" height="{bh}" rx="6" fill="var(--panel)" stroke="{col}" stroke-width="1.6"/>'
                 f'<text x="{x + bw / 2:.1f}" y="{y + 17:.1f}" text-anchor="middle" font-size="12" fill="var(--ink)">{esc(n)}</text>'
                 f'<title>{esc(n)}: {m["n"]} theorems, {m["sorry"]} on sorryAx, {m["doors"]} doors, {m["sealed_deps"]} sealed statements used</title></g>')
    s.append('</svg>')
    return ''.join(s), len(edges)


def off_map():
    out = []
    for src, o in OFF_MAP:
        if not os.path.exists(L.P(src)):
            continue
        line = f'<li><span class="mono">{esc(src)}</span>'
        if o and os.path.exists(L.P(o)):
            ax = [l.strip() for l in open(L.P(o), encoding='utf-8') if 'depends on axioms' in l]
            nsorry = sum('sorryAx' in a for a in ax)
            line += f': {len(ax)} axiom lines in <span class="mono">{esc(os.path.basename(o))}</span>, {nsorry} with sorryAx'
        else:
            line += ': no recorded output file read here'
        out.append(line + '</li>')
    return '<ul class="note">' + ''.join(out) + '</ul>'


def main():
    rows = collect()
    mods, by = module_table(rows)
    tot = len(rows)
    proved = sum('sorryAx' not in r['axioms'] for r in rows)
    doors = [r['name'] for r in rows if r['door'] or r['equiv']]
    ev = sum(m['every'] for m in mods)
    fi = sum(m['finite'] for m in mods)
    gsvg, ne = graph_svg(mods, by)
    trs = ''.join(
        f'<tr><td>{esc(m["date"])}</td><td class="mono">{esc(m["folder"])}</td><td class="mono">{esc(m["mod"])}</td><td>{m["n"]}</td>'
        f'<td>{m["n"] - m["sorry"]}</td><td>{m["sorry"] or ""}</td><td>{m["doors"] or ""}</td><td>{m["every"] or ""}</td><td>{m["finite"] or ""}</td>'
        f'<td>{m["sealed_deps"]}</td></tr>' for m in mods)
    sorry_list = ''.join(f'<li>{L.stmt(n)}</li>' for m in mods for n in m['sorry_names'])
    groups = ''.join(
        f'<section id="{gid}"><h2>{esc(title)}</h2><p class="lede">{esc(lede)}</p>{L.lean_card(names)}</section>'
        for gid, title, lede, names in GROUPS)
    body = f'''
<section id="landed">
  <h2>What is in Lean</h2>
  <p class="lede">The intake modules of 20 and 21 November that compile on the intake map, read off Lean: each theorem's
  axiom line as Lean prints it, its dependencies, and whether Lean marks it a door or an equivalence with RH.</p>
  <div class="stats">
    <div class="stat"><b>{len(mods)}</b><span>modules</span></div>
    <div class="stat"><b>{tot}</b><span>theorems</span></div>
    <div class="stat"><b>{proved}</b><span>with no sorryAx</span></div>
    <div class="stat"><b>{tot - proved}</b><span>on sorryAx</span></div>
    <div class="stat"><b>{len(doors)}</b><span>doors or equivalences</span></div>
    <div class="stat"><b>{ev}</b><span>every level</span></div>
    <div class="stat"><b>{fi}</b><span>finite</span></div>
  </div>
  <div class="grid2">
    <div class="chart"><h4>Theorems per module</h4><div class="cap">bar length ∝ √(number of theorems); green every level, amber
      finite (a certificate or a level number in the name), grey neither; the count, and how many rest on sorryAx</div>{bars_svg(mods)}
      <div class="legend"><span>■ <b style="color:var(--sealed)">every level</b></span><span>■ <b style="color:var(--live)">finite</b></span><span>■ neither</span></div></div>
    <div class="chart"><h4>Which module uses which</h4><div class="cap">an arrow A → B when a theorem of A uses a theorem of B
      ({ne} arrows); green frame: no theorem on sorryAx, orange: some</div>{gsvg}</div>
  </div>
  <div class="tbl"><table><thead><tr><th>date</th><th>folder</th><th>module</th><th>theorems</th><th>no sorryAx</th><th>sorryAx</th>
    <th>doors</th><th>every level</th><th>finite</th><th>sealed statements used</th></tr></thead><tbody>{trs}</tbody></table></div>
  <p class="note">On sorryAx (the open nodes these modules name):</p><ul class="note">{sorry_list}</ul>
  <p class="note">Files of these dates not on the intake map (they need build paths the map's script does not supply):</p>{off_map()}
</section>
<section id="doors-s">
  <h2>Doors and equivalences</h2>
  <p class="lede">Every theorem of these modules that Lean marks as a door to RH or an equivalence with it, with its hypotheses
  and conclusion as Lean prints them.</p>
  {L.lean_card(doors)}
</section>
{groups}
'''
    footer = ('Generated by <span class="mono">scripts/newview.py</span>. Every row, count, arrow and badge: <span class="mono">dag/intake_graph.jsonl</span> '
              '(Lean\'s output for the compiled intake modules) and <span class="mono">dag/routes.jsonl</span>; the scope badge is a reading of the '
              'statement\'s text (<span class="mono">scripts/viewer.py</span>, <span class="mono">scope_of</span>). No number on this page comes from a computation.')
    short = {'exp': 'Exponents', 'closed': 'Closed polynomial', 'pencil': 'Pencils', 'hconv': 'hconv', 'hodge': 'Kernel of ξ', 'rungs': 'Rungs'}
    anchors = [('landed', 'In Lean'), ('doors-s', 'Doors')] + [(g[0], short[g[0]]) for g in GROUPS]
    out = L.P('dag', 'viewer', 'new.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('new.html', 'New in Lean: 20 and 21 November', anchors, body, footer, {}, ''))
    missing = [n for _g, _t, _l, ns in GROUPS for n in ns if n not in L.lean()['R'] and n not in L.lean()['I']]
    print(f'newview: {len(mods)} modules, {tot} theorems ({proved} with no sorryAx), {len(doors)} doors or equivalences, '
          f'{ev} every level, {fi} finite, {ne} module arrows; named statements missing: {missing or "none"}; '
          f'wrote dag/viewer/new.html ({os.path.getsize(out) // 1024} KB)')


if __name__ == '__main__':
    main()
