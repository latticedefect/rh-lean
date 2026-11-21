#!/usr/bin/env python3
"""scripts/levelsview.py — write dag/viewer/levels.html: the rung D moved from 2 to 36 in one motion, and what each piece of the
record looks like on the way (Tom 2026-11-18: "model at different levels", "all the levels of e8 we use", "I think it actually
transforms from D2 - D36 in one smooth motion and that creates the wick rotation and the swaps", "can we go down to D2, 2 sqrt2, 3,
4", "golay code is a 12X12 matrix", "just focus on vissiulizing the math and the proof").

One slider, D from 2 to 36. On it: the window level x = D − 1 of the live step and the record's measured bottom of the level form
(receipt 2026-11-01_widen_budget); the zeros of the completed Epstein zeta of Z^D, Λ_D(s) = ∫₁^∞ (θ(iv)^D − 1)(v^(s−1) + v^(D/2−s−1)) dv
− 1/s − 1/(D/2 − s), which is defined for every real D (computed in the browser, float64, Gauss–Legendre); the Lean copy lines of
RH.DLadderMap and their mirror; the photon's Satake pair p^(±(D−2)/4) at weight k = D/2 and the cusp forms at their weights (a_p
computed here exactly from q-products and point counts, checked against the LMFDB rows stored in
intake/raw/plans_2026-11-18/d_motion/lmfdb/); RH for curves as a Hodge index on E × E; the Reed–Muller and Golay codes along the ladder
and the jitterbug through the icosahedron; the Kerr touch angle ½ log(D − 1). Every status shown is read from dag/routes.jsonl (sealed)
or dag/intake_graph.jsonl (intake). Pictures computed in the browser are pictures of the definitions, not receipts and not statuses.
No library: HTML, CSS and JS inline (scripts/receiptlib.py). Run from the repo root with /usr/bin/python3 (standard library only)."""
import html, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402

ROOT = RL.ROOT
P = RL.P
LMFDB = P('intake', 'raw', 'plans_2026-11-18', 'd_motion', 'lmfdb', 'lmfdb_2026-11-18.json')
WIDEN = 'compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl'
NMAX = 200


def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(n + 1) if s[i]]


PR = primes(NMAX)


# ---- weight-k cusp forms of level 1, exactly, from q-products -------------------------------------------------------------
def mul(a, b, N=NMAX + 1):
    c = [0] * N
    for i, x in enumerate(a[:N]):
        if x:
            for j, y in enumerate(b[:N - i]):
                c[i + j] += x * y
    return c


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def eis(k, c):  # 1 + c Σ σ_{k−1}(n) qⁿ
    return [1] + [c * sigma(k - 1, n) for n in range(1, NMAX + 1)]


def delta():
    e = [1] + [0] * NMAX           # ∏ (1 − qⁿ)^24 by repeated multiplication
    for n in range(1, NMAX + 1):
        f = [0] * (NMAX + 1)
        f[0] = 1
        f[n] = -1
        for _ in range(24):
            e = mul(e, f)
    return [0] + e[:NMAX]          # times q


def level_one_forms():
    D = delta()
    E4, E6 = eis(4, 240), eis(6, -504)
    E8, E10 = mul(E4, E4), mul(E4, E6)
    return {12: D, 16: mul(D, E4), 18: mul(D, E6), 20: mul(D, E8), 22: mul(D, E10)}


# ---- elliptic curves, a_p = p + 1 − #E(F_p) --------------------------------------------------------------------------------
CURVES = {'11.a': ('11.2.a.a', 11, [0, -1, 1, -10, -20]), '37.a': ('37.2.a.a', 37, [0, 0, 1, -1, 0]),
          '389.a': ('389.2.a.a', 389, [0, 1, 1, -2, 0])}
CM_CANDIDATES = [[0, 0, 0, -1, 0], [0, 0, 0, 4, 0], [0, 0, 0, 1, 0], [0, 0, 0, -4, 0]]


def ap_curve(a, p):
    a1, a2, a3, a4, a6 = a
    n = 1
    for x in range(p):
        r = (x * x * x + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - r) % p == 0:
                n += 1
    return p + 1 - n


def curve_data(L):
    out, byl = {}, {f['label']: f for f in L['forms']}
    for name, (lab, N, a) in CURVES.items():
        ap = {p: ap_curve(a, p) for p in PR if N % p}
        lm = byl[lab]
        for p, v in zip(L['primes'], lm['ap']):
            if N % p and ap[p] != v:
                sys.exit(f'{name}: a_{p} = {ap[p]} here, {v} in LMFDB')
        out[name] = {'label': lab, 'N': N, 'model': a, 'ap': ap, 'rank': lm['analytic_rank'], 'zeros': lm.get('zeros', []),
                     'root': lm.get('root_number')}
    for lab, N in (('32.2.a.a', 32), ('64.2.a.a', 64)):    # CM by ℚ(i): pick the model whose a_p are the LMFDB ones
        lm = byl[lab]
        for a in CM_CANDIDATES:
            ap = {p: ap_curve(a, p) for p in PR if N % p}
            if all(ap[p] == v for p, v in zip(L['primes'], lm['ap']) if N % p):
                out[lab.split('.')[0] + '.a'] = {'label': lab, 'N': N, 'model': a, 'ap': ap, 'rank': lm['analytic_rank'], 'cm': True,
                                                 'zeros': [], 'root': None}
                break
        else:
            sys.exit(f'{lab}: no candidate model matches LMFDB')
    return out


def form_data(L):
    F, out, byl = level_one_forms(), {}, {f['label']: f for f in L['forms']}
    for k, q in F.items():
        lab = f'1.{k}.a.a'
        lm = byl[lab]
        for p, v in zip(L['primes'], lm['ap']):
            if q[p] != v:
                sys.exit(f'{lab}: a_{p} = {q[p]} here, {v} in LMFDB')
        out[k] = {'label': lab, 'ap': {p: q[p] for p in PR}, 'zeros': lm['zeros'], 'root': lm['root_number'],
                  'ord': lm['order_of_vanishing']}
    return out


# ---- Lean ------------------------------------------------------------------------------------------------------------------
def stmt(n):
    Ld = RL.lean()
    if n in Ld['R'] or n in Ld['I']:
        return RL.stmt(n)
    return f'<span class="mono">{html.escape(n)}</span> <span class="badge v-inc">not in the Lean data</span>'


def concl(n):
    Ld = RL.lean()
    r = Ld['R'].get(n) or Ld['I'].get(n)
    return ' '.join(r['concl'].split()) if r else None


def lean_counts(prefix):
    out = {}
    for n, r in RL.lean()['R'].items():
        m = re.fullmatch(rf'RH\.RHCurves\.{prefix}Count_(\d+)', n)
        if m:
            v = re.fullmatch(rf'RH\.RHCurves\.{prefix}Count (\d+) = (\d+)', ' '.join(r['concl'].split()))
            if v:
                out[int(v.group(1))] = int(v.group(2))
    return dict(sorted(out.items()))


def level_cap(r):
    """c for a sealed statement that gives photon-free positivity at every level 1 < x ≤ c: the shape mathview reads
    (`… → poleMoment g = 0 → 0 ≤ weilForm x g`), the same without the pole hypothesis (positivity on every window, which is
    stronger), or `1 < x → x ≤ c → PFLevel x`. No other hypothesis is allowed."""
    import mathview
    if r['open']:
        return None
    c0 = mathview.level_bound(r)
    if c0 is not None:
        return c0
    cc, hs = ' '.join(r['concl'].split()), [re.fullmatch(r'\((\S+) : (.*)\)', h) for h in r['hyps']]
    if not all(hs):
        return None
    types = [h.group(2) for h in hs]
    m = re.fullmatch(r'RH\.Thesis\.Transfer\.PFLevel (\w+)', cc) or re.fullmatch(r'0 ≤ RH\.Thesis\.weilForm (\w+) (\w+)', cc)
    if not m:
        return None
    x = m.group(1)
    facts = {f'1 < {x}'} | ({f'RH.Thesis.IsWindow {x} {m.group(2)}', 'ℝ → ℝ', f'RH.Thesis.poleMoment {m.group(2)} = 0'} if m.re.pattern.startswith('0') else set())
    rest = [t for t in types if t not in facts and t != 'ℝ']
    if f'1 < {x}' not in types or len(rest) != 1:
        return None
    mm = re.fullmatch(rf'{x} ≤ (.+)', rest[0])
    return mathview.num(mm.group(1)) if mm else None


def sealed_top():
    best, names = None, []
    for n, r in RL.lean()['R'].items():
        c = level_cap(r)
        if c is not None and (best is None or c > best):
            best, names = c, [n]
        elif c is not None and c == best:
            names.append(n)
    return best, sorted(names)


TWO_SHEETS = 'intake/raw/plans_2026-11-18/hamming_hodge/scratch/two_sheets.out'


def two_sheets():
    """The record's quick test two_sheets.out, read as written: each code's weights and each sheet's theta coefficients."""
    codes, sheets = {}, {}
    for l in open(P(*TWO_SHEETS.split('/')), encoding='utf-8'):
        m = re.match(r'^(extended QR code mod (\d+)|RM\(\d,\d\)|e8\+e8|d16\+): \[(\d+), (\d+)\], weights \{([^}]*)\}', l)
        if m:
            name = f'QR({m.group(2)}) ext' if m.group(2) else m.group(1)
            codes[name] = {int(a): int(b) for a, b in re.findall(r'(\d+): (\d+)', m.group(5))}
            continue
        c = [x.strip() for x in l.strip().strip('|').split('|')]
        if len(c) == 5 and c[1].isdigit():
            parse = lambda s: {a: int(b) for a, b in re.findall(r'(\d+(?:\.\d+)?): (\d+)', s)}
            sheets[c[0]] = {'n': int(c[1]), '0': parse(c[2]), 'A': parse(c[3]), 'B': parse(c[4])}
    return {'codes': codes, 'sheets': sheets, 'path': TWO_SHEETS}


FOLD = 'intake/raw/plans_2026-11-18/d_motion/scratch/jitterbug_fold.json'


def fold():
    """The quick test jitterbug_fold.json: keyframes of the joint-shut path past the octahedron, thinned for the page (the page puts the
    joints back exactly with Newton steps between keyframes)."""
    F = json.load(open(P(*FOLD.split('/')), encoding='utf-8'))
    r = lambda fr, d: [[round(v, d) for v in tri] for tri in fr]
    s2 = F['stage2']['frames']   # all keyframes: fewer made the motion kink between them
    return {'path': FOLD, 'signs': F['signs'],
            's1': {'free': F['stage1']['free'], 'frames': [r(fr, 6) for fr in F['stage1']['frames']], 'result': F['stage1']['result'],
                   'residual': F['stage1']['residual'], 'kept': len(F['stage1']['frames'])},
            's2': {'frames': [r(fr, 6) for fr in s2], 'result': F['stage2']['result'], 'residual': F['stage2']['residual'],
                   'kept': len(s2), 'computed': len(F['stage2']['frames'])}}


RICCI = 'intake/raw/plans_2026-11-18/d_motion/scratch/ricci_levels.json'


def ricci():
    """The quick test ricci_levels.json: the record's Ricci flow H = (3I − B)D (RH.Thesis.RicciClip, its gap proved at 167 only)
    built at every prime level of FillM8. The page drives the jitterbug's last stages with the chosen level's two slowest modes."""
    R = json.load(open(P(*RICCI.split('/')), encoding='utf-8'))
    return {'path': RICCI, 'gap': R['gap'], 'dt': R['dt'], 'N': R['N'], 'allok': R['allok'],
            'levels': [{k: L[k] for k in ('q', 'n', 'lam1', 'lam2', 'lammax', 'ram', 'dist', 'bound')} for L in R['levels']]}


def widen():
    rows, seen = [], set()
    for l in open(P(*WIDEN.split('/')), encoding='utf-8'):
        if not l.strip():
            continue
        r = json.loads(l)
        if r.get('J') != 80 or r.get('comb') != '1' or r['n'] in seen:
            continue
        seen.add(r['n'])
        rows.append({'n': r['n'], 'lam': float(r['lam_n']), 'nneg': r['nneg_n'], 'mu0': float(r['mu0_n'])})
    return sorted(rows, key=lambda r: r['n'])


BRANDT_DIR = 'intake/raw/plans_2026-11-18/brandt_primes'
# The LMFDB forms that carry each join's T₂ block (same a₂ trace and Fricke eigenvalue at both ends; brandt_primes quick test).
JOIN_FORMS = {(17, 113): ('17.2.a.a', '113.2.a.a'), (19, 37): ('19.2.a.a', '37.2.a.b'), (23, 67): ('23.2.a.a', '67.2.a.c'),
              (23, 199): ('23.2.a.a', '199.2.a.a'), (31, 211): ('31.2.a.a', '211.2.a.a')}


def brandt():
    """The 58 prime levels of Definitions/Def_RH_Tower_FillM8.lean (parsed and re-checked by cuspview.levels, Fricke sectors by
    brandtview.sectors), the record's monsterPrimes, the joins by exact division of the sector polynomials, and the LMFDB data of
    the brandt_primes quick tests (a₂, a₃ of the join forms; Hecke traces by Fricke sign at six large prime levels)."""
    import cuspview, brandtview
    L, bad, _ = cuspview.levels()
    if bad:
        sys.exit(f'levelsview: Brandt levels failing the integer checks: {[b["q"] for b in bad]}')
    m = re.search(r'def monsterPrimes : Finset ℕ := \{([\d,\s]+)\}', open(P('Definitions', 'Def_RH_Lattice_MassFormula.lean'), encoding='utf-8').read())
    monster = sorted(int(x) for x in m.group(1).split(','))
    gold = {'x² + x − 1': [1, 1, -1], 'x² − x − 1': [1, -1, -1]}
    lv, secs = [], {}
    for l in L:
        sec = brandtview.sectors(l)
        secs[l['q']] = sec
        ev = list(sec[1]['roots'])
        i3 = min(range(len(ev)), key=lambda i: abs(ev[i] - 3))
        if abs(ev[i3] - 3) > 1e-8:
            sys.exit(f'levelsview: no photon eigenvalue 3 at level {l["q"]}')
        ev.pop(i3)
        evp = brandtview.pdiv(sec[1]['poly'], [1, -3])   # the Fricke-even sector without the photon factor x − 3
        blocks = [{'c': b['c'], 's': sg} for sg, p, rs in ((1, evp, ev), (-1, sec[-1]['poly'], sec[-1]['roots']))
                  for b in brandtview.blocks_of(p, rs)]
        cells = special_cells(l)
        lv.append({'q': l['q'], 'genus': l['n'] - 1, 'cells': cells, 'even': [round(x, 9) for x in ev], 'odd': [round(x, 9) for x in sec[-1]['roots']],
                   'blocks': blocks, 'cuspPoly': pmul_int(evp, sec[-1]['poly']),
                   'fricke_trivial': all(l['fr'][i] == i for i in range(l['n'])), 'monster': l['q'] in monster,
                   'evenPoly': sec[1]['poly'], 'oddPoly': sec[-1]['poly'],
                   'golden': [f'{k} ({"Fricke-even" if sg == 1 else "Fricke-odd"})' for k, d in gold.items() for sg in (1, -1)
                              if brandtview.pdiv(sec[sg]['poly'], d) is not None]})
    qs = [l['q'] for l in L]
    joins = [(a, b) for a in qs for b in qs if a < b and a != 13
             and all(brandtview.pdiv(secs[b][sg]['poly'], secs[a][sg]['poly']) is not None for sg in (1, -1))]
    if sorted(joins) != sorted(JOIN_FORMS):
        sys.exit(f'levelsview: the joins {joins} differ from the five of LIVE_PROOF 2026-11-07')
    cp = {l['q']: l['cuspPoly'] for l in lv}
    unsigned = [[a, b] for a in qs for b in qs if a < b and a != 13 and brandtview.pdiv(cp[b], cp[a]) is not None]
    F = json.load(open(P(*BRANDT_DIR.split('/'), 'lmfdb', 'lmfdb_2026-11-18.json'), encoding='utf-8'))
    tr = {}
    for line in open(P(*BRANDT_DIR.split('/'), 'lmfdb', 'traces_2026-11-18.txt'), encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        q, w, *kv = line.split()
        tr.setdefault(q, {})[w] = [int(b) for a, b in sorted(((int(a), b) for a, b in (x.split(':') for x in kv)))]
    for (a, b), (fa, fb) in JOIN_FORMS.items():   # the LMFDB a₂ at both ends must be the same, as the block says
        if F['forms'][fa][3][0] != F['forms'][fb][3][0]:
            sys.exit(f'levelsview: LMFDB a₂ differs on the join {a} → {b}')
    G = json.load(open(P(*BRANDT_DIR.split('/'), 'lmfdb', 'golden_2026-11-18.json'), encoding='utf-8'))
    E = json.load(open(P(*BRANDT_DIR.split('/'), 'lmfdb', 'electron197_2026-11-18.json'), encoding='utf-8'))
    e = next(l for l in lv if l['q'] == 197)
    if sorted(b['c'] for b in e['blocks'] if b['s'] == -1) != [[1, 0, -5, 1, 3, -1], [1, 2]] or \
            [len(b['c']) - 1 for b in e['blocks'] if b['s'] == 1] != [10]:
        sys.exit('levelsview: the T₂ blocks at 197 are not the electron line, the quintic and the degree-10 block')
    for b in e['blocks']:   # each block is one LMFDB form: same dimension, a₂ trace, and Fricke sign (Brandt odd = LMFDB +1)
        if not any(f[0] == len(b['c']) - 1 and f[3] == -b['c'][1] and f[1] == -b['s'] for f in E['forms'].values()):
            sys.exit(f'levelsview: no LMFDB form at 197 matches the block {b}')
    if e['cells'] is None or [k for k in ('ω', 'i', '√−7') if e['cells'][k] is not None] != ['ω']:
        sys.exit('levelsview: level 197 does not have the ω cell alone')
    return {'electron': {'q': 197, 'forms': E['forms'], 'curve': E['curve'], 'source': E['source']},'levels': lv, 'monster': monster, 'joins': [[a, b, *JOIN_FORMS[(a, b)]] for a, b in sorted(joins)], 'unsigned': unsigned,
            'golden': {'same': G['same_reflection_as_23'], 'reflected': G['reflected'], 'meaning': G['meaning']},
            'forms': F['forms'], 'formCols': F['forms_columns'], 'traces': tr, 'dir': BRANDT_DIR, 'lmfdbSource': F['source']}


def special_cells(l):
    """The CM cells of a level from its Lean data (masses m = 6/|Aut/±1|, loops = the diagonal of T₂): ω (mass 2), i (mass 3, one
    loop), √−7 (two loops), √−2 (mass 6, one loop); None at q ≤ 13, where these j-invariants collide. Each is checked against the
    congruence that makes its j supersingular (brandt_primes quick test colour_cells)."""
    q, n, m, B = l['q'], l['n'], l['m'], l['B']
    if q <= 13:
        return None
    one = lambda xs: xs[0] if len(xs) == 1 else (None if not xs else sys.exit(f'levelsview: two such cells at {q}'))
    c = {'ω': one([i for i in range(n) if m[i] == 2]), 'i': one([i for i in range(n) if m[i] == 3]),
         '√−7': one([i for i in range(n) if B[i][i] == 2]), '√−2': one([i for i in range(n) if B[i][i] == 1 and m[i] == 6])}
    leg = lambda a: pow(a % q, (q - 1) // 2, q) == q - 1
    if {k: v is not None for k, v in c.items()} != {'ω': q % 3 == 2, 'i': q % 4 == 3, '√−7': leg(-7), '√−2': leg(-2)}:
        sys.exit(f'levelsview: the CM cells at {q} disagree with the congruences')
    return c


def pmul_int(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


GROUPS = {
    'brandt': ['RH.FillM8.tower_levels', 'RH.FillM8.ram23', 'RH.Thesis.Cert41.brandt_ihara_rh', 'RH.Thesis.Ramanujan167.brandt167_ramanujan',
               'RH.Thesis.Ramanujan167.ihara_root_on_circle', 'RH.KerrModeMap.hecke_eq_cos', 'RH.KerrModeMap.omega_real_iff',
               'RH.KerrModeMap.omega_photon', 'RH.Bootstrap.Kerr.rung_horizons', 'RH.Thesis.PackingMass.ogg_membership',
               'RH.FillM8.Map23.map23_67', 'RH.FillM8.Deg501.map167_501', 'RH.Thesis.HeckeLOperator.heckeL_photon_zeta',
               'RH.BrandtSeries.photon_hasSum', 'RH.BrandtSeries.rh_iff_eisEigen_zeros', 'RH.Paths.Scattering.rh_iff_zeta_two_mul',
               'RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap', 'RH.DoorCascade.rh_of_curveTowerLimit',
               'RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya'],
    'spine': ['RH.riemann_hypothesis', 'RH.Stitch.riemannHypothesis_of_widen_core', 'RH.Stitch.TransferStep.widen_core_ge_three',
              'RH.ConnectLeeYang.widen_core_iff_riemannHypothesis', 'RH.Connections.Wire.widen_core_iff_weilHodgeIndex',
              'RH.Stitch.B2.photonFree_le_two'],
    'hodge': ['RH.Paths.WeilHodge.rh_iff_weilHodgeIndex', 'RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation',
              'RH.HodgeRealisation.rank_obstruction_lattice', 'RH.Door1.riemannHypothesis_iff_noNegPlane', 'RH.E8Hodge.photonFree_iff_hodgeHyp', 'RH.Hodge.photonFree_of_index_le_one', 'RH.Hodge.photon_is_ample_class',
              'RH.Hodge.hodge_index_theorem_surface', 'RH.WeilCS.castelnuovo_severi', 'RH.WeilCS.weil_bound',
              'RH.E8Hodge.lattice_signature_1_9', 'RH.E8Hodge.lattice_photonFree'],
    'curves': ['RH.RHCurves.klein_hasse_weil_counts', 'RH.RHCurves.bolza_hasse_weil', 'RH.Thesis.RHCurves.riemann_hypothesis_hec',
               'RH.P2M.WeilConjectures.weil_conjectures_curves'],
    'ladder': ['RH.DLadderMap.copies_merge_at_two', 'RH.DLadderMap.copies_centered_iff', 'RH.DLadderMap.mirror_copy',
               'RH.FoldOrbits.re_rungRefl', 'RH.FoldOrbits.cuspReflection_eq_rungRefl', 'RH.DLadder.Low.grh_strip_of_d2_lines',
               'RH.DLadder.Four.rh_strip_of_d4_lines', 'RH.DLadder.rh_strip_of_e8_lines', 'RH.DimensionCollapse.rh_iff_d4Lines',
               'RH.DimensionCollapse.rh_iff_e8Lines'],
    'forms': ['RH.DLadder.Low.two_squares_count', 'RH.DLadder.Four.jacobi_four_squares', 'RH.DLadder.rE8_eq', 'RH.DLadder.thetaE8MF_eq_E4',
              'RH.LadderRing.discriminant_eq_thetaE8_cube_sub_E6_sq', 'RH.LadderRing.tau_values', 'RH.LadderRing.leech_values',
              'Thermo47.leech_shells', 'RH.LeechLock.leech_identity', 'RH.LeechLock.Lambda_reflect', 'RH.LeechLock.riemannHypothesis_iff_lock',
              'RH.LeechLock.riemannHypothesis_iff_leechLock'],
    'codes': ['RH.CodeHodge.codeMat_mul_self', 'RH.CodeHodge.widenCore_of_code_cells', 'RH.CodeHodge.riemannHypothesis_of_code_cells',
              'Thermo47.octahedron_card', 'Thermo47.D3_min_eq_cuboct', 'Thermo47.cuboct_card', 'Thermo47.ico_norm',
              'RH.Connect.H4Fold.foldHom_range', 'RH.Connect.H4Fold.fold_image'],
    'walk': ['RH.Thesis.RicciBrandt167.ricci_flow_gap_167', 'RH.Thesis.RicciBrandt167.ricci_flow_tendsto_167', 'RH.FillM8.BrandtCert.ramanujan_abs',
             'RH.WalkAngle.gap_eq_angle', 'RH.WalkAngle.magic_angle', 'RH.FoldOrbits.threeAxes_equidistant', 'RH.FoldOrbits.threeAxes_merge_iff',
             'RH.FoldOrbits.rungRefl_axes', 'RH.KerrComplexTime.foldKerr_horizons', 'RH.Connect.Octavians.fano_aut_card',
             'RH.Connect.Octavians.product_on_lines'],
    'kerr': ['RH.KerrComplexTime.ergo_touch', 'RH.KerrComplexTime.foldKerr_corner', 'RH.KerrComplexTime.foldKerr_horizons',
             'RH.Bootstrap.Kerr.rung_horizons', 'RH.Bootstrap.Kerr.Ex_eq_kerr', 'RH.Thesis.Kerr.rsTheta_hasDerivAt',
             'RH.HornWick.Wick.weilForm_wick', 'RH.HornWick.Wick.flipForm_nonneg', 'RH.Thesis.Kerr.gammaFactor_polar',
             'RH.TriangleFamily.not_isHyperbolic_icosahedral', 'RH.TriangleFamily.isHyperbolic_klein',
             'RH.TriangleFamily.isHyperbolic_bolza', 'RH.RHCurves.riemann_hurwitz'],
}


def card(key):
    return '<div class="card leancard">' + ''.join(f'<div class="ctx">{stmt(n)}<div class="cc">{html.escape(concl(n) or "")[:260]}</div></div>'
                                                   for n in GROUPS[key]) + '</div>'


# ---- page ------------------------------------------------------------------------------------------------------------------
STYLE = r'''
<style>
.dbar{position:sticky;top:var(--hdr,38px);z-index:4;background:var(--bg);padding:8px 0 10px;border-bottom:1px solid var(--line);margin:0 0 18px}
.dbar .row{display:flex;flex-wrap:wrap;gap:8px 18px;align-items:center}
.dbar input[type=range]{flex:1;min-width:220px;accent-color:var(--ink)}
.dbar .dv{font:650 22px/1 var(--mono);min-width:150px}
.stops{display:flex;flex-wrap:wrap;gap:4px}
.stops button{font:12.5px var(--mono);padding:3px 8px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:6px;cursor:pointer}
.stops button.on{background:var(--ink);color:var(--bg)}
.now{font-size:13px;color:var(--muted);margin-top:6px}
.now b{color:var(--ink)}
.cv{display:block;width:100%;height:auto;border-radius:8px;background:var(--panel)}
.leancard .ctx{margin:5px 0}
.leancard .cc{font-family:var(--mono);font-size:11.5px;color:var(--muted);overflow-wrap:anywhere}
table.lv td,table.lv th{font-size:12.5px;padding:5px 8px}
table.lv tr.cur td{background:var(--live-bg)}
.kv{display:grid;grid-template-columns:auto 1fr;gap:2px 12px;font-size:13px}
.kv b{font-family:var(--mono);font-weight:600}
.mat{font:12px var(--mono);border-collapse:collapse}
.mat td{border:1px solid var(--line);padding:2px 6px;text-align:right}
.bits{display:grid;gap:1px;margin:6px 0}
.bits i{display:block;aspect-ratio:1;background:var(--soft)}
.bits i.b1{background:var(--ink)}
.grid3{display:grid;grid-template-columns:repeat(3,1fr);gap:14px;margin:0 0 14px}
@media (max-width:980px){.grid3{grid-template-columns:1fr}}
.warn{color:var(--open)}
.okc{color:var(--sealed)}
</style>
'''


def main():
    L = json.load(open(LMFDB, encoding='utf-8'))
    forms, curves = form_data(L), curve_data(L)
    top, topn = sealed_top()
    W = widen()
    idx = RL.index_rows().get('2026-11-01_widen_budget', {})
    lz = {f['name']: f['zeros'] for f in L['lfunctions']}
    blob = {
        'forms': forms, 'curves': curves, 'primes': PR, 'zeta': lz['zeta'], 'chi4': lz['L(s, chi_4)'],
        'klein': lean_counts('klein'), 'bolza': lean_counts('bolza'), 'widen': W, 'sealedTop': top,
        'lmfdbSource': L['source'], 'twoSheets': two_sheets(), 'fold': fold(), 'ricci': ricci(),
    }
    B = blob['brandt'] = brandt()
    stops = [['2', 2], ['2√2', 2 * 2 ** 0.5], ['3', 3], ['4', 4], ['5', 5], ['6', 6], ['8', 8], ['12', 12], ['16', 16], ['24', 24],
             ['32', 32], ['36', 36]]
    blob['stops'] = stops
    top_txt = 'none' if top is None else f'every 1 &lt; x ≤ {top:g} (' + ', '.join(stmt(n) for n in topn) + ')'
    body = STYLE + f'''
<section id="top-s">
  <h2>One motion: the rung D from 2 to 36</h2>
  <p class="lede">The record uses the rung D in many places: the dimension of a lattice (Z², Z⁴, E8, E8², Leech), twice the weight of a
  modular form (k = D/2), the length of a code (2, 4, 8, 16, 24, 32), the fold of a Kerr hole (r₊/r₋ = D − 1) and the reflection
  w ↦ D/2 − w of RH.FoldOrbits.rungRefl. Here D is one number on one slider, moved continuously. Every panel below follows it. Where a
  panel is a Lean statement it carries its status from Lean's output. Where it is a picture computed in the browser it says so. Your
  hypothesis is that the motion is smooth and that it produces the Wick rotation and the swaps. The panels show what happens to each
  piece as D moves.</p>
</section>
<div class="dbar" id="dbar">
  <div class="row"><div class="dv" id="dval">D = 2</div><input id="dsl" type="range" min="2" max="36" step="0.01" value="2" aria-label="rung D">
    <button class="btn" id="play" type="button">Play 2 → 36</button></div>
  <div class="row" style="margin-top:6px"><span style="font-size:12.5px;color:var(--muted)">stops:</span><div class="stops" id="stops"></div></div>
  <div class="now" id="now"></div>
</div>

<section id="tab-s">
  <h2>The levels, side by side</h2>
  <p class="lede">The stops of the motion and what sits at each one. The row of the nearest stop is highlighted. Lattice, code and form
  facts are standard mathematics. The badges in the Lean cards further down say what is in Lean.</p>
  <div class="tbl"><table class="lv" id="lvtab"></table></div>
</section>

<section id="proof-s">
  <h2>The proof at this level</h2>
  <p class="lede">The live path: <span class="mono">RH.riemann_hypothesis</span> follows from <span class="mono">RH.Stitch.riemannHypothesis_of_widen_core</span>,
  whose input is the open <span class="mono">RH.Stitch.TransferStep.widen_core_ge_three</span>. That input is the photon-free positivity of the Weil form one window
  level up, at every level n ≥ 3. The rung D and the window level are tied by the Kerr fold, r₊/r₋ = D − 1: the touch angle ½ log(D − 1)
  is the half-width of a window of level x = D − 1. Sealed in Lean on photon-free windows: {top_txt}. The curve is the record's measured
  bottom λ(n) of the photon-free form (receipt <span class="mono">2026-11-01_widen_budget</span>, J = 80, dps 150,
  verdict as recorded: <b>{html.escape(idx.get('v', '?'))}</b>). Its negative-direction count is 1 at every measured level: the photon is
  the one negative direction, a Hodge index of 1.</p>
  <div class="grid2"><div class="chart"><h4>λ(n), the bottom of the photon-free level form</h4><div class="cap">log scale; the dashed line is the current level x = D − 1</div><div id="c-lam"></div></div>
    <div><div class="stats" id="proof-stats"></div>{card('spine')}</div></div>
</section>

<section id="zero-s">
  <h2>The zeros as D moves</h2>
  <p class="lede">θ(iv)^D is defined for every real D, so Λ_D(s), the completed Epstein zeta of Z^D, moves continuously with D. It is
  symmetric under s ↦ D/2 − s. That reflection is the swap, the record's w ↦ D − w in w = 2s (RH.DLadderMap.mirror_copy). On the centre line
  Re s = D/4, Λ_D is real. At D = 2 it is 4ζ(s)L(s, χ₄), with every zero on Re s = ½. At D = 4 and 8 it factors through ζ(s)ζ(s − 1)
  and ζ(s)ζ(s − 3), so ζ's zeros sit on the two copy lines Re s = ½ and D/2 − ½ (Lean's lines Re w = 1 and D − 1). Between them it is no
  Euler product. The left map shows the zeros on the centre line for every D at once. The right map shows the whole strip at the current
  D, coloured by the argument of Λ_D: a zero is where every colour meets. Both are computed here, in float64, from the integral above.</p>
  <div class="grid2">
    <div class="chart"><h4>Zeros on the centre line, D from 2 to 36</h4><div class="cap" id="cap-line"></div><canvas class="cv" id="c-line"></canvas>
      <div class="legend"><span><i style="background:var(--ink)"></i>a zero of Λ_D(D/4 + it)</span><span><i style="background:var(--open)"></i>a pair joins or leaves the line here</span><span><i class="ln" style="color:var(--live)"></i>current D</span></div></div>
    <div class="chart"><h4>The strip at D, coloured by arg Λ_D(s)</h4><div class="cap" id="cap-strip"></div><canvas class="cv" id="c-strip"></canvas>
      <div class="controls" style="margin:8px 0 0"><button class="btn" id="swapb" type="button">Swap: s ↦ D/2 − s</button></div>
      <div class="legend"><span><i class="ln" style="color:var(--ink)"></i>centre Re s = D/4</span><span><i class="ln" style="color:var(--accent)"></i>copy lines Re s = ½, D/2 − ½</span><span><i style="background:var(--panel);box-shadow:inset 0 0 0 2px var(--accent)"></i>ζ's zeros on the copy lines (LMFDB): zeros of Λ_D at D = 4 and 8 (at D = 2 on Re s = ½); dashed at every other D, where they are not</span></div></div>
  </div>
  <p class="note" id="zero-note"></p>
  {card('ladder')}
</section>

<section id="sat-s">
  <h2>The photon and the cusp forms at weight k = D/2</h2>
  <p class="lede">A Hecke eigenform of weight k has, at each prime p, a Satake pair α, β with α + β = a_p / p^((k−1)/2) and αβ = 1. The photon
  is the Eisenstein part: a_p = 1 + p^(k−1), so its pair is p^(±(D−2)/4). It lies on the unit circle only at D = 2 and leaves it smoothly as
  D grows. A cusp form has its pair on the unit circle (Deligne; for weight 2 it is Hasse's bound for the curve). That is RH for the
  variety behind the form. Cusp forms of level 1 exist only at k = 12, 16, 18, 20, 22, …; the slider meets D = 24, 32, 36. At D = 4 the forms
  are elliptic curves. a_p are computed here exactly (q-products for level 1, point counts for curves) and checked against LMFDB at p ≤ 23.</p>
  <div class="grid2"><div class="chart"><h4>Satake pairs at p = 2, 3, 5, 7, 11, 13</h4><div class="cap" id="cap-sat"></div><canvas class="cv" id="c-sat"></canvas>
    <div class="legend"><span><i style="background:var(--open)"></i>photon pair p^(±(D−2)/4) (radius compressed, labelled)</span><span><i style="background:var(--accent)"></i>cusp form pair e^(±iθ_p)</span></div></div>
    <div><div class="card" id="sat-facts"></div>{card('forms')}</div></div>
</section>

<section id="hodge-s">
  <h2>RH for curves is a Hodge index</h2>
  <p class="lede">For an elliptic curve E over F_p, take the classes F₁ = E × pt, F₂ = pt × E, the diagonal Δ and the graph Γ of Frobenius
  on the surface E × E. Their intersection numbers are F₁·F₂ = 1, Δ·F_i = 1, Γ·F₁ = p, Γ·F₂ = 1, Δ·Γ = #E(F_p) = p + 1 − a_p, and every class
  squares to 0 (genus 1). H = F₁ + F₂ has H² = 2 &gt; 0, the photon. The Hodge index theorem says the form is negative on the classes
  orthogonal to H. On Δ − H and Γ − F₁ − pF₂ that block is [[−2, −a_p], [−a_p, −2p]], negative definite exactly when a_p² &lt; 4p. So Hasse's
  bound is photon-free negativity, the shape the live step asks of the Weil form with the sign turned over (RH.E8Hodge.photonFree_iff_hodgeHyp).
  Computed here from the curves' a_p.</p>
  <div class="controls"><div class="ctl"><label for="hcur">curve</label><select id="hcur" class="btn"></select></div>
    <div class="ctl"><label for="hp">prime p = <b id="hpv"></b></label><input id="hp" type="range" min="0" max="40" step="1" value="3"></div></div>
  <div class="grid3"><div class="chart"><h4>The Gram matrix on F₁, F₂, Δ, Γ</h4><div id="h-gram"></div><div class="cap" id="h-eig"></div></div>
    <div class="chart"><h4>cos θ_p = a_p / 2√p over p &lt; 200</h4><div class="cap">inside ±1 at every p: the photon-free block is negative definite at every prime</div><div id="c-hasse"></div></div>
    <div class="chart"><h4>The RH curves of the record: Klein and Bolza</h4><div class="cap">point counts N_p: Lean's sealed values beside a count made here; the Hasse–Weil margin 2g√p − |N_p − p − 1| ≥ 0</div><div id="h-kb"></div></div></div>
  {card('hodge')}{card('curves')}
</section>

<section id="code-s">
  <h2>The codes along the ladder, and the jitterbug</h2>
  <p class="lede">The record has a code at every even-unimodular level (quick test <span class="mono">hamming_hodge/scratch/two_sheets.py</span>).
  At D = 8, the extended QR code mod 7 is Hamming = RM(1,3). At 16 there are e8 ⊕ e8 and d16⁺, two codes with one weight enumerator. At 24, the
  extended QR code mod 23 is Golay. At 32, the extended QR code mod 31 is RM(2,5). Every one is doubly even and self-dual, and contains
  the all-ones word. The swap x ↦ −1/x on P¹(F_p), which exchanges the cusps 0 and ∞, maps each QR code to itself. On each code sit two
  lattices that share one sheet L₀ = {{y/√2 : y mod 2 ∈ C, Σy ≡ 0 mod 4}}. The second sheet is either A, giving Construction A, or Conway's odd
  sheet B, on all-odd vectors with Σx ≡ 4 mod 8. At D = 8 both sheets give E8. At D = 24 the swap of sheets is the whole difference:
  sheet A gives the Niemeier lattice A₁²⁴ with 48 roots, sheet B gives Leech with none. At 16 and 32 the odd sheet gives an odd lattice
  (it is even only when D/8 is odd). This page builds every code, counts every sheet's first theta coefficients, and checks them
  against the record's <span class="mono">two_sheets.out</span>. Separately, the record's code basis on the cube of m primes is RM(1, m),
  the characters of RH.CodeHodge.codeMat, at D = 2^m. The jitterbug moves 12 points rigidly from the cuboctahedron (the D3 minimal vectors,
  Thermo47.D3_min_eq_cuboct) through the icosahedron to the octahedron (Z³'s first shell, Thermo47.octahedron_card). At each moment the
  page builds [I | J − A] from the pairs no farther apart than the rigid struts and tests whether it is the Golay code. Past the octahedron
  the twist goes on: to the tetrahedron, to one triangle eight deep (a numerically found path), then from 3 to 5 the walk's Ricci flow at the
  Brandt level chosen below takes the triangle to a line and the line to a dot, where the motion ends. The labels lose a dimension with
  the shape (F₂³, F₂², F₂), and the code they carry steps down the ladder's RM(1, m) rows at D = 8, 4, 2.</p>
  <div class="tbl"><table class="lv" id="sheettab"></table></div><p class="note" id="sheet-note"></p>
  <div class="grid2"><div class="chart"><h4>RM(1, m): the cube characters of RH.CodeHodge at D = 2^m</h4><div class="tbl" style="margin:0"><table class="lv" id="codetab"></table></div><div class="bits" id="bits"></div><div class="cap" id="bits-cap"></div></div>
    <div class="chart"><h4>The jitterbug</h4><div class="cap" id="cap-jit"></div><canvas class="cv" id="c-jit"></canvas>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="jx">twist: <b id="jxv"></b></label><input id="jx" type="range" min="0" max="5" step="0.001" value="0"></div>
        <button class="btn" id="jplay" type="button">Jitter</button><button class="btn" id="jico" type="button">Stop at the icosahedron</button>
        <button class="btn on" id="jm111" type="button">Miller {{111}}</button><button class="btn" id="jm100" type="button">Miller {{100}}</button>
        <button class="btn on" id="jedge" type="button">Edges</button><button class="btn" id="jtrace" type="button">Trace</button>
        <button class="btn" id="jsheet" type="button" title="the other root y₋ = x − y of x² − xy + y² = 1, twist 0 to 1">Other sheet</button></div>
      <div class="legend"><span><i style="background:#e0453a"></i>red: the 4 points in the yz-plane</span><span><i style="background:#2f9e44"></i>green: zx-plane</span><span><i style="background:#3b6fe0"></i>blue: xy-plane</span><span>(a colouring by plane, not a Lean statement)</span><span>Trace: each of the 12 corners’ path from twist 0 to this frame, in its colour</span><span>Other sheet: gold, dashed, the swap (x, y) ↦ (x, x − y)</span><span>drag the picture to turn it in 3D</span></div>
      <div class="card" id="jit-facts" style="margin:8px 0 0"></div></div></div>
  {card('codes')}
</section>

<section id="kerr-s">
  <h2>Kerr: the Wick angle and the swap</h2>
  <p class="lede">The fold rung D is the Kerr hole with M = D/4 and a = √(D − 1)/2, so r₊ = (D − 1)/2, r₋ = ½ and r₊/r₋ = D − 1
  (RH.Bootstrap.Kerr.rung_horizons at D = p + 1). The two ergosurfaces r = M ± √(M² − a² cos² θ) never meet at real angles. Continue θ past the pole
  to imaginary angle iy, the Wick rotation of the polar angle: they meet at r = M when a cosh y = M, at y = ½ log(D − 1)
  (RH.KerrComplexTime.ergo_touch). The swap r ↦ 2M − r exchanges them and fixes the meeting point. At D = 2 the hole is extremal
  (a = M) and the touch is at y = 0, with no rotation needed. The angle then grows smoothly with D. The 3D loop and torus are on the geometry
  page. Beside it, the (2, 3, n) triangles change sign of curvature at n = 6: the sphere (icosahedron, n = 5), the flat torus (n = 6), the
  hyperbolic Klein (n = 7) and Bolza (n = 8) curves.</p>
  <div class="grid2"><div class="chart"><h4>The ergosurfaces, real angle then imaginary angle</h4><div class="cap" id="cap-kerr"></div><div id="c-kerr"></div>
      <div class="legend"><span><i style="background:var(--c1,var(--accent))"></i>outer ergosurface</span><span><i style="background:var(--open)"></i>inner ergosurface</span><span><i class="ln" style="color:var(--muted)"></i>r = M, fixed by the swap</span></div></div>
    <div class="chart"><h4>The (2, 3, n) ladder: 1/2 + 1/3 + 1/n − 1</h4><div id="c-tri"></div><div class="cap">positive: sphere; zero: flat torus; negative: hyperbolic. Lean: (2,3,5) not hyperbolic, (2,3,7) and (2,3,8) hyperbolic; Riemann–Hurwitz gives genus 0, 3, 2 from orders 60, 168, 48.</div></div></div>
  {card('kerr')}
</section>

<section id="brandt-s">
  <h2>The primes through the Brandt towers: curves, Kerr modes, codes and ζ</h2>
  <p class="lede">The record has T₂ on the supersingular classes mod q for {len(B['levels'])} prime levels 11 ≤ q ≤ 293
  (RH.FillM8.tower_levels; the integers are checked again here). Each level is the curve X₀(q) of genus g = classes − 1. Its cusp eigenvalues λ
  give the curve's zeta over F₂, Z(t) = ∏(1 − λt + 2t²)/((1 − t)(1 − 2t)), so the point counts N_r are computed on this page. RH for the
  curve is |λ| ≤ 2√2, the record's Ramanujan certificates. Read through the sealed mode map (RH.KerrModeMap.hecke_eq_cos), λ = 2√2 cos(ω log 2)
  makes each eigenvalue a Kerr mode ω. It is real exactly when RH holds for that mode (omega_real_iff). The photon λ = 3 is ρ = 1 with
  ω = −i/2, the one mode off the circle (omega_photon). The level follows the slider: rung D = q + 1 is the Kerr fold r₊/r₋ = q
  (RH.Bootstrap.Kerr.rung_horizons).</p>
  <p class="lede">The codes: the levels whose Fricke involution fixes every class are exactly the record's monsterPrimes (Ogg's primes). Every
  join between levels starts at one of them. The QR primes of the code ladder are 7, 23 and 31, at D = 8, 24 and 32. Level 7 has genus 0, the
  Golay prime 23 carries the golden pair x² + x − 1, and 31 carries x² − x − 1. The joins agree at the prime 2 only: by LMFDB the forms at the
  two ends already differ at a₃. As the level grows, the trace of the tower, tr T_n / g, goes to 1 at squares and to 0 elsewhere. The tower
  traces out ζ(2s), the ζ(2s) of the sealed RH.Paths.Scattering.rh_iff_zeta_two_mul. The reflection, the Fricke involution that sets each
  curve's root number, splits each non-square trace into two equal and opposite halves. The checks are quick tests, not receipts
  (<span class="mono">{B['dir']}/</span>). The doors from the towers to RH are at the end of the Lean card. Each has an open input of RH strength.</p>
  <div class="controls"><div class="ctl"><label for="bq">level q</label><select id="bq" class="btn"></select></div>
    <button class="btn" type="button" data-bq="23">23, Golay</button><button class="btn" type="button" data-bq="31">31</button>
    <button class="btn" type="button" data-bq="41">41</button><button class="btn" type="button" data-bq="167">167</button>
    <button class="btn" type="button" data-bq="191">191</button><button class="btn" type="button" data-bq="197">197, electron</button><button class="btn" type="button" data-bq="199">199</button>
    <button class="btn" type="button" data-bq="251">251, nearest the edge</button><span class="note" id="bq-follow" style="margin:0"></span></div>
  <div class="grid3"><div class="chart"><h4>T₂ at level q as Kerr modes</h4><div class="cap" id="cap-bkerr"></div><div id="c-bkerr"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>Fricke-even mode</span><span><i style="background:var(--open)"></i>Fricke-odd mode</span><span><i style="background:var(--live)"></i>photon, off the circle</span></div></div>
    <div class="chart"><h4>The curve X₀(q) over F₂^r</h4><div id="b-curve"></div></div>
    <div class="chart"><h4>The joins, and where they part</h4><div id="b-joins"></div></div></div>
  <div class="grid2"><div class="chart"><h4>Every level at once: λ / 2√2</h4><div class="cap">Each column is one level. The dashed lines ±1 are RH for the curve; the photon is at 3 / 2√2 ≈ 1.061. Green marks below the axis are Ogg's primes, the levels where every join starts. Rings along the top mark the levels that share a T₂ block with the chosen level: green with the same reflection, orange reflected.</div><div id="c-ball"></div></div>
    <div class="chart"><h4>The trace of the tower, and its reflection</h4><div class="cap" id="cap-btr"></div><div id="c-btr"></div>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="btq">level (LMFDB)</label><select id="btq" class="btn"></select></div></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>t(n) = tr T_n / g</span><span><i style="background:var(--live)"></i>n a square: ζ(2s) has coefficient 1</span><span><i style="background:var(--panel);box-shadow:inset 0 0 0 2px var(--open)"></i>the reflected trace tr(W T_n) / g</span></div></div></div>
  {card('brandt')}
  <h3>The walk's Ricci flow at every level</h3>
  <p class="lede">The record's Ricci flow is x ↦ x − dt·H x with H = (3I − B)D, B the walk T₂ on the classes and D the Eichler weights
  (RH.Thesis.RicciClip.flowMap). It fixes the photon 1/w and shrinks every cusp mode. Lean proves the rate 3 − 2√2 = (√2 − 1)² at level 167 only
  (ricci_flow_gap_167, for dt ≤ 1/18). That number is the walk angle: on the 3-regular tree a backward step has probability cos² θ = 1/3, and
  tan(θ − π/4) = (√2 − 1)² at θ = arccos(1/√3) (RH.WalkAngle.gap_eq_angle, magic_angle). The same H is built here at every level, and the
  chosen level's two slowest modes drive the jitterbug past twist 3, above. A quick test (<span class="mono">{RICCI}</span> with its .py), not a
  receipt and not a Lean statement for the other levels.</p>
  <div class="grid2"><div class="chart"><h4>The two slowest cusp modes of H at each level</h4><div class="cap" id="cap-bricci"></div><div id="c-bricci"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>λ₁, the slowest</span><span><i style="background:var(--open)"></i>λ₂, the next</span><span><i class="ln" style="color:var(--live)"></i>3 − 2√2, the rate proved at 167</span></div></div>
    <div class="chart"><h4>The walk angle on the jitterbug</h4><div class="card" id="b-walk" style="margin:0"></div></div></div>
  {card('walk')}
</section>
'''
    footer = (f'Generated by <span class="mono">scripts/levelsview.py</span>. Statuses: <span class="mono">dag/routes.jsonl</span> (sealed) and '
              f'<span class="mono">dag/intake_graph.jsonl</span> (intake). λ(n): receipt <span class="mono">2026-11-01_widen_budget</span>. LMFDB: '
              f'{html.escape(L["source"])} (<span class="mono">intake/raw/plans_2026-11-18/d_motion/lmfdb/</span>). The Epstein zeros, Satake pairs, '
              f'Gram matrices, codes, jitterbug and Kerr curves are computed in the browser from their definitions: pictures, not receipts, not statuses. '
              f'Brandt levels: <span class="mono">Definitions/Def_RH_Tower_FillM8.lean</span> through <span class="mono">scripts/cuspview.py</span> and '
              f'<span class="mono">scripts/brandtview.py</span>; their LMFDB data and quick tests in <span class="mono">{B["dir"]}/</span>.')
    out = RL.page('levels.html', 'One motion: D from 2 to 36', [('top-s', 'Motion'), ('tab-s', 'Levels'), ('proof-s', 'Proof'), ('zero-s', 'Zeros'),
                                                                    ('sat-s', 'Photon'), ('hodge-s', 'Hodge'), ('code-s', 'Codes'), ('kerr-s', 'Kerr'),
                                                                    ('brandt-s', 'Brandt')],
                  body, footer, blob, open(P('scripts', 'levelsview.js'), encoding='utf-8').read())
    with open(P('dag', 'viewer', 'levels.html'), 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'levels.html: {len(PR)} primes, forms {sorted(forms)} and curves {sorted(curves)} checked against LMFDB; '
          f'sealed level range top {top}; {len(W)} widen_budget levels; Klein {len(blob["klein"])} and Bolza {len(blob["bolza"])} Lean counts')


if __name__ == '__main__':
    main()
