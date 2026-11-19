#!/usr/bin/env python3
"""scripts/geomview.py — write dag/viewer/geometry.html, groups and geometry around RH as the Lean states them.

Four sections: the dimension collapse (Z², Z⁴, E8 spectra and their zero lines), Weil positivity as a Hodge index (the
rank-10 lattice U ⊕ E8 of RH.E8Hodge), the Wick split of the archimedean kernel (RH.HornWick.Wick), and the walk angle and
magic angle (RH.WalkAngle). The E8 and D4 root systems are generated here from Mathlib's Cartan matrices (the E₈ matrix is
parsed from Mathlib's source; D n is Mathlib's formula), projected to their Coxeter planes; the spectrum of A₀ = (−U) ⊕ E₈
is computed by Jacobi rotations and checked against the E8 exponents. ζ and L(s, χ₄) zeros are found in the browser
(float64). The window space of one level (the Weil form without its pole square on a span of windows, its one negative
direction, the photon-free plane and the cone between them) is computed in the browser from the frozen definitions. Pictures of the definitions, not receipts and not statuses. Every status shown comes from dag/routes.jsonl.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import cmath, html, json, math, os, re
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
CARTAN = P('.lake', 'packages', 'mathlib', 'Mathlib', 'LinearAlgebra', 'Matrix', 'Cartan.lean')

NAMED = [
    'RH.DimensionCollapse.rh_iff_e8Lines', 'RH.DimensionCollapse.rh_iff_d4Lines', 'RH.DimensionCollapse.e8Lines_iff_d4Lines',
    'RH.DimensionCollapse.d2Lines_iff', 'RH.DimensionCollapse.d2Lines_imp_higher', 'RH.JHCollapse.hardy_d2', 'RH.JHCollapse.hardy_d4',
    'RH.JHCollapse.hardy_e8', 'RH.E8Absorption.mellin_P8reg_eq_zero_iff', 'RH.E8Hodge.e8_roots_card',
    'RH.E8Hodge.lattice_photonFree', 'RH.E8Hodge.photonFree_iff_hodgeHyp', 'RH.E8Hodge.lattice_hodge_index',
    'RH.E8Hodge.lattice_signature_1_9', 'RH.E8Hodge.shioda_e8', 'RH.E8Hodge.e8_height_two_card', 'RH.E8Hodge.e8_unimodular',
    'RH.HornWick.Wick.weilForm_wick', 'RH.HornWick.Wick.flipForm_nonneg', 'RH.HornWick.Wick.weilForm_le_cont',
    'RH.HornWick.Wick.sector_even', 'RH.HornWick.Wick.sector_odd', 'RH.HornWick.Wick.sector_cancel', 'RH.HornWick.Wick.sector_diff',
    'RH.HornWick.Wick.cosh_pole', 'RH.HornWick.Wick.flipKernel_eq_ell2',
    'RH.WalkAngle.tree_on_line', 'RH.WalkAngle.tree_im', 'RH.WalkAngle.tree_real_iff', 'RH.WalkAngle.two_sqrt_le_tree',
    'RH.WalkAngle.tree_eq_two_sqrt_iff', 'RH.WalkAngle.re_eq_half_of_real_of_lt', 'RH.WalkAngle.gap_eq_angle',
    'RH.WalkAngle.magic_angle', 'RH.WalkAngle.gap_three', 'RH.Stitch.TransferStep.widen_core',
    'RH.DLadder.ZE8_eq_zeta', 'RH.E8Absorption.hasMellin_P8_epstein', 'RH.Counting.C.hardy_real',
    'RH.FoldOrbits.spinAxis_eight', 'RH.FoldOrbits.spinAxis_sixteen', 'RH.FoldOrbits.spinAxis_twentyfour', 'RH.FoldOrbits.threeAxes_equidistant',
    'RH.FoldOrbits.threeAxes_merge_iff', 'RH.FoldOrbits.rungM_eq_spin', 'RH.FoldOrbits.cuspLine_eq_midpoint', 'RH.FoldOrbits.orbitLines_onAxis',
    'RH.FoldOrbits.midpoint_mem_orbitLines_iff', 'RH.FoldOrbits.rh_iff_no_badRung', 'RH.FoldOrbits.foldStep_iff_rh', 'RH.FoldOrbits.discriminant_axes',
    'RH.FoldOrbits.discriminant_funcEq', 'RH.CascadeBridge.D16Rung.ZPair_eq_zeta', 'RH.CascadeBridge.D16Rung.mellin_P16reg_eq_zero_iff_zeta',
    'RH.LadderRing.leechForm_apply', 'RH.LadderRing.leech_values', 'Thermo47.leech_shells', 'RH.Doubling.E4_pow_four_decomp',
    'RH.Doubling.E4_pow_four_cusp_component', 'RH.Doubling.finrank_weight_sixteen', 'RH.E8Absorption.hasMellin_P8reg',
    'RH.FoldOrbits.rungM_copy_zero', 'RH.FoldOrbits.rungRefl_fixed_iff', 'RH.FoldOrbits.re_rungRefl',
    'RH.FoldOrbits.not_rungDefinite_twelve_add', 'RH.FoldOrbits.rungDefinite_gt_four_iff', 'RH.FoldOrbits.rungDefinite_iff',
    'RH.FoldOrbits.zeta_ne_zero_of_re_nonpos', 'RH.FoldOrbits.orbitLines_nodup_iff', 'RH.FoldOrbits.rungM_rungRefl',
    'RH.Thesis.GoldenFive.coxE8_pow_thirty', 'RH.Thesis.GoldenFive.goldE8_eq', 'RH.Thesis.GoldenFive.goldE8_golden',
    'RH.Thesis.GoldenFive.order_five_golden', 'RH.GoldenDigamma.goldE8_trace', 'RH.SheetSwap.sheets_goldE8',
    'RH.Thesis.TheSwing.stability_iff_rh', 'RH.Thesis.PhotonFree.photonFree_iff_rh', 'RH.Hammer.WeilCohnElkies.weilForm_eq_Kx',
    'RH.Thesis.PhotonFree.exists_photonFree_window_neg', 'RH.Bridge.VisibleZeros.offline_pair_negPlane',
    'RH.PencilGaps.pencilGram_card_negEigen_le_one', 'RH.KreinLanger.kernel_card_negEigen_le_one',
    'RH.Thesis.Ramanujan167.brandt167_row_sum', 'RH.Thesis.Ramanujan167.brandt167_ramanujan', 'RH.Thesis.Ramanujan167.brandt167_ihara_rh',
    'RH.WilsonPencil.transfer_metric', 'RH.WilsonPencil.photon_metric_indefinite', 'RH.WilsonPencil.ramanujan_of_metric',
    'RH.WilsonPencil.pencil_eq_heckePoly', 'RH.WilsonPencil.pencil_massless_photonPoly', 'RH.IharaKM.trace_W_pow',
    'RH.Thesis.Ramanujan167.brandt167_selfAdjoint', 'RH.Thesis.Ramanujan167.mass167_sum',
    'RH.Paths.SpecZ.Examples.ramanujan167_form_nonneg',
]
# intake theorems named on the page from dag/intake_graph.jsonl (their axioms as Lean printed them; not DAG statuses)
INTAKE_G = [
    'RH.LevinsonStep.statPos_iff_sectors', 'RH.LevinsonEquiv.rh_iff_statPos', 'RH.OneSided.exists_photonFree_window_neg_of_offLine',
    'RH.GoldenResidue.dedekindZeta_eq', 'RH.GoldenResidue.goldenReg_one', 'RH.GoldenResidue.goldenRH_iff_goldenReg',
    'RH.GoldenResidue.riemannHypothesis_of_dedekindGolden', 'RH.GoldenResidue.riemannHypothesis_of_oneSided_golden',
    'RH.YMDictionary.finite_massGap',
]
# intake results named on the page with the axiom line of their recorded `lake env lean` output (not DAG statuses)
INTAKE = {
    'RH.GoldenResidue.residue': 'intake/raw/plans_2026-11-08/golden_residue/GoldenResidue',
    'RH.GoldenResidue.LFunction_chi5_one': 'intake/raw/plans_2026-11-08/golden_residue/GoldenResidue',
    'RH.GoldenResidue.regulator_K': 'intake/raw/plans_2026-11-08/golden_residue/GoldenResidue',
    'RH.KnotsPrimes.golden_halfTrace': 'intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes',
    'RH.KnotsPrimes.golden_selberg': 'intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes',
}

# statements named on the Wilson-loop and prolate sections: the first source file (in order) that declares the name. A Vendor/Whole
# file counts only once statements.lock lists it (the seal script writes the lock); an intake file brings the axiom line of its
# recorded `lake env lean` output when one is stored next to it. A name already in dag/routes.jsonl takes its status from there.
STEP3 = ['Vendor/Whole/Nov16/StepThree.lean', 'intake/raw/plans_2026-11-16/modular_bootstrap/StepThree.lean']
KERR = ['Vendor/Whole/Nov16/Bootstrap.lean']
LETTER = ['intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean']
TOUCH = ['intake/raw/plans_2026-11-16/shell_ladder/TouchStep.lean']
SHELL = ['intake/raw/plans_2026-11-16/shell_ladder/ShellLadder.lean']
YMN = 'intake/raw/plans_2026-11-17/ym_gap_newer/'   # the Yang–Mills intake: the Hurwitz half-steps and their letters
HSL, HSO, HUR = [YMN + 'HalfStepLetters.lean'], [YMN + 'HalfStepOperators.lean'], [YMN + 'HurwitzOrder.lean']
HAWK = ['Vendor/Whole/Nov16/HawkingPage.lean', 'intake/raw/plans_2026-11-16/hawking_page/HawkingPage.lean']
MIDPT = ['intake/raw/plans_2026-11-16/modular_bootstrap/Midpoint.lean']
LOCATE = {
    **{'YangMills.HalfStepLetters.' + t: HSL for t in ['symTr_scale', 'counts', 'low_spins', 'spin_three', 'spin_four', 'spin_five', 'spin_six', 'spin_seven',
                                                    'odd_spins', 'sum_zero', 'letter_values', 'ramanujan_checked']},
    **{'YangMills.HalfStepOperators.' + t: HSO for t in ['design', 'spin_five_zero', 'units_projection', 'units_trace', 'hecke_spin_three', 'hecke_spin_four',
                                                      'hecke_spin_six', 'hecke_spin_seven', 'trace_link']},
    **{'YangMills.HurwitzOrder.Hur.' + t: HUR for t in ['halfSteps', 'length_two', 'length_three', 'halfSteps_three_oneClass']},
    **{'RH.ShellLadder.' + t: SHELL for t in ['sum_of_neighbours', 'sum_of_neighbours_ladder', 'shells_are_rungs', 'fcc_shell_of_neighbours']},
    'RH.Bootstrap.StepThree.Ex_low': STEP3, 'RH.Bootstrap.StepThree.Ex_eq_three': STEP3, 'RH.Bootstrap.StepThree.Ex_low_wick': STEP3,
    'RH.Bootstrap.StepThree.flip_decouple_four': STEP3, 'RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops': STEP3,
    'RH.Bootstrap.StepThree.widen_three_of_wilson_loops': STEP3,
    'RH.Bootstrap.Kerr.euler_term_kerr': KERR, 'RH.Bootstrap.Kerr.euler_term_eigen': KERR, 'RH.Bootstrap.Kerr.rung_horizons': KERR,
    'RH.Bootstrap.Kerr.Ex_neg_inside_horizon': KERR, 'RH.Bootstrap.Kerr.kerr_poisson': KERR,
    'RH.KerrComplexTime.ergo_touch': ['Vendor/Whole/Nov07/KerrComplexTime.lean'],
    'RH.KerrComplexTime.foldKerr_touch': ['Vendor/Whole/Nov07/KerrComplexTime.lean'],
    'RH.Letter.riemannHypothesis_of_fact64': LETTER, 'RH.Letter.riemannHypothesis_of_gap_and_trial': LETTER,
    'RH.Letter.trial_close': LETTER, 'RH.Letter.riemannHypothesis_of_temple': LETTER, 'RH.Letter.Fact62': LETTER,
    **{'RH.TouchStep.' + t: TOUCH for t in ['touch_eq', 'ergospheres_touch', 'isWindow_succ_iff_touch', 'frequency_eq_touch',
                                             'prime_enters_at_touch', 'rh_iff_touch_step', 'touch_equation', 'rung8_gap',
                                             'root_interactions', 'e8_hecke_frequency', 'e8_shell_touch', 'e8_hecke_cubic',
                                             'roots_to_shells', 'chain_two_three', 'touch_ratio', 'top_point_at_edge',
                                             'weilForm_eq_stretch_residual', 'rh_iff_stretch_residual']},
    **{'RH.HawkingPage.' + t: HAWK for t in ['z', 'z_yH', 'yRung_eq_tanh_touch', 'yRung_four', 'hagedorn_iff_photon_rung',
                                             'hagedorn_eq_rung_ratio', 'polyakovMass_rung', 'confined_iff', 'confined_iff_temp',
                                             'rh_iff_confined_rungs', 'riemannHypothesis_of_confined_rungs',
                                             'hagedorn_rung_definite']},
    **{'RH.Bootstrap.Midpoint.' + t: MIDPT for t in ['poissonK_twist', 'prograde_retrograde', 'euler_pair', 'term_lower']},
}


def locate_all(R):
    with open(P('statements.lock'), encoding='utf-8') as f:
        locked = {l.split()[-1] for l in f if l.strip()}
    loc = {}
    for n, files in LOCATE.items():
        short = n.rsplit('.', 1)[1]
        pat = re.compile(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev)\s+' + re.escape(short) + r'\b', re.M)
        for fp in files:
            if not os.path.exists(P(fp)) or (fp.startswith('Vendor/Whole/') and fp not in locked):
                continue
            with open(P(fp), encoding='utf-8') as f:
                if not pat.search(f.read()):
                    continue
            ent = {'f': fp, 'kind': 'whole' if fp.startswith('Vendor/') else 'intake', 'ax': None}
            out = P(fp[:-len('.lean')] + '.out')
            if ent['kind'] == 'intake' and os.path.exists(out):
                with open(out, encoding='utf-8') as f:
                    m_ = re.search(r"'" + re.escape(n) + r"' depends on axioms: (\[[^\]]*\])", f.read())
                ent['ax'] = m_.group(1) if m_ else None
            loc[n] = ent
            break
        assert n in loc, ('not declared in any of', n, files)
    return loc


def prolate_data():
    """The stored rung-1 ground states of 2026-11-12_door_ground_states (even sector, first vector, g(w) = Σ v_i P_{2i}(w/a) on
    [−a, a], a = ½ log x, as compute/sage/letter_trial_distance reads them), every fourth level; and the per-level numbers of
    2026-11-16_letter_trial_distance as its levels.jsonl stores them."""
    rows = []
    with open(P('compute', 'receipts', '2026-11-12_door_ground_states', 'data', 'ladder.jsonl'), encoding='utf-8') as f:
        for l in f:
            if l.strip():
                r = json.loads(l)
                if r['rung'] == 1:
                    rows.append(r)
    rows.sort(key=lambda r: float(r['x']))
    sig = lambda v: float('%.9g' % float(v))
    gs = []
    pick = rows[::4] if (len(rows) - 1) % 4 == 0 else rows[::4] + [rows[-1]]
    for r in pick:
        x, a = float(r['x']), float(r['a'])
        assert abs(a - 0.5 * math.log(x)) < 1e-9, (x, a)
        gs.append({'x': x, 'a': a, 'v': [sig(t) for t in r['even']['vec'][0]], 'mu': [sig(t) for t in r['even']['mu'][:2]]})
    assert abs(gs[-1]['x'] - 4) < 1e-9, gs[-1]['x']
    rec = P('compute', 'receipts', '2026-11-16_letter_trial_distance', 'data')
    with open(os.path.join(rec, 'levels.jsonl'), encoding='utf-8') as f:
        lv = [{k: float(r[k]) for k in ('x', 'd', 'D', 'E', 'R', 'mu1', 'mu2', 'eta_min', 'eta_min_over_mu1')} for r in (json.loads(l) for l in f if l.strip())]
    with open(os.path.join(rec, 'summary.json'), encoding='utf-8') as f:
        sm = json.load(f)
    return {'gs': gs, 'lv': lv, 'sum': {k: sm[k] for k in ('verdict', 'slope_log_d', 'slope_log_D', 'slope_log_R', 'levels')}}


def lean_matrix15(path, name):
    src = open(P(path), encoding='utf-8').read()
    m = re.search(r'def ' + name + r' : Matrix \(Fin 15\) \(Fin 15\) ℤ := !!\[(.*?)\]', src, re.S)
    rows = [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    assert len(rows) == 15 and all(len(r) == 15 for r in rows)
    return rows


def lean_vector15(path, name):
    src = open(P(path), encoding='utf-8').read()
    m = re.search(r'def ' + name + r' : Fin 15 → ℤ :=\s*!\[(.*?)\]', src, re.S)
    v = [int(x) for x in m.group(1).split(',')]
    assert len(v) == 15
    return v


def brandt_doubling():
    """The Hecke step at 2 on level 167 read as a transfer operator: the eigenvalues of the sealed `brandt167` and the exact
    traces of its powers B^n at n = 2, 4, …, 2048 (Tr B^n counts the closed walks of n steps), with the doubling defect
    p(n) = 2 log Tr B^n − log Tr B^(2n). Computed here from the Definitions file; not a receipt."""
    B = lean_matrix15('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'brandt167')
    mass = lean_vector15('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'mass167')
    N = range(15)
    assert all(sum(r) == 3 for r in B)                                             # brandt167_row_sum: the photon has eigenvalue 3
    assert all(mass[i] * B[i][j] == mass[j] * B[j][i] for i in N for j in N)       # brandt167_selfAdjoint: B is self-adjoint for the mass pairing
    assert sum(mass) == 83                                                         # mass167_sum
    # A drawing order for the 15 curves round a circle, neighbours kept close (a layout choice, not data): hill climbing on the
    # squared circular distance over the joined pairs, from the identity and from fixed shuffles, so the page is reproducible.
    adj = [[i != j and (B[i][j] > 0 or B[j][i] > 0) for j in N] for i in N]
    def cost(o):
        pos = {v: k for k, v in enumerate(o)}
        return sum(min(abs(pos[i] - pos[j]), 15 - abs(pos[i] - pos[j])) ** 2 for i in N for j in range(i) if adj[i][j])
    order, oc, seed = list(N), None, 167
    for trial in range(60):
        o = list(N)
        for k in range(14, 0, -1):
            seed = (seed * 1103515245 + 12345) % 2 ** 31
            r = (seed >> 8) % (k + 1) if trial else k
            o[k], o[r] = o[r], o[k]
        c, moved = cost(o), True
        while moved:
            moved = False
            for x in N:
                for y in range(x):
                    o[x], o[y] = o[y], o[x]
                    c2 = cost(o)
                    if c2 < c: c, moved = c2, True
                    else: o[x], o[y] = o[y], o[x]
        if oc is None or c < oc: order, oc = o[:], c
    order = order[order.index(0):] + order[:order.index(0)]
    a = [[B[i][j] * math.sqrt(mass[i] / mass[j]) for j in N] for i in N]           # symmetric: the same operator in the mass pairing
    assert max(abs(a[i][j] - a[j][i]) for i in N for j in N) < 1e-12
    for _ in range(100):                                                           # cyclic Jacobi rotations, run to convergence
        if sum(a[i][j] ** 2 for i in N for j in range(i + 1, 15)) < 1e-28: break
        for p_ in N:
            for q_ in range(p_ + 1, 15):
                if a[p_][q_] == 0: continue
                th = (a[q_][q_] - a[p_][p_]) / (2 * a[p_][q_])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1)); c = 1 / math.sqrt(t * t + 1); sn = t * c
                for k in N:
                    x, y = a[k][p_], a[k][q_]; a[k][p_], a[k][q_] = c * x - sn * y, sn * x + c * y
                for k in N:
                    x, y = a[p_][k], a[q_][k]; a[p_][k], a[q_][k] = c * x - sn * y, sn * x + c * y
    ev = sorted((a[i][i] for i in N), reverse=True)
    assert abs(ev[0] - 3) < 1e-9 and all(x * x <= 8 + 1e-9 for x in ev[1:]), ev    # brandt167_ramanujan, seen numerically
    mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in N) for j in N] for i in N]
    Pw, tr = mul(B, B), []
    for _ in range(11):
        tr.append(sum(Pw[i][i] for i in N))
        Pw = mul(Pw, Pw)
    s = [float(Fraction(t - 3 ** (2 ** k), 3 ** (2 ** k))) for k, t in enumerate(tr, 1)]   # the trace off the photon, relative to 3^n
    chk = max(abs(sum(x ** (2 ** k) for x in ev) / t - 1) for k, t in enumerate(tr[:6], 1))
    assert chk < 1e-9, chk                                                         # the eigenvalues against the exact traces, n ≤ 64
    pw = [{'n': 2 ** k, 'tr': str(tr[k - 1]), 's': s[k - 1],
           'p': (2 * math.log1p(s[k - 1]) - math.log1p(s[k])) if k < 11 else None} for k in range(1, 12)]
    B2 = mul(B, B)
    assert sum(B2[i][j] * B2[j][i] for i in N for j in N) == tr[1]                 # two walkers swapping homes in 2 steps each are one loop of 4
    return {'ev': [round(x, 12) for x in ev], 'pw': pw, 'chk': chk, 'B': B, 'mass': mass, 'order': order}


def mathlib_E8():
    src = open(CARTAN, encoding='utf-8').read()
    m = re.search(r'def E₈ : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]', src, re.S)
    rows = [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    assert len(rows) == 8 and all(len(r) == 8 for r in rows)
    return rows


def mathlib_D(n):
    src = open(CARTAN, encoding='utf-8').read()
    for line in ('else if i.val + 1 = j.val ∧ j.val + 2 < n then -1', 'else if i.val + 3 = n ∧ (j.val + 2 = n ∨ j.val + 1 = n) then -1'):
        assert line in src, line  # the formula below is Mathlib's `CartanMatrix.D`, read from that file

    def e(i, j):
        if i == j: return 2
        if n <= 2: return 0
        if i + 1 == j and j + 2 < n: return -1
        if j + 1 == i and i + 2 < n: return -1
        if i + 3 == n and (j + 2 == n or j + 1 == n): return -1
        if j + 3 == n and (i + 2 == n or i + 1 == n): return -1
        return 0
    return [[e(i, j) for j in range(n)] for i in range(n)]


def mv(C, v):
    return [sum(C[i][j] * v[j] for j in range(len(v))) for i in range(len(C))]


def roots_of(C):
    """All roots, in simple-root coordinates: the orbit of the simple roots under the simple reflections."""
    n = len(C)
    simple = [tuple(int(k == i) for k in range(n)) for i in range(n)]
    seen, todo = set(simple), list(simple)
    while todo:
        v = todo.pop()
        Cv = mv(C, v)
        for i in range(n):
            w = list(v); w[i] -= Cv[i]; w = tuple(w)
            if w not in seen:
                seen.add(w); todo.append(w)
    return sorted(seen)


def coxeter_plane(C, h, mexp=1):
    """Real and imaginary parts of the eigenvector of the Coxeter element s₁⋯sₙ for e^{2πi·mexp/h}."""
    n = len(C)
    I = [[float(i == j) for j in range(n)] for i in range(n)]
    W = [r[:] for r in I]
    for i in reversed(range(n)):  # W = s_0 s_1 ... s_{n-1}
        S = [r[:] for r in I]
        for j in range(n): S[i][j] -= C[i][j]
        W = [[sum(S[a][k] * W[k][b] for k in range(n)) for b in range(n)] for a in range(n)]
    Wh = I
    for _ in range(h): Wh = [[sum(Wh[a][k] * W[k][b] for k in range(n)) for b in range(n)] for a in range(n)]
    assert max(abs(Wh[a][b] - I[a][b]) for a in range(n) for b in range(n)) < 1e-9, 'Coxeter element order'
    lam = cmath.exp(2j * math.pi * mexp / h)
    M = [[complex(W[a][b]) - (lam if a == b else 0) for b in range(n)] for a in range(n)]
    piv, r = [], 0
    for c in range(n):
        p = max(range(r, n), key=lambda k: abs(M[k][c])) if r < n else None
        if p is None or abs(M[p][c]) < 1e-9: continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for k in range(n):
            if k != r and abs(M[k][c]) > 0:
                f = M[k][c]; M[k] = [x - f * y for x, y in zip(M[k], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    assert len(free) == 1, free
    v = [0j] * n; v[free[0]] = 1
    for row, c in enumerate(piv): v[c] = -M[row][free[0]]
    a, b = [x.real for x in v], [x.imag for x in v]
    B = lambda x, y: sum(x[i] * mv(C, y)[i] for i in range(n))
    assert abs(B(a, b)) < 1e-9 * B(a, a) and abs(B(a, a) - B(b, b)) < 1e-9 * B(a, a), 'Coxeter plane not orthonormal'
    return a, b


def coxeter_matrix(C):
    n = len(C); I = [[float(i == j) for j in range(n)] for i in range(n)]; W = [r[:] for r in I]
    for i in reversed(range(n)):
        S = [r[:] for r in I]
        for j in range(n): S[i][j] -= C[i][j]
        W = [[sum(S[a][k] * W[k][b] for k in range(n)) for b in range(n)] for a in range(n)]
    return W


def nullity(M, tol=1e-8):
    M = [r[:] for r in M]; n = len(M); rank = 0
    for c in range(n):
        p = max(range(rank, n), key=lambda k: abs(M[k][c])) if rank < n else None
        if p is None or abs(M[p][c]) < tol: continue
        M[rank], M[p] = M[p], M[rank]; piv = M[rank][c]
        for k in range(n):
            if k != rank:
                f = M[k][c] / piv; M[k] = [x - f * y for x, y in zip(M[k], M[rank])]
        rank += 1
    return n - rank


def exponents(C, h):
    W = coxeter_matrix(C); n = len(C); out = []
    for m in range(1, h):
        lam = cmath.exp(2j * math.pi * m / h)
        out += [m] * nullity([[complex(W[a][b]) - (lam if a == b else 0) for b in range(n)] for a in range(n)])
    return out


def project(C, rts, a, b, scale=None):
    Ca, Cb = mv(C, a), mv(C, b)
    xy = [(sum(Ca[i] * r[i] for i in range(len(r))), sum(Cb[i] * r[i] for i in range(len(r)))) for r in rts]
    s = scale or max(math.hypot(x, y) for x, y in xy)
    return [[round(x / s, 6), round(y / s, 6)] for x, y in xy], s


def lattice_points(C, B):
    """All integer v with vᵀCv ≤ B (C positive definite), by completing squares: vᵀCv = Σ dᵢ (vᵢ + Σ_{j>i} Uᵢⱼ vⱼ)²."""
    n = len(C); d = [0.0] * n; U = [[0.0] * n for _ in range(n)]
    for i in range(n):
        d[i] = C[i][i] - sum(d[k] * U[k][i] ** 2 for k in range(i))
        for j in range(i + 1, n):
            U[i][j] = (C[i][j] - sum(d[k] * U[k][i] * U[k][j] for k in range(i))) / d[i]
    out, x = [], [0] * n

    def rec(i, budget):
        c = -sum(U[i][j] * x[j] for j in range(i + 1, n)); r = math.sqrt(max(budget, 0) / d[i])
        for xi in range(math.ceil(c - r - 1e-9), math.floor(c + r + 1e-9) + 1):
            rem = budget - d[i] * (xi - c) ** 2
            if rem < -1e-9: continue
            x[i] = xi
            if i == 0: out.append(tuple(x))
            else: rec(i - 1, rem)
        x[i] = 0
    rec(n - 1, B + 1e-9)
    return out


def sigma3(n):
    return sum(k ** 3 for k in range(1, n + 1) if n % k == 0)


def jacobi_eigs(A):
    A = [r[:] for r in A]; n = len(A)
    for _ in range(200):
        off = max((abs(A[i][j]), i, j) for i in range(n) for j in range(n) if i < j)
        if off[0] < 1e-13: break
        _, p, q = off
        th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
        c, s = math.cos(th), math.sin(th)
        for k in range(n):
            akp, akq = A[k][p], A[k][q]
            A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
        for k in range(n):
            apk, aqk = A[p][k], A[q][k]
            A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted(A[i][i] for i in range(n))


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    nodes = {n: (None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'],
                                          'ro': R[n]['reaches_open']}) for n in NAMED}
    missing = [n for n in NAMED if nodes[n] is None]
    for n in LOCATE:
        if n in R:
            nodes[n] = {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open']}
    loc = {n: e for n, e in locate_all(R).items() if n not in R}
    pro = prolate_data()
    wce = sum(1 for n in R if n.startswith('RH.Hammer.WeilCohnElkies.'))
    E8, D4 = mathlib_E8(), mathlib_D(4)
    e8r, d4r = roots_of(E8), roots_of(D4)
    assert len(e8r) == 240 and all(sum(x * y for x, y in zip(r, mv(E8, r))) == 2 for r in e8r)   # e8_roots_card
    assert len(d4r) == 24 and all(sum(x * y for x, y in zip(r, mv(D4, r))) == 2 for r in d4r)
    dists = set()
    for r in e8r:   # one root's inner products with all 240 (itself included); every root sees the same counts
        Er = mv(E8, r)
        dist = {}
        for t in e8r:
            ip = sum(x * y for x, y in zip(t, Er))
            dist[ip] = dist.get(ip, 0) + 1
        dists.add(tuple(sorted(dist.items())))
    assert len(dists) == 1, dists
    rootpair = dict(next(iter(dists)))
    assert rootpair == {2: 1, 1: 56, 0: 126, -1: 56, -2: 1}, rootpair   # root_interactions: 126 at pairing 0, 56 at pairing 1
    plane8 = coxeter_plane(E8, 30)
    e8xy, s8 = project(E8, e8r, *plane8)
    e8P = [[round(x / s8, 12) for x in mv(E8, plane8[0])], [round(x / s8, 12) for x in mv(E8, plane8[1])]]   # xy(r) = (e8P[0]·r, e8P[1]·r)
    # the E series inside E8: cut nodes off the end of the long arm (Mathlib's labels: chain 0–2–3–4–5–6–7, node 1 on 3)
    chain_sys, prev_xy = [], None
    for name, nds, h, tri in [('E8', list(range(8)), 30, '(2,3,5)'), ('E7', list(range(7)), 18, '(2,3,4)'), ('E6', list(range(6)), 12, '(2,3,3)'),
                                ('D5', list(range(5)), 8, '(2,3,2)'), ('A4', list(range(4)), 5, '(2,3,1)')]:
        Cs = [[E8[i][j] for j in nds] for i in nds]
        idx = [k for k, r in enumerate(e8r) if all(r[j] == 0 for j in range(8) if j not in nds)]
        sub = [[e8r[k][j] for j in nds] for k in idx]
        assert sorted(map(tuple, sub)) == roots_of(Cs), name          # the parabolic subsystem's roots are exactly E8's roots in that span
        assert len(idx) == len(nds) * h, (name, len(idx))            # |Φ| = n·h
        a, b = coxeter_plane(Cs, h); xy, _ = project(Cs, sub, a, b)
        if prev_xy is not None:                                        # turn the picture to sit as close as it can to the bigger group's
            common = [(xy[t], prev_xy[k]) for t, k in enumerate(idx) if k in prev_xy]
            th = math.atan2(sum(p[0] * q[1] - p[1] * q[0] for p, q in common), sum(p[0] * q[0] + p[1] * q[1] for p, q in common))
            xy = [[round(x * math.cos(th) - y * math.sin(th), 6), round(x * math.sin(th) + y * math.cos(th), 6)] for x, y in xy]
        ex = exponents(Cs, h); assert len(ex) == len(nds), (name, ex)
        worder = 1
        for m in ex: worder *= m + 1
        chain_sys.append({'name': name, 'nodes': nds, 'h': h, 'tri': tri, 'idx': idx, 'xy': xy, 'exps': ex, 'W': worder})
        prev_xy = {k: xy[t] for t, k in enumerate(idx)}
    assert [c['W'] for c in chain_sys] == [696729600, 2903040, 51840, 1920, 120], [c['W'] for c in chain_sys]
    # below A4 the systems are reducible (no Coxeter plane of their own): keep A4's picture for the roots that remain
    for name, nds, wo, tri, comp in [('E3', [0, 1, 2], 12, '(2,3,0)', 'A2 × A1'), ('E2', [0], 2, '', 'A1'), ('E1', [], 1, '', 'no roots'), ('E0', [], 1, '', 'no roots: P²')]:
        idx = [k for k, r in enumerate(e8r) if any(r) and all(r[j] == 0 for j in range(8) if j not in nds)]
        Cs = [[E8[i][j] for j in nds] for i in nds]
        assert len(idx) == (len(roots_of(Cs)) if nds else 0), name
        chain_sys.append({'name': name, 'nodes': nds, 'h': None, 'tri': tri, 'comp': comp, 'idx': idx, 'xy': [prev_xy[k] for k in idx], 'exps': [], 'W': wo})
    assert [len(c['idx']) for c in chain_sys] == [240, 126, 72, 40, 20, 8, 2, 0, 0]
    # lines on the del Pezzo surface P² blown up at n points: classes aH − Σbᵢeᵢ with a² − Σbᵢ² = −1 and 3a − Σbᵢ = 1 (classical)
    import itertools
    lines = {}
    for n in range(0, 9):
        cnt = 0
        for a in range(0, 7):
            for b in itertools.product(range(-1, 4), repeat=n):
                if a * a - sum(x * x for x in b) == -1 and 3 * a - sum(b) == 1: cnt += 1
        lines[n] = cnt
    assert [lines[n] for n in range(9)] == [0, 1, 3, 6, 10, 16, 27, 56, 240], lines
    for c in chain_sys: c['lines'] = lines[int(c['name'][1])]
    def refl(i, v):
        Cv = mv(E8, v); w = list(v); w[i] -= Cv[i]; return w
    ang = []
    for r0 in e8r[:12]:
        v = list(r0)
        for i in reversed(range(8)): v = refl(i, v)          # the Coxeter element s_0 s_1 … s_7: s_7 acts first
        x0, y0 = (sum(a * b for a, b in zip(e8P[0], r0)), sum(a * b for a, b in zip(e8P[1], r0)))
        x1, y1 = (sum(a * b for a, b in zip(e8P[0], v)), sum(a * b for a, b in zip(e8P[1], v)))
        ang.append(math.atan2(x0 * y1 - y0 * x1, x0 * x1 + y0 * y1))
    assert all(abs(abs(a) - 2 * math.pi / 30) < 1e-9 for a in ang), ang   # eight flips turn the Coxeter plane by 2π/30
    d4xy, _ = project(D4, d4r, *coxeter_plane(D4, 6))
    # the shells vᵀE₈v = 2n, counted directly; ZE8_eq_zeta read coefficientwise says 240·σ₃(n)
    pts = lattice_points([[float(x) for x in r] for r in E8], 8)
    shells = {}
    for v in pts:
        q = sum(x * y for x, y in zip(v, mv(E8, v)))
        if q: shells.setdefault(q // 2, []).append(v)
    counts = {n: len(shells.get(n, [])) for n in range(1, 5)}
    assert all(counts[n] == 240 * sigma3(n) for n in counts), counts
    assert sorted(shells[1]) == e8r
    shxy = {n: [c for p in project(E8, shells[n], *plane8, scale=s8)[0] for c in (round(p[0], 3), round(p[1], 3))] for n in (1, 2, 3)}
    # a third axis from the Coxeter plane of exponent 11 (with exponents 1, 11, 19, 29 this is the H4 part of E8)
    a11, b11 = coxeter_plane(E8, 30, 11)
    Ca11 = mv(E8, a11); zr = [sum(Ca11[i] * r[i] for i in range(8)) for r in e8r]; z8 = max(abs(z) for z in zr)
    shz = {n: [round(sum(Ca11[i] * v[i] for i in range(8)) / z8, 3) for v in shells[n]] for n in (1, 2, 3)}
    rings = sorted({round(math.hypot(x, y), 4) for x, y in e8xy})
    assert len(rings) == 8 and all(sum(1 for x, y in e8xy if abs(math.hypot(x, y) - r) < 1e-3) == 30 for r in rings)
    # the golden sheets: g = c⁶ + c²⁴ for the Coxeter element c (c³⁰ = 1) satisfies g² + g − 1 = 0 and has trace −4; on the
    # exponent-m plane it acts by 2cos(2π·6m/30): 1/φ for m = 1, 11, 19, 29 and −φ for m = 7, 13, 17, 23
    Wc = coxeter_matrix(E8)
    mm8 = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
    Wp, pw = [[float(i == j) for j in range(8)] for i in range(8)], {}
    for k in range(1, 31): Wp = mm8(Wp, Wc); pw[k] = Wp
    assert max(abs(pw[30][i][j] - (i == j)) for i in range(8) for j in range(8)) < 1e-9          # coxE8_pow_thirty
    gE8 = [[pw[6][i][j] + pw[24][i][j] for j in range(8)] for i in range(8)]                    # goldE8_eq
    g2 = mm8(gE8, gE8)
    assert max(abs(g2[i][j] + gE8[i][j] - (i == j)) for i in range(8) for j in range(8)) < 1e-9   # goldE8_golden
    assert abs(sum(gE8[i][i] for i in range(8)) + 4) < 1e-9                                      # goldE8_trace
    phi = (1 + 5 ** 0.5) / 2
    a7, b7 = coxeter_plane(E8, 30, 7)
    for v, lam in ((plane8[0], 1 / phi), (plane8[1], 1 / phi), (a7, -phi), (b7, -phi)):
        gv = mv(gE8, v); assert max(abs(gv[i] - lam * v[i]) for i in range(8)) < 1e-9, lam
    e8xy7, _ = project(E8, e8r, a7, b7)
    rings7 = sorted({round(math.hypot(x, y), 4) for x, y in e8xy7})
    assert len(rings7) == 8 and all(sum(1 for x, y in e8xy7 if abs(math.hypot(x, y) - r) < 1e-3) == 30 for r in rings7)
    ringOf = lambda xy, rs: [min(range(8), key=lambda k: abs(math.hypot(*p) - rs[k])) for p in xy]
    r1, r7 = ringOf(e8xy, rings), ringOf(e8xy7, rings7)
    ringMap = sorted({(a, b) for a, b in zip(r1, r7)})
    assert len(ringMap) == 8 and len({a for a, _ in ringMap}) == 8, ringMap                      # the swap carries rings to rings
    intake = {}
    for n, stem in INTAKE.items():
        with open(P(stem + '.out'), encoding='utf-8') as f:
            m_ = re.search(r"'" + re.escape(n) + r"' depends on axioms: (\[[^\]]*\])", f.read())
        intake[n] = {'f': stem + '.lean', 'ax': m_.group(1) if m_ else None}
    with open(P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
        IG = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    for n in INTAKE_G:
        if n in IG:
            intake[n] = {'f': IG[n]['source'], 'ax': '[' + ', '.join(sorted(IG[n]['axioms'])) + ']'}
    # the record's own measurement of the index of the window form: the LIVE_PROOF.md paragraph as written, the verdict from compute/INDEX.md
    with open(P('LIVE_PROOF.md'), encoding='utf-8') as f:
        m_ = re.search(r'\*\*The photon pays for exactly one negative direction.*?(?=\n\s*\n)', f.read(), re.S)
    para = html.escape(' '.join(m_.group(0).split()), quote=False) if m_ else ''
    para = re.sub(r'`([^`]+)`', r'<span class="mono">\1</span>', re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', para))
    with open(P('compute', 'INDEX.md'), encoding='utf-8') as f:
        row = next((l for l in f if '| photon_index |' in l), '')
    rid, ver = re.search(r'\[([0-9-]+_photon_index)\]', row), re.search(r'\*\*([A-Z?]+)\*\*', row)
    pidx = {'id': rid.group(1) if rid else None, 'verdict': ver.group(1) if ver else None, 'para': para}
    A0 =[[0, -1] + [0] * 8, [-1, 0] + [0] * 8] + [[0, 0] + [float(x) for x in row] for row in E8]   # (−U) ⊕ E₈
    eig = jacobi_eigs([[float(x) for x in r] for r in A0])
    exps = [1, 7, 11, 13, 17, 19, 23, 29]
    expect = sorted([-1.0, 1.0] + [2 - 2 * math.cos(m * math.pi / 30) for m in exps])
    assert max(abs(x - y) for x, y in zip(eig, expect)) < 1e-9, (eig, expect)
    lv = R['RH.LadderRing.leech_values']['concl']
    leech = [int(x) for x in re.search(r'=\s*\[([0-9,\s]+)\]', lv).group(1).split(',')]
    assert leech[:3] == [1, 0, 196560], leech
    chain_note = ', '.join('%s %d roots |W| %d' % (c['name'], len(c['idx']), c['W']) for c in chain_sys)
    data = {'chain': chain_sys, 'e8P': e8P, 'leech': leech, 'nodes': nodes, 'E8': E8, 'D4': D4, 'e8r': e8r, 'e8xy': e8xy, 'd4r': d4r, 'd4xy': d4xy, 'A0': A0,
            'eig': [round(x, 10) for x in eig], 'exps': exps, 'wce': wce, 'shxy': shxy, 'shz': shz, 'counts': counts,
            'gold': {'xy7': e8xy7, 'r1': r1, 'r7': r7, 'rings1': rings, 'rings7': rings7, 'map': ringMap, 'phi': phi}, 'intake': intake, 'pidx': pidx, 'brandt': brandt_doubling(),
            'loc': loc, 'pro': pro, 'rootpair': [[k, rootpair[k]] for k in sorted(rootpair, reverse=True)]}
    blob =json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'geometry.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    print(f'geomview: {len(NAMED) - len(missing)} named statements found, missing: {missing or "none"}; E8 roots {len(e8r)} '
          f'(8 rings of 30 in the Coxeter plane), D4 roots {len(d4r)}; A0 spectrum {sum(x < 0 for x in eig)} negative, '
          f'{sum(x > 0 for x in eig)} positive, matches the E8 exponents; E series {chain_note}; E8 shells n = 1..4 {list(counts.values())} = 240·σ₃(n); Leech coefficients from leech_values {len(leech)}; WeilCohnElkies statements {wce}; '
          f'wrote dag/viewer/geometry.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Groups and geometry</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --c1:#2a78d6; --c2:#e87ba4; --band:rgba(98,102,110,.12);
  --div-neg:#e34948; --div-mid:#f0efec; --div-pos:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --c1:#3987e5; --c2:#d55181; --band:rgba(154,160,168,.14);
    --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --c1:#3987e5; --c2:#d55181; --band:rgba(154,160,168,.14);
  --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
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
section{scroll-margin-top:calc(var(--hdr,38px) + 10px)}
.stick{position:sticky;top:var(--hdr,38px);z-index:4;padding:8px 14px;box-shadow:0 6px 16px rgba(0,0,0,.10)}
.stick .controls{margin:0;gap:6px 22px} .stick .ctl{min-width:150px}
.spacer{flex:1}
main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 48px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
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
.b-intake{color:var(--live);border-color:var(--live)} .ax{color:var(--muted);font-family:var(--mono);font-size:11.5px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.grid3{display:grid;grid-template-columns:1fr 1fr 1.25fr;gap:14px}
@media (max-width:860px){.grid2,.grid3{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.halo{paint-order:stroke;stroke:var(--panel);stroke-width:3px}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:0 0 10px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:200px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden}
.seg button{font:inherit;font-size:13px;padding:5px 12px;border:0;background:var(--panel);color:var(--ink);cursor:pointer}
.seg button+button{border-left:1px solid var(--line)}
.seg button.on{background:var(--ink);color:var(--panel)}
.btn{font:inherit;font-size:13px;padding:6px 16px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink);cursor:pointer}
.btn:hover{background:var(--soft)}
.btn.on{background:var(--ink);color:var(--panel);border-color:var(--ink)}
.grid-sp{display:grid;grid-template-columns:minmax(0,1.3fr) minmax(0,1fr);gap:14px;align-items:start}
@media (max-width:860px){.grid-sp{grid-template-columns:1fr}}
.stats{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:0}
.stat b{display:block;font-size:19px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px} .stat.wide{grid-column:1 / -1}
table.data{border-collapse:collapse;font-size:12.5px;font-family:var(--mono);margin-top:6px}
table.data th,table.data td{border:1px solid var(--line);padding:3px 8px;text-align:right}
table.data th{color:var(--muted);font-weight:600}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.sw{display:inline-block;width:18px;height:3px;border-radius:2px;vertical-align:3px;margin-right:6px}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;vertical-align:0;margin-right:6px}
.chip{display:inline-block;width:14px;height:14px;border-radius:3px;vertical-align:-2px;margin-right:6px}
.facts div{margin:5px 0;font-size:14px}
.chain{display:flex;flex-wrap:wrap;align-items:center;gap:8px 10px;margin:4px 0 10px}
.node{border:1px solid var(--line);border-radius:10px;padding:6px 12px;background:var(--soft);font-size:14px;font-weight:600}
.arr{color:var(--muted);font-size:18px}
canvas.pc{display:block;width:100%;border-radius:8px}
.cvwrap{position:relative} .cvwrap svg{position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Groups and geometry</h1>
  <nav class="sec"><a href="#col-s">Collapse</a><a href="#e8-s">ζ on E8</a><a href="#walk8-s">Photon walk</a><a href="#fan-s">Fan</a><a href="#kerr3-s">Kerr rungs 3D</a><a href="#ergo-s">Ergospheres touch</a><a href="#wl-s">Wilson loops</a><a href="#pr-s">Prolate</a><a href="#touch-s">Touch angle</a><a href="#hp-s">Phases</a><a href="#tw-s">Twist</a><a href="#hs-s">Half-steps</a><a href="#yt-s">Torus doubling</a><a href="#yb-s">Hecke doubling</a><a href="#hod-s">Hodge index</a><a href="#spin-s">Walk home</a><a href="#home-s">Window space</a><a href="#gold-s">Golden sheets</a><a href="#wick-s">Wick</a><a href="#walk-s">Walk angle</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="cusp.html">Photon and cusp</a><a href="zeros.html">Zeros</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="col-s">
  <h2>The dimensions collapse: Z², Z⁴, E8</h2>
  <p class="lede">Each lattice has a spectrum: the Mellin transform of its theta function, the sum of e<sup>−πu²Q(v)</sup> over the nonzero
  lattice points v. Lean asks where its zeros in the strip may lie: on Re s = 1 for Z², on Re s = 1 or 3 for Z⁴, on Re s = 1 or 7 for E8.
  For E8 and Z⁴ that question is exactly RH; for Z² it is RH together with GRH for the character χ₄. Dimensions 8 and 4 collapse onto
  ζ's own line.</p>
  <div class="card" style="margin-bottom:14px"><div class="chain" id="col-chain"></div><div class="facts" id="col-facts"></div></div>
  <div class="grid3">
    <div class="chart"><h4>Z²</h4><div class="cap">its 8 nearest points (norm 1 and 2)</div><div id="c-z2"></div></div>
    <div class="chart"><h4>Z⁴: the 24 vectors of norm 2</h4><div class="cap">the D4 root system (Mathlib's <span class="mono">CartanMatrix.D 4</span>) in its Coxeter plane, h = 6</div><div id="c-d4"></div></div>
    <div class="chart"><h4>E8: the 240 roots</h4><div class="cap">vᵀE₈v = 2 for Mathlib's <span class="mono">CartanMatrix.E₈</span>, in the Coxeter plane, h = 30; lines join roots at 60°</div><div class="cvwrap" id="w-e8"><canvas class="pc" id="c-e8"></canvas><svg id="s-e8"></svg></div>
      <div class="controls" style="margin:8px 0 0"><button class="btn" id="e8flip" type="button">Flip in one mirror</button><button class="btn" id="e8floop" type="button">Keep flipping</button><button class="btn" id="e8reset" type="button">Reset</button></div>
      <div class="cap" id="e8flip-cap"></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>The E series inside E8, and the morphs between them</h4><div class="cap" id="ch-cap"></div>
    <div class="controls" style="margin:4px 0 8px"><span class="seg" id="chseg"></span><button class="btn" id="chwalk" type="button">Walk the chain</button><button class="btn" id="chflip" type="button">Flip in one mirror</button><button class="btn" id="chfloop" type="button">Keep flipping</button></div>
    <div class="cap" id="chflip-cap"></div>
    <div class="grid-sp"><div class="cvwrap" id="w-ch"><canvas class="pc" id="c-ch"></canvas></div>
      <div><div id="c-chdyn"></div><div class="stats" id="ch-stats" style="margin-top:10px"></div><p class="note" id="ch-note"></p></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>The E series as a stack, in 3D</h4>
    <div class="cap">one layer per group, E8 at the bottom up to E0 = P² at the top, each group's roots in its own Coxeter plane (turned to sit over the
    group below); a thread follows each root up through every layer that contains it, coloured by the layer where it drops out; drag to turn</div>
    <div class="controls" style="margin:4px 0 8px"><div class="ctl"><label for="es3fu">the flip in node 0's mirror: <b id="es3fuv">0%</b> of the way</label><input id="es3fu" type="range" min="0" max="1" step="0.01" value="0"></div><button class="btn" id="es3spin" type="button">Stop turning</button><button class="btn" id="es3thr" type="button">Hide threads</button><button class="btn" id="es3climb" type="button">Climb the stack</button><button class="btn" id="es3flip" type="button">Flip in node 0's mirror</button><button class="btn" id="es3floop" type="button">Keep flipping</button><button class="btn" id="es3flow" type="button">Show the flow</button></div>
    <div class="grid-sp"><div id="w-es3"><canvas id="c-es3" style="display:block;touch-action:none;cursor:grab"></canvas></div>
      <div><div class="stats" id="es3-stats"></div><p class="note" id="es3-note"></p></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>Where each spectrum vanishes</h4><div class="cap" id="strip-cap"></div><div id="c-strips"></div>
    <div class="legend"><span><span class="dot" style="background:var(--c1)"></span>from a zero ½ + iγ of ζ</span><span><span class="dot" style="background:var(--c2)"></span>from a zero ½ + iγ of L(s, χ₄)</span>
      <span><span class="dot" style="background:var(--panel);box-shadow:inset 0 0 0 1.5px var(--muted)"></span>Z⁴ only: zeros of 1 − 4<sup>1−s/2</sup> on Re s = 2, excluded in the Lean statement</span><span>dashed: the lines the statements allow</span></div></div>
  <p class="note" id="col-note"></p>
</section>

<section id="e8-s">
  <h2>Tracing ζ on E8</h2>
  <p class="lede">On its first line, s = 1 + 2it, the E8 spectrum is ζ(½ + it) times a factor that never vanishes there. Divide out that factor's size
  and what is left is ζ's own curve, turned by the factor's angle ψ(t); it passes through 0 at exactly ζ's zeros. On the second line, s = 7 + 2it, the
  spectrum is the mirror image of the first, the same zeros traced the other way round. Turn the two by the angle between the Kerr phase and ψ, in opposite
  senses, and both land on the real line as Hardy's Z(t).</p>
  <div class="card facts" id="e8-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="et">t from 0 to <b id="etv"></b></label><input id="et" type="range" min="10" max="80" step="0.5" value="40"></div>
    <div class="ctl"><label for="eu">turn by e<sup>±iu(θ − ψ)</sup>: u = <b id="euv"></b></label><input id="eu" type="range" min="0" max="1" step="0.01" value="0"></div>
    <button class="btn" id="eplay" type="button">Fold onto the real line</button><button class="btn" id="evflip" type="button">Flip s ↦ 8 − s</button><button class="btn" id="evloop" type="button">Keep flipping</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>The E8 spectrum on its two lines, divided by the size of its non-vanishing factor</h4><div class="cap" id="e8-cap"></div><div id="c-e8tr"></div>
      <div class="legend"><span><span class="sw" style="background:var(--div-pos)"></span>on Re s = 1</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--div-neg) 0 5px,transparent 5px 8px)"></span>on Re s = 7, its mirror</span>
        <span><span class="dot" style="background:var(--panel);box-shadow:inset 0 0 0 1.5px var(--ink)"></span>0: both pass here at every zero of ζ</span></div></div>
    <div><div class="stats" id="e8-stats"></div><p class="note" id="e8-note"></p></div>
  </div>
  <h3 style="font-size:17px;margin:26px 0 4px">The trace, broken out by shell</h3>
  <p class="lede">On the line the shell sum Σ 240σ₃(n)(2n)<sup>−w</sup> diverges, so the spectrum cannot be split shell by shell there directly. Cutting E8's theta integral at the
  self-dual point y = 1 does split it exactly: Λ<sub>E8</sub>(w) = −1/w − 1/(4 − w) + Σ<sub>n</sub> 240σ₃(n)·T<sub>n</sub>(w), with T<sub>n</sub>(w) = ∫₁^∞ e<sup>−2πny</sup>(y<sup>w−1</sup> + y<sup>3−w</sup>)dy.
  The first term comes from the origin, the photon; each shell adds its own term, falling off like e<sup>−2πn</sup>. On the line w = ½ + it they cancel: the photon and the shells agree to
  about e<sup>−πt/2</sup>, and what survives the cancellation is ζ's trace.</p>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="bst">w = ½ + it, t = <b id="bstv"></b> (s = 1 + 2it)</label><input id="bst" type="range" min="0.5" max="20" step="0.01" value="10"></div>
    <button class="btn" id="bszero" type="button">ζ's first zero</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>Adding the shells one at a time</h4><div class="cap" id="bs-cap"></div><div id="c-bshell"></div>
      <div class="legend"><span><span class="dot" style="background:var(--ink)"></span>the photon term alone</span><span><span class="dot" style="background:var(--c1)"></span>after shell 1, 2, …</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--c2) 0 5px,transparent 5px 8px)"></span>|Λ<sub>E8</sub>| from 240·2<sup>−w</sup>ζ(w)ζ(w − 3)</span></div></div>
    <div><div class="stats" id="bs-stats"></div><p class="note" id="bs-note"></p></div>
  </div>
  <h3 style="font-size:17px;margin:26px 0 4px">The shells</h3>
  <p class="lede">E8's theta function counts lattice vectors by length: shell n holds the v with vᵀE₈v = 2n. Read coefficient by coefficient, the sealed
  identity Z<sub>E8</sub>(w) = 240·2<sup>−w</sup>ζ(w)ζ(w − 3) says shell n holds 240·σ₃(n) vectors, σ₃(n) the sum of the cubes of n's divisors. Here the shells are
  counted directly from Mathlib's E₈ matrix and drawn in the same Coxeter plane as the roots.</p>
  <div class="grid-sp">
    <div class="chart"><h4>Shells 1, 2, 3 in the Coxeter plane</h4><div class="cap" id="sh-cap"></div>
      <div class="controls" style="margin:4px 0 6px"><span class="seg" id="shseg"></span></div>
      <div class="cvwrap" id="w-sh"><canvas class="pc" id="c-sh"></canvas></div>
      <div class="legend" id="sh-legend"></div></div>
    <div>
      <div class="chart"><h4>Shell sizes</h4><div class="cap">counted from Mathlib's E₈ (n ≤ 4) against 240·σ₃(n)</div><div id="sh-table"></div></div>
      <div class="chart" style="margin-top:14px"><h4>Every prime is a photon for E8</h4><div class="cap">σ₃(p)/p<sup>3/2</sup> = p<sup>3/2</sup> + p<sup>−3/2</sup> against the cusp band [−2, 2]</div><div id="c-hecke"></div></div>
    </div>
  </div>
  <p class="note" id="sh-note"></p>
</section>

<section id="walk8-s">
  <h2>The photon walks on E8</h2>
  <p class="lede">Let a walker diffuse in 8-dimensional space with the points of E8 identified, so it lives on the torus ℝ⁸/E8. After time τ, its paths
  that wind around by a lattice vector v carry weight e<sup>−π|v|²/τ</sup>. The path that never winds is the photon: alone, it gives the free-space density
  τ<sup>−4</sup>, blind to the lattice. As τ grows the walker feels the shells one by one, 240 roots, then 2160, then 6720, and in the end spreads evenly
  over the torus, density 1. Take the photon and the even spread out of the return density and what is left is the lattice's own part: it is −1 early,
  before the spread has formed, and fades to 0 late, and its spectrum vanishes exactly at ζ's zeros.</p>
  <div class="card facts" id="w8-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="w8t">time τ = <b id="w8tv"></b></label><input id="w8t" type="range" min="-1" max="1" step="0.005" value="-0.45"></div>
    <div class="ctl"><label for="w8u">the flip τ ↦ 1/τ: <b id="w8uv">0%</b> of the way (paths and modes trade places at τ = 1)</label><input id="w8u" type="range" min="0" max="1" step="0.01" value="0"></div>
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">light up</span><span class="seg" id="w8mode"><button type="button" data-m="paths" class="on">paths, e<sup>−π|v|²/τ</sup></button><button type="button" data-m="modes">modes, e<sup>−πτ|v|²</sup></button></span></div>
    <button class="btn" id="w8play" type="button">Let it walk</button><button class="btn" id="w8flip" type="button">Flip τ ↦ 1/τ</button><button class="btn" id="w8spin" type="button">Pause rotation</button>
  </div></div>
  <div class="grid-sp">
    <div class="chart"><h4>E8 in 3D: the origin and shells 1–3</h4><div class="cap" id="w8-cap"></div>
      <div class="cvwrap" id="w-w8" style="cursor:grab"><canvas class="pc" id="c-w8"></canvas></div>
      <div class="legend"><span><span class="dot" style="background:var(--ink)"></span>the origin: the path that never winds, the photon</span><span><span class="dot" style="background:var(--c1)"></span>a lattice vector, brightness on a log scale of its weight (10⁻⁶ dark, 1 full)</span><span>the origin's size is its share</span><span>drag to turn it</span></div></div>
    <div><div class="stats" id="w8-stats"></div>
      <div class="chart" style="margin-top:14px"><h4>Where the walker is: shares of the return density</h4><div class="cap">the photon, shells 1, 2, 3, and every farther shell, against τ</div><div id="c-w8share"></div><div class="legend" id="w8-legend"></div></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>Return density K(τ) against the photon τ<sup>−4</sup> and the even spread 1</h4><div class="cap">log scales; the two pictures, paths and modes, give the same K(τ), and they are each other's mirror under τ ↔ 1/τ, meeting at τ = 1</div><div id="c-w8K"></div></div>
  <p class="note" id="w8-note"></p>
</section>

<section id="fan-s">
  <h2>The dimension fan</h2>
  <p class="lede">Write w = s/2. For an even unimodular lattice in dimension D, and for the Z² and Z⁴ rungs, ζ's zeros walk on two lines: Re w = ½,
  the photon line, and the spin axis Re w = (D − 1)/2, ζ's copy. The two are mirror images in the middle line Re w = D/4, where the zeros of cusp forms sit.
  The three lines are equally spaced and meet only at D = 2. Up to D = 16 the middle line is empty and the spectrum is ζ alone; at D = 24 Ramanujan's Δ
  arrives on it (Leech), and at D = 32 the cusp form ΔE₄. Slide β to put a zero of ζ off the line: its copies cross the middle line at D = 4β, inside the band
  2 &lt; D ≤ 4, and RH says no such crossing happens.</p>
  <div class="card facts" id="fan-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="fb">a zero of ζ at β + iγ, with β = <b id="fbv"></b></label><input id="fb" type="range" min="0.5" max="0.95" step="0.005" value="0.5"></div>
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">lattice</span><span class="seg" id="fseg"></span></div>
  </div></div>
  <div class="chart"><h4>Re w against the dimension D</h4><div class="cap" id="fan-cap"></div><div id="c-fan"></div>
    <div class="legend"><span><span class="sw" style="background:var(--c1)"></span>ζ's lines: ½ and (D − 1)/2</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--c2) 0 5px,transparent 5px 8px)"></span>the middle line D/4: cusp forms</span>
      <span><span class="sw" style="background:var(--div-neg)"></span>the four lines of a zero at β, when β ≠ ½</span><span><span class="chip" style="background:var(--band)"></span>2 &lt; D ≤ 4, where an off-line zero would cross</span>
      <span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--muted) 0 2px,transparent 2px 5px)"></span>ζ's trivial zeros −2, −4, … carried into the strip: real zeros w = D/2 − 1 − 2j</span><span>× a rung where one lands on the corner: D = 12, 20, 28</span></div></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4 id="fs-h"></h4><div class="cap" id="fs-cap"></div><div id="c-fstrip"></div>
      <div class="legend" id="fs-legend"></div></div>
    <div class="chart"><h4>Leech's shells, from τ</h4><div class="cap">Θ<sub>Leech</sub> = Θ<sub>E8</sub>³ − 720Δ, so shell n holds (65520/691)(σ₁₁(n) − τ(n)) vectors</div><div id="leech-table"></div></div>
  </div>
  <p class="note" id="fan-note"></p>
</section>

<section id="kerr3-s">
  <h2>The rungs as Kerr black holes, in 3D</h2>
  <p class="lede">Each rung D is read as a Kerr black hole with mass M = D/4 and spin a = √(D − 1)/2. Its inner horizon sits at r₋ = ½, ζ's critical line,
  for every D. Its outer horizon sits at r₊ = (D − 1)/2, ζ's copy, and moves out as D grows, carrying ζ's zeros with it. The flip r ↦ 2M − r that swaps the
  horizons is the functional equation's mirror, and the radius M = D/4 between them is the corner where the ergosurfaces meet and the cusp forms live. As D
  falls to 2 the outer horizon comes back down onto the inner one: the extremal hole, where everything collapses onto ζ's line. Press <b>Move the horizon</b>.</p>
  <div class="card facts" id="k3-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="k3d">rung D = <b id="k3dv"></b></label><input id="k3d" type="range" min="2" max="32" step="0.01" value="8"></div>
    <div><span class="seg" id="k3seg"></span></div>
    <button class="btn" id="k3play" type="button">Move the horizon</button><button class="btn" id="k3flip" type="button">Flip r ↦ 2M − r</button><button class="btn" id="k3floop" type="button">Keep flipping</button>
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">scale</span><span class="seg" id="k3scale"><button type="button" data-s="fixed">fixed: see it move</button><button type="button" data-s="fit" class="on">fit: see the shape</button></span></div>
    <div class="ctl" style="min-width:200px"><label for="k3b">an off-line zero at β + 18i, β = <b id="k3bv"></b></label><input id="k3b" type="range" min="0.5" max="0.95" step="0.005" value="0.5"></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The Kerr hole of rung D</h4><div class="cap" id="k3-cap"></div><div class="cvwrap" id="w-k3a" style="cursor:grab"><canvas class="pc" id="c-k3a"></canvas></div>
      <div class="legend"><span><span class="sw" style="background:var(--c1)"></span>outer horizon r₊ = (D − 1)/2</span><span><span class="sw" style="background:var(--c1);opacity:.45"></span>inner horizon r₋ = ½</span>
        <span><span class="sw" style="background:var(--muted)"></span>outer ergosurface</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--c2) 0 5px,transparent 5px 8px)"></span>r = M = D/4, the corner</span><span><span class="sw" style="background:var(--ink)"></span>ring singularity, radius a</span><span>drag to turn; the horizons spin at their own rates Ω±</span></div></div>
    <div class="chart"><h4>The fan in 3D: D across, Re w deep, Im w up</h4><div class="cap" id="k3b-cap"></div><div class="cvwrap" id="w-k3b" style="cursor:grab"><canvas class="pc" id="c-k3b"></canvas></div>
      <div class="legend"><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--ink) 0 2px,transparent 2px 5px)"></span>on the floor (Im w = 0): ζ's trivial zeros carried in</span><span><span class="sw" style="background:var(--c1)"></span>ζ's zeros: one thread on the inner sheet, one riding the outer sheet</span><span><span class="dot" style="background:var(--c2)"></span>Δ's and ΔE₄'s zeros on the corner sheet</span>
        <span><span class="sw" style="background:var(--div-neg)"></span>an off-line zero's threads</span><span>the bright slice is rung D</span></div></div>
  </div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The rungs in the U plane: x = (r₊, r₋)</h4><div class="cap">U(x, x) = 2r₊r₋ = 2a², U(H, x) = r₊ + r₋ = 2M, H = e + f the photon; hyperbolas are spin levels, slope −1 lines are mass levels</div><div id="c-k3u"></div>
      <div class="legend"><span><span class="dot" style="background:var(--c1)"></span>rung D at (r₊, ½)</span><span><span class="dot" style="background:var(--panel);box-shadow:inset 0 0 0 1.5px var(--c1)"></span>its flip (½, r₊)</span><span><span class="dot" style="background:var(--c2)"></span>(M, M), the corner, on the photon line</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--ink) 0 5px,transparent 5px 8px)"></span>photon line e = f: extremal</span></div></div>
    <div><div class="chart"><h4>Along U's hyperbolic line: packing toward the cusp</h4><div class="cap">y = ½ log(r₊/r₋), the distance from the photon in the positive cone; the null directions e = 0 and f = 0 are the cusps at ±∞</div><div id="c-k3y"></div></div>
      <div class="card facts" id="k3u-facts" style="margin-top:14px"></div></div>
  </div>
  <div class="stats" id="k3-stats" style="margin-top:14px;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))"></div>
  <p class="note" id="k3-note"></p>
</section>

<section id="ergo-s">
  <h2>Where the two ergospheres touch</h2>
  <p class="lede">The flip r ↦ 2M − r exchanges the two horizons and the two ergospheres. At real angles the ergospheres never meet. Continue the polar angle
  past the pole into imaginary values and they do: at the angle iy with y = ½ log(r₊/r₋) both surfaces are at r = M, the one radius the flip leaves alone. So the
  outer ergosphere, the inner one and the bridges through the poles make one closed loop, and the flip turns that loop over, outer half onto inner half, with the
  touching points held fixed. Carried round the axis, the loop sweeps out a surface shaped like a torus whose two halves are the two spheres. For the fold rung D
  the angle is ½ log(D − 1), the half-width of a window of level D − 1. The loop and the torus are a picture of three intake statements: no Lean statement says
  torus, and the intake notes record that the involution has not been tested against any RH statement.</p>
  <div class="card facts" id="ergo-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="egd">rung D = <b id="egdv"></b></label><input id="egd" type="range" min="2.2" max="32" step="0.1" value="8"></div>
    <div class="ctl"><label for="egu">the flip r ↦ 2M − r: <b id="eguv"></b> of the way</label><input id="egu" type="range" min="0" max="1" step="0.01" value="0"></div>
    <div class="ctl"><label for="egk">the cycle winds <b id="egkv"></b> times round the loop</label><input id="egk" type="range" min="1" max="6" step="1" value="2"></div>
    <div><button class="btn" id="egplay" type="button">Flip</button> <button class="btn" id="egdplay" type="button">Play the dimension</button> <button class="btn" id="egwalk" type="button">Walk</button></div>
  </div></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The loop in space</h4>
      <div class="cvwrap" id="w-ergo" style="cursor:grab;touch-action:none"><canvas class="pc" id="c-ergo"></canvas></div>
      <div class="legend"><span><span class="chip" style="background:var(--c1)"></span>outer ergosphere</span><span><span class="chip" style="background:var(--c2)"></span>inner ergosphere</span><span><span class="chip" style="background:var(--ink)"></span>where they touch, r = M</span></div>
      <div class="cap" style="margin-top:6px">the meridian of each ergosphere at real angles (solid, in the plane of the page's axis), and its continuation to imaginary angles (dashed, turned a quarter turn out of that plane). Drag to turn.</div></div>
    <div class="chart"><h4>The torus: the loop carried round the axis, and a cycle wound on it</h4>
      <div class="cvwrap" id="w-etor" style="cursor:grab;touch-action:none"><canvas class="pc" id="c-etor"></canvas></div>
      <div class="legend"><span><span class="chip" style="background:var(--c1)"></span>the outer ergosphere's half</span><span><span class="chip" style="background:var(--c2)"></span>the inner ergosphere's half</span><span><span class="chip" style="background:var(--ink)"></span>the two circles r = M the flip fixes</span><span><span class="chip" style="background:var(--live)"></span>the cycle</span></div>
      <div class="cap" id="etor-cap" style="margin-top:6px"></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>The same loop, unrolled: two walkers, flip and reflection</h4><div class="cap" id="ergo2-cap"></div><div id="c-ergo2"></div>
      <div class="legend"><span><span class="chip" style="background:var(--live)"></span>walker A, home at the outer equator</span><span><span class="chip" style="background:var(--equiv)"></span>walker B, home at the ring</span><span><span class="chip" style="background:var(--c1);opacity:.45"></span>outer ergosphere side</span><span><span class="chip" style="background:var(--c2);opacity:.45"></span>inner side</span><span><span class="chip" style="background:var(--ink)"></span>the touches, where the flip acts</span></div></div>
    <div class="stats" id="ergo-stats"></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>How they touch, as D grows</h4><div class="cap" id="etch-cap"></div>
    <div class="grid2"><div><div id="c-etz"></div>
        <div class="legend"><span><span class="chip" style="background:var(--c1)"></span>outer ergosphere past the pole</span><span><span class="chip" style="background:var(--c2)"></span>inner</span><span><span class="chip" style="background:var(--live)"></span>their common tangent at the touch</span><span><span class="chip" style="background:var(--muted)"></span>osculating circle</span></div></div>
      <div><div id="c-etd1"></div><div id="c-etd2"></div></div></div></div>
  <p class="note" id="ergo-note"></p>
</section>

<section id="wl-s">
  <h2>The step from level 3 to 4: two Kerr holes and their Wilson loops</h2>
  <p class="lede">At every level 3 ≤ y &lt; 5 the primes are 2 and 3, and the certificate kernel is one function of τ: the archimedean kernel plus
  the whole Euler term of each prime. Each Euler term is the Poisson kernel of a Kerr hole at the Kerr angle θ = τ log p: rung 3 for the prime 2,
  rung 4, the photon rung, for the prime 3. Split the other way, the same kernel is the continuous kernel minus the flip minus twice the Wilson
  loops of 2 and 3, a loop of p wound k times weighing log p · p<sup>−k/2</sup> cos(kτ log p). A certificate for level 4 adds loops of 2 and 3
  beyond the level (8, 16, … and 9, 27, …) with any weights, and a multiple of the photon kernel, so that one explicit function of τ is
  nonnegative; the same certificate gives the widening step at n = 3, the first open instance of <span class="mono">widen_core_ge_three</span>.
  Whether such weights exist is open, and no run has been made.</p>
  <div class="card facts" id="wl-facts" style="margin-bottom:14px"></div>
  <div class="chart"><h4>The level-3 kernel, piece by piece</h4><div class="cap" id="wl-cap"></div><div id="c-wl"></div>
    <div class="legend"><span><span class="sw" style="background:var(--ink);height:3px"></span>E₃, the kernel</span><span><span class="sw" style="background:var(--muted)"></span>k(τ), the archimedean kernel</span><span><span class="sw" style="background:var(--c1)"></span>the Euler term of 2 (rung 3)</span><span><span class="sw" style="background:var(--c2)"></span>the Euler term of 3 (rung 4)</span><span><span class="chip" style="background:var(--div-neg);opacity:.35"></span>E₃ &lt; 0</span></div></div>
  <div style="margin-top:14px">
    <div class="card stick"><div class="controls">
      <div class="ctl"><label for="wtd">a third rung D = <b id="wtdv"></b>, with p = D − 1</label><input id="wtd" type="range" min="2" max="32" step="0.01" value="12"></div>
      <div class="ctl"><label for="wtu">the flip r ↦ 2M − r on every hole: <b id="wtuv"></b> of the way</label><input id="wtu" type="range" min="0" max="1" step="0.01" value="0"></div>
      <div><button class="btn" id="wtflip" type="button">Flip</button> <button class="btn" id="wtpush" type="button">Push the loops down to rung 2</button></div>
    </div></div>
    <div class="chart" style="margin-top:14px"><h4>Where the throats are: the complex τ plane</h4>
      <div id="c-wt"></div><div class="stats" id="wt-stats" style="margin-top:10px;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))"></div><div class="cap" id="wt-cap" style="margin-top:8px"></div></div>
    <div class="grid2" style="margin-top:14px">
      <div class="chart"><h4>The rung's loops, by length</h4><div id="c-wp"></div><div class="cap" id="wp-cap" style="margin-top:6px"></div></div>
      <div class="chart"><h4>The rung's Euler term, and where it goes at rung 2</h4><div id="c-we"></div><div class="cap" id="we-cap" style="margin-top:6px"></div></div>
    </div>
    <p class="note" id="wp-note"></p>
  </div>
  <div class="chart" style="margin-top:14px"><h4>Trying a certificate for level 4</h4><div class="cap" id="wc-cap"></div>
    <div class="controls" style="margin:4px 0 6px">
      <div class="ctl"><label for="wcc">photon multiple c = <b id="wccv"></b></label><input id="wcc" type="range" min="0" max="8" step="0.01" value="0"></div>
      <div class="ctl"><label for="wa0">loop 8 = 2³, weight a₀ = <b id="wa0v"></b></label><input id="wa0" type="range" min="-4" max="4" step="0.01" value="0"></div>
      <div class="ctl"><label for="wa1">loop 16 = 2⁴, weight a₁ = <b id="wa1v"></b></label><input id="wa1" type="range" min="-4" max="4" step="0.01" value="0"></div>
      <div class="ctl"><label for="wb0">loop 9 = 3², weight b₀ = <b id="wb0v"></b></label><input id="wb0" type="range" min="-4" max="4" step="0.01" value="0"></div>
      <div class="ctl"><label for="wb1">loop 27 = 3³, weight b₁ = <b id="wb1v"></b></label><input id="wb1" type="range" min="-4" max="4" step="0.01" value="0"></div>
      <button class="btn" id="wcz" type="button">All weights to 0</button>
    </div>
    <div class="grid-sp"><div id="c-wc"></div><div class="stats" id="wc-stats"></div></div></div>
  <p class="note" id="wl-note"></p>
</section>

<section id="pr-s">
  <h2>The ground state and the letter's prolate function</h2>
  <p class="lede">Connes's letter gives explicit functions to converge through: k<sub>λ</sub> = ℰ(h<sub>λ</sub>), built from two prolate functions
  on [−λ, λ], whose transforms tend to Ξ on the strip |Im z| &lt; ½ (its Fact 6.4, stated in Lean, not proved). The transform of ℰ(f) is
  ζ(½ + iz) times the transform of f, so the approximants carry ζ's zeros wherever they are: Fact 6.4 has no primes in it and says nothing
  about where the zeros lie. RH is in the other half: the ground state of the form built from the primes up to x, whose transform has only real
  zeros (Theorem 6.1), has to be close to k<sub>λ</sub> at λ = √x. The intake door through a gap and a trial energy turns that closeness into
  two numbers per level: with gap δ above the bottom and trial excess η, it asks M̄ · √(η/δ) → 0 together with Fact 6.4. The run measured the
  distance d itself at the 201 stored levels x = 1.5 … 4.</p>
  <div class="card facts" id="pr-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="prx">level x = <b id="prxv"></b></label><input id="prx" type="range" min="0" max="50" step="1" value="50"></div>
    <div><button class="btn" id="prplay" type="button">Climb the levels</button></div>
  </div></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The ground state of the level-x form</h4><div class="cap" id="prg-cap"></div><div id="c-prg"></div><div class="legend" id="prg-legend"></div></div>
    <div class="chart"><h4>How far it is from the letter's trial function</h4><div class="cap" id="prd-cap"></div><div id="c-prd"></div><div class="legend" id="prd-legend"></div></div>
  </div>
  <div class="stats" id="pr-stats" style="margin-top:14px;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))"></div>
  <p class="note" id="pr-note"></p>
</section>

<section id="touch-s">
  <h2>The touch angle: where the primes enter, and E8's shells</h2>
  <p class="lede">On rung D the Kerr hole has M = D/4 and a = √(D − 1)/2, and its two ergospheres meet at one imaginary polar angle, the touch
  angle τ<sub>D</sub> = ½ log(D − 1), where a cosh τ<sub>D</sub> = M. The intake file TouchStep reads that angle two ways. As a window's edge: a
  window of level n is supported inside the touch angle of rung n + 1, and the integer n enters the prime sum at the frequency log n = 2τ<sub>n+1</sub>,
  at the reach of the windows below it, where their autocorrelation is zero. So the step from level n to n + 1 is a dilation by the ratio of two
  touch angles, log(n + 1)/log n, and RH is the statement that what is left after the stretch is never negative. As E8's shells: the touch equation
  (√p/2) cosh τ = (p + 1)/4 on rung p + 1 turns σ₃(p) = 1 + p³ into e<sup>3τ</sup> · 2cosh 3τ, a cubic in x = 2cosh τ, so the shell of E8 at a
  prime p holds 240 times that many vectors. No door applies the shell statements; the step statements say RH again, with the step as the open input.</p>
  <div class="card facts" id="touch-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="tsn">n = <b id="tsnv"></b>: the step from level n to n + 1, on rung n + 1</label><input id="tsn" type="range" min="2" max="40" step="1" value="7"></div>
    <div><button class="btn" id="tsplay" type="button">Climb</button></div>
  </div></div>
  <div class="chart" style="margin-top:14px"><h4>Where n + 1 enters: the prime sum and its stretch</h4><div class="cap" id="tsd-cap"></div><div id="c-tsd"></div>
    <div class="legend"><span><span class="sw" style="background:var(--c1)"></span>the points log m of level n + 1 (bar: Λ(m)/√m)</span><span><span class="sw" style="background:var(--c2)"></span>the same points compressed by λ</span><span><span class="chip" style="background:var(--accent);opacity:.18"></span>the reach of a level-n window, u ≤ log n = 2τ<sub>n+1</sub></span></div></div>
  <div class="stats" id="ts-stats" style="margin-top:14px;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))"></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>One root's view of E8</h4><div class="cap" id="tsr-cap"></div><div id="c-tsr"></div></div>
    <div class="chart"><h4>The shells against the touch formula</h4><div class="cap" id="tss-cap"></div><div id="c-tss"></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>The shells tree: two steps from the origin</h4><div class="cap" id="str-cap"></div>
    <div class="controls" style="margin:6px 0 8px"><button class="btn" id="strl-fcc" type="button">fcc (D3), 12 roots</button><button class="btn" id="strl-D4" type="button">D4, 24 roots</button><button class="btn" id="strl-E8" type="button">E8, 240 roots</button></div>
    <div class="grid2"><div><h4 style="margin:0 0 4px">In the plane of v and w</h4><div id="c-strp"></div></div><div><h4 style="margin:0 0 4px">The tree, with every path counted</h4><div id="c-strt"></div></div></div>
    <div class="facts" id="str-facts" style="margin-top:8px"></div></div>
  <p class="note" id="touch-note"></p>
</section>

<section id="hp-s">
  <h2>The rungs as phases: confined below the photon rung</h2>
  <p class="lede">The sealed file HawkingPage reads the fold rungs as temperatures of free N = 4 Yang–Mills theory on S³ (the paper
  hexagon:2611.00175v1). Its single-letter partition function is z(y) = 2y²(3 − y)/(1 − y)³ in the Boltzmann variable y; the theory is confined
  while z &lt; 1, and its Hagedorn point z = 1 is y<sub>H</sub> = 2 − √3. Rung D gets the variable y<sub>D</sub> = (√(D − 1) − 1)/(√(D − 1) + 1) =
  tanh(τ<sub>D</sub>/2), τ<sub>D</sub> the touch angle of the section above. Then the photon rung D = 4 is the Hagedorn point and no other rung is, and
  the mass of the Polyakov loop is m₁² = 1 − z(y<sub>D</sub>) = √(D − 1)(4 − D)/2: positive (confined) below rung 4, negative above. RH is the
  statement that every confined rung is definite. The open input is the rungs 2 &lt; D &lt; 4, the corner the sealed <span class="mono">rh_iff_corner</span>
  already names, here as one phase of a gauge theory; the hotter rungs D &gt; 4 are not in it.</p>
  <div class="card facts" id="hp-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="hpd">rung D = <b id="hpdv"></b></label><input id="hpd" type="range" min="2.02" max="12" step="0.01" value="3"></div>
    <div><button class="btn" id="hpplay" type="button">Heat through the rungs</button></div>
  </div></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The letter count z(y)</h4><div class="cap" id="hpz-cap"></div><div id="c-hpz"></div></div>
    <div class="chart"><h4>The Polyakov loop's mass on each rung</h4><div class="cap" id="hpm-cap"></div><div id="c-hpm"></div></div>
  </div>
  <div class="stats" id="hp-stats" style="margin-top:14px;grid-template-columns:repeat(auto-fit,minmax(150px,1fr))"></div>
  <p class="note" id="hp-note"></p>
</section>

<section id="tw-s">
  <h2>Prograde and retrograde: the twist of an Euler term</h2>
  <p class="lede">Each Euler term of the certificate kernel is 1 − P<sub>r</sub>(θ), the Poisson kernel of the prime's Kerr hole with r = 1/√p, at the
  angle θ = τ log p. Reverse the hole's spin, r ↦ −r, and the kernel moves half a period: P<sub>−r</sub>(θ) = P<sub>r</sub>(θ + π). The term and its
  twisted copy add to twice the term of the squared radius at the doubled angle, the term of p². The twisted copy is a term of a form, that of a
  quadratic field in which p is inert; the copy with the horizons exchanged is not. Twisting does not remove the dip: each term is at least
  −2q/(1 − q), so the floor goes from −2/(√p − 1) for one term to −2/(p − 1) for the pair. Slide the twist from 0 (prograde) to 1 (retrograde).</p>
  <div class="card facts" id="tw-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="twp">the prime's rung p + 1, p = <b id="twpv"></b></label><input id="twp" type="range" min="2" max="31" step="0.01" value="3"></div>
    <div class="ctl"><label for="twt">the twist θ ↦ θ + tπ, t = <b id="twtv"></b></label><input id="twt" type="range" min="0" max="1" step="0.01" value="1"></div>
  </div></div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>The term, its twisted copy and their mean</h4><div class="cap" id="tw-cap"></div><div id="c-tw"></div>
      <div class="legend"><span><span class="sw" style="background:var(--c1)"></span>1 − P<sub>r</sub>(θ), prograde</span><span><span class="sw" style="background:var(--c2)"></span>1 − P<sub>r</sub>(θ + tπ)</span><span><span class="sw" style="background:var(--ink)"></span>their mean</span><span><span class="sw" style="background:var(--accent)"></span>1 − P<sub>r²</sub>(2θ), the term of p² (dashed)</span></div></div>
    <div class="stats" id="tw-stats"></div>
  </div>
  <p class="note" id="tw-note"></p>
</section>

<section id="hs-s">
  <h2>The Hurwitz half-steps on SU(2): their letters by spin</h2>
  <p class="lede">From the Yang–Mills folder. A Hurwitz quaternion α of norm p, divided by √p, is a unit quaternion, an element of SU(2): the half-steps of
  norm p are a finite set of points of the gauge group, 24, 24 and 96 of them at p = 1, 2, 3, and the uniform measure on them is a one-link weight. Its
  letter on the representation of spin n/2 is the mean over the half-steps of the normalised character, sin((n + 1)φ)/((n + 1) sin φ) with 2cos φ = tr α/√p.
  Up to spin 5/2 the mean is zero, as it is for the Haar measure, and so is the summed operator, not only its trace. From spin 3 on, the half-steps of norm p
  act as a whole number times the projection on the vectors the 24 units fix: −8 and 12 at spin 3, 16 and −156 at spin 4, the coefficients a₂, a₃ that
  LMFDB lists for the newforms of level 2 and weight n + 2. The Lean proves those numbers as eigenvalues; that they are coefficients of modular forms is
  Eichler and Jacquet–Langlands, classical and not proved there. The half-step weight is not Wilson's weight, it is invariant under the 24 units only,
  and no door applies these statements.</p>
  <div class="card facts" id="hs-facts" style="margin-bottom:14px"></div>
  <div class="card stick"><div class="controls">
    <div class="ctl"><label for="hsn">spin n/2 with n = <b id="hsnv"></b></label><input id="hsn" type="range" min="0" max="16" step="1" value="6"></div>
    <div><button class="btn" id="hsp1" type="button">norm 1: the 24 units</button> <button class="btn" id="hsp2" type="button">norm 2</button> <button class="btn" id="hsp3" type="button">norm 3</button></div>
  </div></div>
  <div class="grid2" style="margin-top:14px">
    <div class="chart"><h4>The half-steps of norm p, as points of SU(2)</h4>
      <div class="cvwrap" id="w-hs3" style="cursor:grab;touch-action:none"><canvas class="pc" id="c-hs3"></canvas></div><div class="legend" id="hs3-leg"></div><div class="cap" id="hs3-cap" style="margin-top:6px"></div></div>
    <div class="chart"><h4>The half-steps on the character of spin n/2</h4><div class="cap" id="hsc-cap"></div><div id="c-hsc"></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>The letters by spin</h4><div class="cap" id="hsl-cap"></div><div id="c-hsl"></div><div id="hs-tab" style="overflow-x:auto;margin-top:8px"></div></div>
  <p class="note" id="hs-note"></p>
</section>

<section id="yt-s">
  <h2>The torus that doubles: the trace route to a mass gap</h2>
  <p class="lede">From the Yang–Mills folder. A lattice theory on a torus with time period n and space period w has the partition function
  Z(n, w) = Tr Kⁿ = Σ λᵢⁿ, K the transfer operator across one time step. Take two copies of the torus, cut each along a time slice and join them
  crosswise: they are one torus of period 2n. The defect p = 2 log Z(n, w) − log Z(2n, w) is what that joining costs. It is −log Σ tᵢ² for the
  weights tᵢ = λᵢⁿ / Z, so it is zero exactly when the whole trace sits on the top eigenvalue. q is the same across a space line, and
  Δ = 4 log Z(n, w) − log Z(2n, 2w) joins four copies into the torus of twice the side; everything proportional to the area cancels in Δ.
  The Lean recursion: if Δ ≤ 2⁻¹⁰ at one box, doubling the box at most squares it (times 64), so it falls doubly exponentially, and the second
  eigenvalue stays below e<sup>−log 2 / n</sup> times the first at every doubled volume. That is a gap from one number at one box. Its inputs are
  hypotheses there, and for Yang–Mills they are open. Below, the same quantities are computed exactly on a stand-in, the two-dimensional Ising
  model on a torus above its critical temperature.</p>
  <div class="card facts" id="yt-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls">
    <div class="ctl"><label for="ytk">coupling K = <b id="ytkv"></b> (critical at 0.4407)</label><input id="ytk" type="range" min="0.1" max="0.43" step="0.005" value="0.3"></div>
    <div class="ctl"><label for="ytn">the first box: n = w = <b id="ytnv"></b></label><input id="ytn" type="range" min="2" max="24" step="1" value="12"></div>
    <button class="btn" id="ytdbl" type="button">Double the box</button> <button class="btn" id="ytrst" type="button">Back to the first box</button>
  </div></div>
  <div class="stats" id="yt-stats" style="margin-bottom:14px"></div>
  <div class="grid-sp">
    <div class="chart"><h4>Four patches, one torus</h4><div class="cap" id="yt-cap"></div><div class="cvwrap" id="w-yt" style="cursor:grab;touch-action:none"><canvas class="pc" id="c-yt"></canvas></div>
      <div class="legend"><span><span class="chip" style="background:var(--c1)"></span>time slices (time runs round the axis)</span><span><span class="chip" style="background:var(--c2)"></span>lines of one space position (space runs round the tube)</span><span><span class="chip" style="background:var(--ink)"></span>the seams between the four patches</span></div></div>
    <div class="chart"><h4>Δ along the doublings</h4><div class="cap">log₁₀ Δ at the boxes of side n, 2n, 4n, … (dots); the line 2⁻¹⁰ the recursion needs; and from the first box under it, the Lean bound (1/64)(1/2)^(2ᵏ) (open squares). The large dot is the box whose four patches are drawn on the torus.</div><div id="c-ytd"></div></div>
  </div>
  <p class="note" id="yt-note"></p>
</section>

<section id="yb-s">
  <h2>The same doubling on our side: the Hecke step at level 167</h2>
  <p class="lede">The Riemann work has this shape at a finite level, and there the vacuum and the gap are sealed. Space is the 15 supersingular curves at
  level 167. One step of time is the Hecke operator at 2, the matrix B₂(167): three ways on from every curve, counted with multiplicity. Read it as
  the transfer operator of one time step. A walker taking these steps forgets where it started: its cloud settles on the even state, every curve
  holding its weight's share, and that state is the vacuum, the photon, eigenvalue 3. How fast it forgets is the gap: every other eigenvalue has
  λ² ≤ 8, so what is left of the start shrinks at every step by the factor 2√2/3 or better. A walk of n steps that ends where it began is a loop in
  time, and Tr Bⁿ counts them: the partition function of time period n. Doubling puts one question to two walkers with n steps each: does each come
  home, or do they swap homes? A swap is one loop of 2n steps, so over all pairs of homes the two counts are (Tr Bⁿ)² and Tr B²ⁿ, and their ratio is
  e<sup>p(n)</sup>. Once the walkers have forgotten their homes a swap is as likely as coming home: p goes to 0, and from p ≤ ¼ on,
  p(2n) ≤ 4 p(n)². In the pencil's language
  each eigenvalue λ carries a transfer T<sub>λ</sub> with an invariant metric M<sub>λ</sub>: det M<sub>λ</sub> = (8 − λ²)/4 is positive inside the band
  λ² &lt; 8 and negative at the photon, and for every eigenvalue off the photon the roots of the pencil 1 − λu + 2u² lie on the circle |u|² = ½, which is the line Re s = ½ for u = 2⁻ˢ; the photon's own two roots are real, ½ and 1.
  One indefinite direction, the vacuum, and positivity off it: the shape of ζ's window form, whose one negative direction is the pole. What does
  not carry over is in the note at the end.</p>
  <div class="card facts" id="yb-facts" style="margin-bottom:14px"></div>
  <div class="chart" style="margin-bottom:14px"><h4>A walker forgets where it started</h4>
    <div class="cap">The 15 curves, set round a circle in an order chosen for the drawing, with a line wherever B₂(167) has a step between two of them (heavier where there is more than one) and a ring where a curve steps to itself. Gold is the walker's cloud: the area of a disc is the chance of finding the walker there. The outline on every curve is the even state, its share mass/83. When gold fills the outlines, the start is forgotten.</div>
    <div class="controls" style="margin:10px 0"><button class="btn" id="ybgstep" type="button">One step</button> <button class="btn" id="ybgplay" type="button">Walk</button> <button class="btn" id="ybgrst" type="button">Start again</button>
      <div class="ctl"><label>steps taken: <b id="ybgt"></b> · click a curve to start there</label></div></div>
    <div class="cvwrap" id="w-ybg" style="cursor:pointer"><canvas class="pc" id="c-ybg"></canvas></div>
    <div class="legend"><span><span class="chip" style="background:var(--live)"></span>the walker's cloud</span><span><span class="chip" style="background:var(--ink)"></span>the even state: the photon</span><span><span class="chip" style="background:var(--c1)"></span>the starting curve</span></div>
    <div class="cap" id="ybg-read" style="margin-top:8px"></div>
  </div>
  <div class="chart" style="margin-bottom:14px"><h4>Two walkers: each comes home, or they swap homes</h4>
    <div class="cap" id="ybh-cap"></div>
    <div class="controls" style="margin:10px 0"><button class="btn" id="ybdbl" type="button">Double the steps</button> <button class="btn" id="ybrst" type="button">Back to 2 steps</button> <button class="btn" id="ybhnew" type="button">Other walks</button>
      <div class="ctl"><label>steps each, the time period: n = <b id="ybnv"></b> · click a curve to move a home</label></div></div>
    <div class="grid-sp">
      <div><div class="cap" style="text-align:center"><b>Each comes home</b>: two loops of n steps</div><div class="cvwrap" id="w-ybh1" style="cursor:pointer"><canvas class="pc" id="c-ybh1"></canvas></div></div>
      <div><div class="cap" style="text-align:center"><b>They swap homes</b>: one loop of 2n steps</div><div class="cvwrap" id="w-ybh2" style="cursor:pointer"><canvas class="pc" id="c-ybh2"></canvas></div></div>
    </div>
    <div class="legend"><span><span class="chip" style="background:var(--live)"></span>walker 1 and its home (the inner ring)</span><span><span class="chip" style="background:var(--c1)"></span>walker 2 and its home (the outer ring)</span></div>
    <div class="cap" id="ybh-read" style="margin-top:8px"></div>
  </div>
  <div class="stats" id="yb-stats" style="margin-bottom:14px"></div>
  <div class="grid-sp">
    <div class="chart"><h4>The trace under doubling</h4><div class="cap" id="yb-cap"></div>
      <div class="controls" style="margin:10px 0"><button class="btn" id="ybdbl2" type="button">Double the period</button> <button class="btn" id="ybrst2" type="button">Back to period 2</button></div>
      <div id="c-ybw"></div></div>
    <div class="chart"><h4>p along the doublings</h4><div class="cap">log₁₀ p(n) at n = 2, 4, …, 512 (dots); the line ¼ from which the Lean statement applies; and from the first period under it, the worst case it allows, p(2n) = 4 p(n)² (open squares). The large dot is the period shown.</div><div id="c-ybp"></div></div>
  </div>
  <div class="grid-sp" style="margin-top:14px">
    <div class="chart"><h4>The band and the vacuum</h4><div class="cap">The 15 eigenvalues of B₂(167) on the curve det M<sub>λ</sub> = (8 − λ²)/4. Inside the band the metric is positive; the photon, at λ = 3, sits below zero at −¼.</div><div id="c-ybband"></div></div>
    <div class="chart"><h4>The level's critical circle</h4><div class="cap">The roots u of 1 − λu + 2u² for every eigenvalue. Off the photon they lie on |u|² = ½; the photon's two roots are real, at ½ and 1.</div><div id="c-ybcirc"></div></div>
  </div>
  <p class="note" id="yb-note"></p>
</section>

<section id="hod-s">
  <h2>Weil positivity is a Hodge index</h2>
  <p class="lede">RH.E8Hodge builds a rank-10 lattice U ⊕ E8. On the Weil side its matrix is A₀ = (−U) ⊕ E₈. The class H = e + f has
  A₀(H, H) = −2 &lt; 0, a photon, and A₀ is non-negative on every class w with ⟨A₀H, w⟩ = 0. That is photon-free positivity, the shape of
  the hypothesis the live step needs, and Lean shows it is the same thing as the Hodge-index hypothesis for −A₀, the positivity behind the
  Riemann hypothesis for curves over finite fields.</p>
  <div class="card facts" id="hod-facts" style="margin-bottom:14px"></div>
  <div class="grid3">
    <div class="chart"><h4>A₀ = (−U) ⊕ E₈</h4><div class="cap">rows and columns e, f, α₁ … α₈; E₈ is Mathlib's Cartan matrix</div><div id="c-a0"></div></div>
    <div class="chart"><h4>The E8 Dynkin diagram</h4><div class="cap">a line wherever the Cartan matrix has −1</div><div id="c-dyn"></div>
      <h4 style="margin-top:10px">One photon, nine positive directions</h4><div class="cap">the ten eigenvalues of A₀</div><div id="c-eig"></div></div>
    <div class="chart"><h4>The U plane: photon and photon-free line</h4><div class="cap">A₀ on the (e, f) plane is −2ef; shaded by its sign</div><div id="c-u"></div>
      <div class="legend"><span><span class="chip" style="background:var(--div-neg);opacity:.35"></span>A₀ &lt; 0</span><span><span class="chip" style="background:var(--div-pos);opacity:.35"></span>A₀ &gt; 0</span></div></div>
  </div>
  <p class="note" id="hod-note"></p>
</section>

<section id="spin-s">
  <h2>The walk that comes home</h2>
  <p class="lede">A sum over a lattice is a walk in the plane. Step n has length a(n) · n<sup>−σ</sup> and points at the angle −t · log n, where a(n) counts the
  lattice vectors on shell n: 1 for the integers, r₂(n) for ℤ², r₄(n) for ℤ⁴, 240σ₃(n) for E8. The first steps wander. Later ones turn by less and less and wind
  into a spiral, and the centre of that spiral is the value of the lattice's sum at σ + it. A zero is a height t at which the spiral is centred on the starting
  point: every shell's phase has cancelled, and the lattice resonates. On each lattice's line this happens at the heights of ζ's zeros (for ℤ² also at those of
  L(·, χ₄)). Move σ off the line and the walk passes home without landing. RH is the statement that it never lands off the line. Press Play and watch it come home.
  Off the line there are two walks, this one and its mirror image on the other side of the line (pink). The functional equation ties them: one lands exactly when
  the other does, so a zero off the line would be a pair. On the line the walk is its own mirror. Mirror swap carries one walk across the line into the other.</p>
  <div class="card facts" id="spin-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls">
    <div class="ctl" style="min-width:300px"><label>the lattice (dimension 1, 2, 4, 8)</label><span id="spinlat"><button class="btn on" data-l="0" type="button">integers</button> <button class="btn" data-l="1" type="button">ℤ²</button> <button class="btn" data-l="2" type="button">ℤ⁴</button> <button class="btn" data-l="3" type="button">E8</button></span></div>
    <div class="ctl"><label for="spt">height t = <b id="sptv"></b></label><input id="spt" type="range" min="0.5" max="50" step="0.01" value="14.13"></div>
    <div class="ctl"><label for="spd">distance of σ from the line: <b id="spdv"></b></label><input id="spd" type="range" min="-0.4" max="0.4" step="0.01" value="0"></div>
    <button class="btn" id="spplay" type="button">Play</button> <button class="btn" id="spswap" type="button">Mirror swap</button>
  </div></div>
  <div class="stats" id="spin-stats" style="margin-bottom:14px"></div>
  <div class="grid-sp">
    <div class="chart"><h4>The lattice, each shell turning at its own rate</h4><div class="cap" id="splat-cap"></div><div class="cvwrap" id="w-splat"><canvas class="pc" id="c-splat"></canvas></div>
      <div class="legend"><span>the shell's phase, 0 to 2π <span style="display:inline-block;width:120px;height:10px;border-radius:3px;vertical-align:-1px;margin-left:6px;background:linear-gradient(90deg,hsl(0,72%,56%),hsl(60,72%,56%),hsl(120,72%,56%),hsl(180,72%,56%),hsl(240,72%,56%),hsl(300,72%,56%),hsl(360,72%,56%))"></span></span><span>shell n turns by log n for each unit of height</span></div></div>
    <div class="chart"><h4>The walk</h4><div class="cap" id="spin-cap"></div><div id="c-spin"></div>
      <div class="legend"><span>each step has the colour of its shell on the lattice</span><span><span class="chip" style="background:var(--div-neg)"></span>where the walk settles</span><span><span class="chip" style="background:var(--c2)"></span>the mirror walk and where it settles (off the line only)</span><span>○ home, the starting point</span></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>How far from home it settles, against the height</h4><div class="cap">the size of the lattice's sum at σ + it; dashed lines at ζ's zeros on the critical line, dotted at those of L(·, χ₄); the dot is the walk on the left</div><div id="c-spinres"></div></div>
  <p class="note" id="spin-note"></p>
</section>

<section id="home-s">
  <h2>Where Weil positivity lives: the window space of one level</h2>
  <p class="lede">The lattice above is a model of the shape. This is the form itself. The windows of level x are the even smooth functions on
  |w| ≤ log x / 2, and on them the Weil form is W = 2M₀² + Q: the square of the pole moment, plus the rest, archimedean minus primes. On
  very short windows Q is positive. As the level rises a negative direction appears, the photon, and the pole square is what pays for it.
  RH is the statement that nothing else is ever negative, said in two ways that Lean has sealed as equivalent to it: with the pole square the form is non-negative on every window, and
  without it Q is non-negative on the hyperplane M₀ = 0 of windows the pole cannot see. Below, the real form is computed here on a small span
  of windows of one level. The cone is where Q = 0, and Q is negative inside it. The disc is the photon-free plane. Positivity at this level
  is the disc staying outside the cone, and the open step has to keep that gap open as the level rises.</p>
  <div class="card facts" id="home-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls">
    <div class="ctl"><label for="hx">level x = <b id="hxv"></b> (windows on |w| ≤ <b id="hav"></b>)</label><input id="hx" type="range" min="1.2" max="6" step="0.01" value="2.5"></div>
    <div class="ctl"><label for="hd">windows in the span: <b id="hdv"></b></label><input id="hd" type="range" min="4" max="10" step="1" value="8"></div>
    <button class="btn" id="hplay" type="button">Play the level</button>
  </div></div>
  <div class="stats" id="home-stats" style="margin-bottom:14px"></div>
  <div class="grid-sp">
    <div class="chart"><h4>The cone Q = 0 and the photon-free plane</h4><div class="cap">three directions of the span, each with ∫g² = 1: up, the pole direction (the span's copy of cosh(w/2)); across, the two photon-free windows on which Q is smallest. Drag to turn.</div>
      <div class="cvwrap" id="w-home" style="cursor:grab;touch-action:none"><canvas class="pc" id="c-home"></canvas></div>
      <div class="legend"><span><span class="chip" style="background:var(--div-neg);opacity:.5"></span>inside the cone: Q &lt; 0</span><span><span class="chip" style="background:var(--div-pos);opacity:.4"></span>the photon-free plane M₀ = 0</span></div></div>
    <div>
      <div class="chart"><h4>The spectrum, three ways</h4><div class="cap">eigenvalues relative to ∫g², placed by size on a log scale; red is negative, blue positive</div><div id="c-homeeig"></div></div>
      <div class="chart" style="margin-top:10px"><h4>The three windows</h4><div class="cap">the pole direction against cosh(w/2) (dashed), and the two softest photon-free windows</div><div id="c-homewin"></div>
        <div class="legend"><span><span class="chip" style="background:var(--ink)"></span>pole direction</span><span><span class="chip" style="background:var(--c1)"></span>softest photon-free window</span><span><span class="chip" style="background:var(--c2)"></span>next softest</span></div></div>
    </div>
  </div>
  <p class="note" id="home-note"></p>
</section>

<section id="gold-s">
  <h2>E8's golden sheets and the Galois swap</h2>
  <p class="lede">E8 carries the golden field. Its Coxeter element c has order 30, and g = c⁶ + c²⁴ satisfies g² + g − 1 = 0, so g acts by
  1/φ on one four-dimensional sheet of ℝ⁸ and by −φ on the other. The Galois swap √5 ↦ −√5 exchanges 1/φ and −φ, so it exchanges the sheets.
  The picture starts in the Coxeter plane (exponent 1, inside the 1/φ sheet); the swap carries each of the 240 roots to its place in the
  exponent-7 plane (inside the −φ sheet), ring to ring. The same field ℚ(√5) is the one whose ζ residue and golden orbit the intake of
  2026-11-08 put in Lean.</p>
  <div class="card facts" id="gold-facts" style="margin-bottom:14px"></div>
  <div class="grid-sp">
    <div class="chart"><h4>The 240 roots, moved by the Galois swap</h4><div class="cap" id="gold-cap"></div><div id="c-gold"></div>
      <div class="controls" style="margin:8px 0 0"><button class="btn" id="goldswap" type="button">Galois swap √5 ↦ −√5</button><button class="btn" id="goldloop" type="button">Keep swapping</button></div></div>
    <div><div class="stats" id="gold-stats"></div>
      <div class="chart" style="margin-top:10px"><h4>Ring radii on the two sheets</h4><div class="cap">each ring holds 30 roots; radii scaled so the outer ring is 1; a line for each ring the swap carries across</div><div id="c-goldrings"></div></div></div>
  </div>
  <p class="note" id="gold-note"></p>
</section>

<section id="wick-s">
  <h2>The Wick split of the archimedean kernel</h2>
  <p class="lede">The archimedean kernel of the Weil form, k(τ) = Re ψ(¼ + iτ/2) − log π, and its odd partner Re ψ(¾ + iτ/2) − log π
  (the kernel of L(s, χ) for an odd χ) sit on either side of contKernel(τ) = Re ψ(½ + iτ) − log 2π, each a flip kernel (π/2)/cosh(πτ) away.
  The flip term is never negative, so the Weil form is at most the form with contKernel. Turn τ into iτ and the decaying 1/cosh becomes 1/cos,
  which blows up at τ = i/2, that is at s = ½ + iτ = 0: the photon point.</p>
  <div class="card facts" id="wick-facts" style="margin-bottom:14px"></div>
  <div class="grid2">
    <div class="chart"><h4>Even, odd and the middle kernel</h4><div class="cap">the shaded band is 2 · flip(τ) wide; past τ ≈ 3 the three kernels agree</div><div id="c-kern"></div>
      <div class="legend"><span><span class="sw" style="background:var(--c1)"></span>k = sectorKernel 1 (even, ζ)</span><span><span class="sw" style="background:var(--c2)"></span>sectorKernel −1 (odd, L(s, χ₄))</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--ink) 0 4px,transparent 4px 7px)"></span>contKernel</span></div></div>
    <div class="chart"><h4>Wick rotation of the flip kernel</h4><div class="cap">(π/2)/cosh(πτ) along real τ = u, and along imaginary τ = iu, where it is (π/2)/cos(πu)</div><div id="c-flip"></div></div>
  </div>
  <p class="note" id="wick-note"></p>
</section>

<section id="walk-s">
  <h2>The walk angle and the magic angle</h2>
  <p class="lede">On the (q + 1)-regular tree a spectral parameter s gives the eigenvalue λ = q<sup>s</sup> + q<sup>1−s</sup>. On the line it is
  2√q cos(t log q), inside the Ramanujan band [−2√q, 2√q]. Off the line it runs round an ellipse whose foci are the ends of the band, so a real
  eigenvalue inside the band forces Re s = ½. The walk angle θ, with cos²θ = 1/(q + 1) the chance of a backward step, measures the Ramanujan gap
  from the balance angle π/4. For q = 2, the 3-regular Brandt graphs of the cusp page, it is the magic angle arccos(1/√3).</p>
  <div class="card facts" id="walk-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">q</span><span class="seg" id="qseg"></span></div>
    <div class="ctl"><label for="sg">σ = Re s: <b id="sgv"></b></label><input id="sg" type="range" min="0" max="1" step="0.005" value="0.3"></div>
    <div class="ctl"><label for="tq">t log q (the angle round the ellipse): <b id="tqv"></b></label><input id="tq" type="range" min="0" max="6.2832" step="0.01" value="0.9"></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>λ = q<sup>s</sup> + q<sup>1−s</sup> in the complex plane</h4><div class="cap" id="ell-cap"></div><div id="c-ell"></div>
      <div class="legend"><span><span class="sw" style="background:var(--ink)"></span>the Ramanujan band, σ = ½</span><span><span class="sw" style="background:var(--ink)"></span>the ellipse for the chosen σ, with its turning sense as t grows</span>
        <span><span class="sw" style="background:var(--div-pos)"></span>q<sup>σ</sup>e<sup>+it log q</sup>, counterclockwise</span><span><span class="sw" style="background:var(--div-neg)"></span>q<sup>1−σ</sup>e<sup>−it log q</sup>, clockwise</span><span>◆ the photon q + 1, at s = 0 or 1</span></div></div>
    <div class="chart"><h4>The walk angle, cos²θ = 1/(q + 1)</h4><div class="cap">the gap (√q − 1)² = 2(q + 1) sin²(θ − π/4) is how far θ sits from π/4</div><div id="c-ang"></div></div>
  </div>
  <p class="note" id="walk-note"></p>
</section>

<footer>Generated by <span class="mono">scripts/geomview.py</span>; statuses from <span class="mono">dag/routes.jsonl</span>. The E8 and D4 roots come from Mathlib's
Cartan matrices (E₈ parsed from <span class="mono">Mathlib/LinearAlgebra/Matrix/Cartan.lean</span>), projected to the plane of the Coxeter element's
e<sup>2πi/h</sup> eigenvector; the spectrum of A₀ by Jacobi rotations, checked against 2 − 2cos(mπ/30) for the E8 exponents m. Zeros of ζ and L(s, χ₄)
by sign changes of their Hardy functions (Euler–Maclaurin, float64, in this browser): pictures of the definitions, not receipts and not statuses.</footer>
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
const ref = n => `<a class="mono" style="font-size:11.5px" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else hideTip(); });
const sup = s => String(s).replace(/-/g, '−');
const fmtE = (v, d) => { const e = Math.floor(Math.log10(Math.abs(v))); return (v / 10 ** e).toFixed(d) + 'e' + e; };
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
const fmtT = v => Math.abs(v) >= 1e4 || (Math.abs(v) < 1e-2 && v !== 0) ? v.toExponential(0) : +v.toPrecision(3) + '';
function frame(W, H, m, x, y, opt){ opt = opt || {};
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y[0]) / (y[1] - y[0])) * (H - m.t - m.b);
  let s = '<g class="ax">';
  for (const v of (opt.yt || niceTicks(y[0], y[1], opt.ny || 4))){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${sup(fmtT(v))}</text>`; }
  for (const v of (opt.xt || niceTicks(x[0], x[1], Math.max(3, Math.floor(W / 80))))){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${opt.xfmt ? opt.xfmt(v) : sup(fmtT(v))}</text>`; }
  s += '</g>'; if (y[0] < 0 && y[1] > 0) s += `<line class="zero" x1="${m.l}" x2="${W - m.r}" y1="${sy(0)}" y2="${sy(0)}"/>`;
  if (opt.xlab) s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${opt.xlab}</text>`;
  return {sx, sy, s}; }
const path = (pts, sx, sy) => pts.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('');
function crosshair(box, W, m, x, read){ const svg = box.querySelector('svg'); const xh = document.createElementNS('http://www.w3.org/2000/svg', 'line');
  xh.setAttribute('y1', m.t); xh.setAttribute('y2', svg.viewBox.baseVal.height - m.b); xh.setAttribute('style', 'stroke:var(--muted);display:none'); svg.appendChild(xh);
  svg.addEventListener('pointermove', ev => { if (ev.target.closest('[data-tip]')) return; const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width;
    if (px < m.l || px > W - m.r){ xh.style.display = 'none'; return; } const xv = x[0] + (px - m.l) / (W - m.l - m.r) * (x[1] - x[0]);
    xh.setAttribute('x1', px); xh.setAttribute('x2', px); xh.style.display = ''; showTip(read(xv), ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { xh.style.display = 'none'; hideTip(); }); }
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();

// ---------- Γ, ψ, ζ, L(s, χ₄) on the line ----------
const LNPI = Math.log(Math.PI), TAU = 2 * Math.PI;
function lgam(x, y){ let sr = 0, si = 0; while (x < 10){ sr += 0.5 * Math.log(x * x + y * y); si += Math.atan2(y, x); x += 1; }
  const lr = 0.5 * Math.log(x * x + y * y), li = Math.atan2(y, x); let re = (x - 0.5) * lr - y * li - x + 0.5 * Math.log(TAU), im = (x - 0.5) * li + y * lr - y;
  const d = x * x + y * y, ir = x / d, ii = -y / d, z2r = ir * ir - ii * ii, z2i = 2 * ir * ii;
  let pr = ir, pi = ii; for (const c of [1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360, 1/156]){ re += c * pr; im += c * pi; const nr = pr * z2r - pi * z2i; pi = pr * z2i + pi * z2r; pr = nr; }
  return [re - sr, im - si]; }
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i; for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; } return re + acc; }
const BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798, -174611/330, 854513/138, -236364091/2730];
const FACT = [1]; for (let i = 1; i <= 30; i++) FACT[i] = FACT[i - 1] * i;
const BF = BERN.map((b, k) => b / FACT[2 * k + 2]);
function hurwitzHalf(t, a){ // ζ(½ + it, a) by Euler–Maclaurin: Σ_{n<N} (n + a)^{−s} + tail
  const sr = 0.5, si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0;
  for (let n = 0; n < N; n++){ const l = Math.log(n + a), m = 1 / Math.sqrt(n + a); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const X = N + a, lX = Math.log(X), mX = 1 / Math.sqrt(X), Xr = mX * Math.cos(t * lX), Xi = -mX * Math.sin(t * lX);
  const ar = X * Xr, ai = X * Xi, dr = -0.5, di = t, dd = dr * dr + di * di;
  re += (ar * dr + ai * di) / dd; im += (ai * dr - ar * di) / dd; re += Xr / 2; im += Xi / 2;
  let pr = sr, pi = si, Tr = Xr / X, Ti = Xi / X;
  for (let k = 0; k < 12; k++){ re += BF[k] * (pr * Tr - pi * Ti); im += BF[k] * (pr * Ti + pi * Tr);
    for (const j of [2 * k + 1, 2 * k + 2]){ const qr = sr + j, nr = pr * qr - pi * si, ni = pr * si + pi * qr; pr = nr; pi = ni; }
    Tr /= X * X; Ti /= X * X; }
  return [re, im]; }
const Zz = t => { const [r, i] = hurwitzHalf(t, 1), th = lgam(0.25, t / 2)[1] - t / 2 * LNPI; return Math.cos(th) * r - Math.sin(th) * i; };
const Zchi = t => { const [r1, i1] = hurwitzHalf(t, 0.25), [r3, i3] = hurwitzHalf(t, 0.75), dr = r1 - r3, di = i1 - i3;
  const l4 = Math.log(4), m = 0.5, cr = m * Math.cos(t * l4), ci = -m * Math.sin(t * l4), Lr = cr * dr - ci * di, Li = cr * di + ci * dr; // L = 4^{−s}(ζ(s,¼) − ζ(s,¾))
  const th = lgam(0.75, t / 2)[1] + t / 2 * Math.log(4 / Math.PI); return Math.cos(th) * Lr - Math.sin(th) * Li; };
function zerosOf(F, T){ const out = []; let t = 0.5, prev = F(t);
  while (t < T){ const st = Math.min(0.05, 0.08 * TAU / Math.log(Math.max(t, 7) / TAU)), t2 = Math.min(T, t + st), z2 = F(t2);
    if (prev * z2 < 0){ let a = t, b = t2, fa = prev; for (let i = 0; i < 46; i++){ const mm = (a + b) / 2, fm = F(mm); if (fa * fm <= 0) b = mm; else { a = mm; fa = fm; } } out.push((a + b) / 2); }
    t = t2; prev = z2; } return out; }
const HT = 100, ZZ = zerosOf(Zz, HT / 2 + 0.01), ZC = zerosOf(Zchi, HT / 2 + 0.01);

// ---------- section 1: collapse ----------
function renderChain(){
  $('col-chain').innerHTML = `<span class="node">RH</span><span class="arr">⟺</span><span class="node">E8 lines {1, 7}</span><span class="arr">⟺</span><span class="node">Z⁴ lines {1, 3}</span>
    <span class="arr">⟸</span><span class="node">Z² line {1}</span><span class="arr">⟺</span><span class="node">RH and GRH(χ₄)</span>`;
  $('col-facts').innerHTML = `<div>${ref('RH.DimensionCollapse.rh_iff_e8Lines')}: RH holds exactly when every zero of the E8 spectrum with 0 &lt; Re s &lt; 8, s ≠ 2, has Re s = 1 or 7.</div>
    <div>${ref('RH.DimensionCollapse.rh_iff_d4Lines')} and ${ref('RH.DimensionCollapse.e8Lines_iff_d4Lines')}: the same for Z⁴ with the lines 1 and 3.</div>
    <div>${ref('RH.DimensionCollapse.d2Lines_iff')}: the Z² line statement is RH together with GRH for χ₄; ${ref('RH.DimensionCollapse.d2Lines_imp_higher')}: it implies the Z⁴ and E8 statements.</div>
    <div>${ref('RH.E8Absorption.mellin_P8reg_eq_zero_iff')}: in the strip the E8 spectrum vanishes exactly where Λ<sub>E8</sub>(s/2) does. Hardy in each dimension:
      ${ref('RH.JHCollapse.hardy_d2')} ${ref('RH.JHCollapse.hardy_d4')} ${ref('RH.JHCollapse.hardy_e8')} (zeros on the lines above every height).</div>
    <div>${ref('RH.E8Hodge.e8_roots_card')}: exactly 240 integer vectors have vᵀE₈v = 2, the roots drawn below.</div>`; }
function rootPlot(box, xy, r, C, edges, h){
  const W = Math.max(220, Math.min(box.clientWidth, 420)), H = W, c = W / 2, R = W / 2 - 14;
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto">`;
  if (edges){ const dot = (a, b) => { let v = 0; for (let i = 0; i < a.length; i++){ let w = 0; for (let j = 0; j < a.length; j++) w += C[i][j] * b[j]; v += a[i] * w; } return v; };
    for (let i = 0; i < r.length; i++) for (let j = i + 1; j < r.length; j++) if (dot(r[i], r[j]) === 1) s += `<line x1="${(c + R * xy[i][0]).toFixed(1)}" y1="${(c - R * xy[i][1]).toFixed(1)}" x2="${(c + R * xy[j][0]).toFixed(1)}" y2="${(c - R * xy[j][1]).toFixed(1)}" style="stroke:var(--muted);stroke-width:.8;opacity:.55"/>`; }
  xy.forEach((p, i) => s += `<circle cx="${(c + R * p[0]).toFixed(1)}" cy="${(c - R * p[1]).toFixed(1)}" r="4" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.2" data-tip="${esc('root (' + r[i].join(', ') + ') in simple-root coordinates')}"/>`);
  box.innerHTML = s + '</svg>'; }
function renderZ2(){ const box = $('c-z2'), W = Math.max(220, Math.min(box.clientWidth, 420)), H = W, c = W / 2, u = W / 2 / 2.4;
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto">`;
  for (let i = -2; i <= 2; i++){ s += `<line x1="${c + i * u}" x2="${c + i * u}" y1="${c - 2.2 * u}" y2="${c + 2.2 * u}" style="stroke:var(--grid)"/><line y1="${c + i * u}" y2="${c + i * u}" x1="${c - 2.2 * u}" x2="${c + 2.2 * u}" style="stroke:var(--grid)"/>`; }
  for (let i = -2; i <= 2; i++) for (let j = -2; j <= 2; j++){ const n = i * i + j * j; if (!n) continue; const near = n <= 2;
    s += `<circle cx="${c + i * u}" cy="${c - j * u}" r="${near ? 4.5 : 2.5}" style="fill:${near ? 'var(--ink)' : 'var(--muted)'};stroke:var(--panel);stroke-width:1.2" data-tip="(${i}, ${j}): norm ${n}"/>`; }
  s += `<circle cx="${c}" cy="${c}" r="2.5" style="fill:none;stroke:var(--muted)"/></svg>`; box.innerHTML = s; }
// the 240 roots as they move under Weyl flips: E8CUR[i] is root i's current vector; edges are fixed pairs (reflections keep inner products)
const E8C = D.E8, E8P = D.e8P, e8proj = v => [E8P[0].reduce((a, x, j) => a + x * v[j], 0), E8P[1].reduce((a, x, j) => a + x * v[j], 0)];
const E8EDGES = (() => { const r = D.e8r, CR = r.map(v => E8C.map(row => row.reduce((a, x, j) => a + x * v[j], 0))), out = [];
  for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++){ let d = 0; for (let k = 0; k < 8; k++) d += r[i][k] * CR[j][k]; if (d === 1) out.push([i, j]); } return out; })();
let E8CUR = D.e8r.map(v => v.slice()), E8FROM = null, E8TO = null, E8U = 1, E8NFLIP = 0, E8MIRROR = -1, E8ANIM = 0, E8LOOP = false;
const e8refl = (i, v) => { const Cv = E8C[i].reduce((a, x, j) => a + x * v[j], 0), w = v.slice(); w[i] -= Cv; return w; };
function e8Positions(){ const P = E8CUR.map(e8proj); if (!E8FROM || E8U >= 1) return P; return P.map((_, i) => [E8FROM[i][0] + (E8TO[i][0] - E8FROM[i][0]) * E8U, E8FROM[i][1] + (E8TO[i][1] - E8FROM[i][1]) * E8U]); }
function renderE8(){
  const wrap = $('w-e8'), W = Math.max(220, Math.min(wrap.clientWidth, 460)), H = W, c = W / 2, R = W / 2 - 14, dpr = window.devicePixelRatio || 1, cv = $('c-e8');
  if (cv.width !== Math.round(W * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; wrap.style.width = W + 'px'; wrap.style.margin = '0 auto'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const xy = e8Positions();
  g.strokeStyle = css('--muted'); g.globalAlpha = 0.16; g.lineWidth = 0.6; g.beginPath();
  for (const [i, j] of E8EDGES){ g.moveTo(c + R * xy[i][0], c - R * xy[i][1]); g.lineTo(c + R * xy[j][0], c - R * xy[j][1]); }
  g.stroke(); g.globalAlpha = 1;
  const ink = css('--ink'), mag = css('--c2'), blue = css('--c1');
  xy.forEach((p, i) => { g.fillStyle = i === 0 ? blue : ink; g.beginPath(); g.arc(c + R * p[0], c - R * p[1], i === 0 ? 4.2 : 2.6, 0, TAU); g.fill(); });
  if (E8MIRROR >= 0){ // the simple root of the current mirror, and where it goes (to its negative)
    const a = Array(8).fill(0); a[E8MIRROR] = 1; const pa = e8proj(a), pn = [-pa[0], -pa[1]];
    for (const [q, lab] of [[pa, 'α' + '₁₂₃₄₅₆₇₈'[E8MIRROR]], [pn, '−α' + '₁₂₃₄₅₆₇₈'[E8MIRROR]]]){ g.strokeStyle = mag; g.lineWidth = 2; g.beginPath(); g.arc(c + R * q[0], c - R * q[1], 7, 0, TAU); g.stroke();
      g.font = '600 11px ' + css('--sans'); g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(lab, c + R * q[0] + 9, c - R * q[1] - 6); g.fillStyle = mag; g.fillText(lab, c + R * q[0] + 9, c - R * q[1] - 6); } }
  $('s-e8').innerHTML = ''; return E8EDGES.length; }
function e8CapText(){ const k = E8NFLIP, full = Math.floor(k / 8);
  return k === 0 ? 'Each flip is a reflection of E8 in the mirror of one simple root αᵢ: it sends αᵢ to −αᵢ and permutes the 240 roots among themselves. The blue dot follows one root.'
    : `${k} flips: ${full} Coxeter element${full === 1 ? '' : 's'} (8 flips each, mirrors α₈, α₇, …, α₁), so the picture has turned by ${full} × 12° = ${full * 12}°` + (k % 8 ? `, plus ${k % 8} flip${k % 8 === 1 ? '' : 's'} into the next` : '') + (k >= 240 && k % 240 === 0 ? '; 240 flips: back where it started' : ''); }
function e8Flip(done){ const i = 7 - (E8NFLIP % 8); E8MIRROR = i; E8FROM = E8CUR.map(e8proj); E8CUR = E8CUR.map(v => e8refl(i, v)); E8TO = E8CUR.map(e8proj); E8U = 0; const t0 = performance.now();
  const step = now => { E8U = Math.min(1, (now - t0) / 650); E8U = 0.5 - 0.5 * Math.cos(Math.PI * E8U); renderE8(); if (now - t0 < 650) E8ANIM = requestAnimationFrame(step); else { E8U = 1; E8NFLIP++; $('e8flip-cap').textContent = e8CapText(); renderE8(); if (done) done(); } };
  E8ANIM = requestAnimationFrame(step); }
$('e8flip').addEventListener('click', () => { if (E8LOOP){ E8LOOP = false; $('e8floop').textContent = 'Keep flipping'; $('e8floop').classList.remove('on'); } cancelAnimationFrame(E8ANIM); if (E8U < 1){ E8U = 1; E8NFLIP++; } e8Flip(); });
$('e8floop').addEventListener('click', () => { E8LOOP = !E8LOOP; $('e8floop').textContent = E8LOOP ? 'Stop flipping' : 'Keep flipping'; $('e8floop').classList.toggle('on', E8LOOP);
  const go = () => { if (!E8LOOP) return; setTimeout(() => { if (E8LOOP) e8Flip(go); }, 120); }; if (E8LOOP && E8U >= 1) e8Flip(go); });
$('e8reset').addEventListener('click', () => { E8LOOP = false; $('e8floop').textContent = 'Keep flipping'; $('e8floop').classList.remove('on'); cancelAnimationFrame(E8ANIM); E8CUR = D.e8r.map(v => v.slice()); E8U = 1; E8FROM = null; E8NFLIP = 0; E8MIRROR = -1; $('e8flip-cap').textContent = e8CapText(); renderE8(); });
// ---------- the E series inside E8 ----------
const CH = D.chain; let CHI = 0, CHFROM = null, CHU = 1, CHANIM = 0, CHWALK = false, CHWT = 0;
const CHPOS = Array(240).fill(null).map(() => [0, 0]), CHA = Array(240).fill(0);
CH[0].idx.forEach((k, t) => { CHPOS[k] = CH[0].xy[t].slice(); CHA[k] = 1; });
function chState(){ if (!CHFROM || CHU >= 1) return {pos: CHPOS, a: CHA};
  const e = 0.5 - 0.5 * Math.cos(Math.PI * CHU); return {pos: CHPOS.map((p, i) => [CHFROM.pos[i][0] + (p[0] - CHFROM.pos[i][0]) * e, CHFROM.pos[i][1] + (p[1] - CHFROM.pos[i][1]) * e]), a: CHA.map((x, i) => CHFROM.a[i] + (x - CHFROM.a[i]) * e)}; }
const E8KEY = new Map(D.e8r.map((v, k) => [v.join(','), k]));
let CHAT = null, CHNF = 0, CHFL = false, CHFT = 0;   // CHAT[k]: which root the particle k currently sits on; CHNF: flips in the current group
function chXY(S){ return new Map(S.idx.map((k, t) => [k, S.xy[t]])); }
function chFlipCap(){ const S = CH[CHI], n = S.nodes.length; if (!S.idx.length) return `${S.name} has no roots: nothing to flip.`;
  if (!S.h) return `${CHNF} flips in the mirrors of ${S.name} = ${S.comp}: the roots trade places, but a reducible system has no single Coxeter turn.`;
  const full = Math.floor(CHNF / n); return CHNF === 0 ? `Each flip reflects ${S.name} in one of its ${n} mirrors; ${n} flips make a Coxeter element, a turn of 360°/${S.h} = ${(360 / S.h).toFixed(0)}°.`
    : `${CHNF} flips: ${full} Coxeter element${full === 1 ? '' : 's'} of ${S.name} (${n} flips each), so the picture has turned ${full} × ${(360 / S.h).toFixed(0)}° = ${(full * 360 / S.h).toFixed(0)}°` + (CHNF % n ? `, plus ${CHNF % n} into the next` : '') + (CHNF > 0 && CHNF % (n * S.h) === 0 ? `; ${n * S.h} flips = ${S.h} Coxeter elements, a full turn: back to the start` : ''); }
function chFlip(done){ const S = CH[CHI], n = S.nodes.length; if (!S.idx.length){ if (done) setTimeout(done, 300); return; }
  if (!CHAT) CHAT = new Map(S.idx.map(k => [k, k]));
  const node = S.nodes[n - 1 - (CHNF % n)], xy = chXY(S), st = chState(); CHFROM = {pos: st.pos.map(p => p.slice()), a: st.a.slice()};
  for (const k of S.idx){ const r = CHAT.get(k), img = E8KEY.get(e8refl(node, D.e8r[r]).join(',')); CHAT.set(k, img); CHPOS[k] = xy.get(img).slice(); }
  CHU = 0; cancelAnimationFrame(CHANIM); const t0 = performance.now();
  const step = now => { CHU = Math.min(1, (now - t0) / 650); drawChain(); if (CHU < 1) CHANIM = requestAnimationFrame(step); else { CHNF++; $('chflip-cap').textContent = chFlipCap(); if (done) done(); } };
  CHANIM = requestAnimationFrame(step); }
function chStopFlip(){ CHFL = false; clearTimeout(CHFT); $('chfloop').textContent = 'Keep flipping'; $('chfloop').classList.remove('on'); }
function chGo(j){ chStopFlip(); CHAT = null; CHNF = 0; const st = chState(); CHFROM = {pos: st.pos.map(p => p.slice()), a: st.a.slice()}; const T = CH[j], inT = new Map(T.idx.map((k, t) => [k, T.xy[t]]));
  for (let i = 0; i < 240; i++){ if (inT.has(i)){ CHPOS[i] = inT.get(i).slice(); if (CHFROM.a[i] < 0.02) CHFROM.pos[i] = CHPOS[i].slice(); CHA[i] = 1; } else { CHPOS[i] = CHFROM.pos[i].slice(); CHA[i] = 0; } }
  CHI = j; CHU = 0; cancelAnimationFrame(CHANIM); const t0 = performance.now();
  const step = now => { CHU = Math.min(1, (now - t0) / 1100); drawChain(); if (CHU < 1) CHANIM = requestAnimationFrame(step); else renderChainSide(); };
  CHANIM = requestAnimationFrame(step); renderChainSide(); $('chflip-cap').textContent = chFlipCap(); }
function drawChain(){
  const wrap = $('w-ch'), W = Math.max(240, Math.min(wrap.clientWidth, 460)), dpr = window.devicePixelRatio || 1, cv = $('c-ch'), c = W / 2, R = W / 2 - 14;
  if (cv.width !== Math.round(W * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(W * dpr); cv.style.width = W + 'px'; cv.style.height = W + 'px'; wrap.style.width = W + 'px'; wrap.style.margin = '0 auto'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, W);
  const {pos, a} = chState(), mut = css('--muted'), ink = css('--ink');
  g.strokeStyle = mut; g.lineWidth = 0.6;
  for (const [i, j] of E8EDGES){ const al = Math.min(a[i], a[j]); if (al < 0.02) continue; g.globalAlpha = 0.18 * al; g.beginPath(); g.moveTo(c + R * pos[i][0], c - R * pos[i][1]); g.lineTo(c + R * pos[j][0], c - R * pos[j][1]); g.stroke(); }
  g.globalAlpha = 1; const n = CH[CHI].idx.length, rr = 2.4 + 2.6 * (1 - n / 240);
  for (let i = 0; i < 240; i++){ if (a[i] < 0.02) continue; g.globalAlpha = a[i]; g.fillStyle = ink; g.beginPath(); g.arc(c + R * pos[i][0], c - R * pos[i][1], rr, 0, TAU); g.fill(); }
  g.globalAlpha = 1; }
function renderChainSide(){
  const S = CH[CHI];
  $('chseg').innerHTML = CH.map((x, j) => `<button type="button" class="${j === CHI ? 'on' : ''}" data-j="${j}">${x.name}</button>`).join('');
  $('chseg').querySelectorAll('button').forEach(b => b.onclick = () => { chStopWalk(); chGo(+b.dataset.j); });
  // the E8 diagram with the active nodes
  const C = D.E8, nn = 8, adj = [...Array(nn)].map((_, i) => [...Array(nn).keys()].filter(j => j !== i && C[i][j] === -1)), pos = {0: [0, 0], 2: [1, 0], 3: [2, 0], 4: [3, 0], 5: [4, 0], 6: [5, 0], 7: [6, 0], 1: [2, 1]};
  const b = $('c-chdyn'), Wd = Math.max(240, Math.min(b.clientWidth, 420)), Hd = 84, gx = (Wd - 40) / 6, P = i => [20 + pos[i][0] * gx, 58 - pos[i][1] * 34], act = new Set(S.nodes);
  let d = `<svg viewBox="0 0 ${Wd} ${Hd}" style="max-width:${Wd}px">`;
  for (let i = 0; i < nn; i++) for (const j of adj[i]) if (j > i){ const [x1, y1] = P(i), [x2, y2] = P(j), on = act.has(i) && act.has(j); d += `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" style="stroke:var(--ink);stroke-width:1.6;opacity:${on ? 1 : 0.15}"/>`; }
  for (let i = 0; i < nn; i++){ const [x, y] = P(i), on = act.has(i); d += `<circle cx="${x}" cy="${y}" r="7" style="fill:${on ? 'var(--c1)' : 'var(--panel)'};stroke:var(--ink);stroke-width:1.5;opacity:${on ? 1 : 0.3}"/>`; }
  d += `<text x="${Wd - 4}" y="${Hd - 4}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${S.name} = T<tspan baseline-shift="sub" font-size="8">${S.tri.replace(/[()]/g, '')}</tspan>: nodes ${S.nodes.length} of 8</text></svg>`;
  b.innerHTML = d;
  const nE = +S.name[1], prevW = CHI > 0 ? CH[CHI - 1].W : null, dp = `P² blown up at ${nE} point${nE === 1 ? '' : 's'}, degree ${9 - nE}`;
  const rows = S.h ? [[S.name, `rank ${S.nodes.length}`], [`${S.idx.length}`, `roots = n·h = ${S.nodes.length}·${S.h}`], [`${S.h}`, 'Coxeter number: the turn is 2π/h'],
      [S.exps.join(', '), 'exponents m (Coxeter-element eigenvalues e^(2πim/h))'], [S.W.toLocaleString('en-US'), '|W| = Π(m + 1), the Weyl group']]
    : [[S.name, S.comp + (S.nodes.length ? `, rank ${S.nodes.length}` : '')], [`${S.idx.length}`, 'roots'], [S.W.toLocaleString('en-US'), '|W|, the Weyl group']];
  rows.push([`${S.lines}`, nE ? `lines on the del Pezzo surface ${dp}` : 'lines on P² itself: none'] );
  if (prevW && nE >= 2 && CH[CHI - 1].lines) rows.push([`${(prevW / S.W).toLocaleString('en-US')}`, `|W(${CH[CHI - 1].name})| / |W(${S.name})|: the lines one step up (${CH[CHI - 1].lines})`]);
  $('ch-stats').innerHTML = rows.map(([v, l]) => `<div class="stat"><b style="font-size:16px">${v}</b><span>${l}</span></div>`).join('');
  $('ch-cap').textContent = S.h ? `${S.name}: its ${S.idx.length} roots, all of them roots of E8, drawn in ${S.name}'s own Coxeter plane (a ${S.h}-fold turn), turned to sit as close as possible to the group above`
    : S.idx.length ? `${S.name} = ${S.comp}: ${S.idx.length} roots, reducible, so no Coxeter plane of its own; drawn where they sat in A4's picture` : `${S.name}: no roots left${S.name === 'E0' ? ': the projective plane P², the simplest Fano surface' : ''}`;
  $('ch-note').innerHTML = `Below A4 the series keeps going: E3 = A2 × A1, E2 = A1, E1 with no roots, and E0. In algebraic geometry (classical, not in the repo) E<sub>n</sub> is the lattice of the del Pezzo surface,
    the Fano surface you get by blowing the projective plane P² up at n points: its lines, the curves of self-intersection −1, number 1, 3, 6, 10, 16, 27, 56, 240 for n = 1 … 8 (counted here), the 27 lines on a cubic surface
    at E6 and the 240 at E8; from n = 3 up each count is |W(E<sub>n</sub>)| / |W(E<sub>n−1</sub>)|, the Weyl group acting on the lines. E0 is P² itself, with none. E7 can also be built from the Fano plane, the 7-point plane
    over 𝔽₂. Each group from E8 to A4 is what is left of E8 when you cut nodes off the end of the long arm: its roots are exactly E8's roots in the span of the remaining simple roots (checked in the generator,
    with |Φ| = n·h and |W| = Π(m + 1) from the exponents). The diagram stays a T with arms 2, 3, k: k = 5, 4, 3, 2, 1 for E8, E7, E6, D5, A4. A T<sub>2,3,k</sub> root system is finite exactly when
    1/2 + 1/3 + 1/k &gt; 1, the condition for the triangle (2,3,k) to tile the sphere: (2,3,5) icosahedral for E8, (2,3,4) octahedral for E7, (2,3,3) tetrahedral for E6. At k = 6 the triangle is flat
    and T<sub>2,3,6</sub> is the affine Ẽ8; at k = 7 it is hyperbolic, Klein's (2,3,7), and T<sub>2,3,7</sub> is E10 (classical; the triangles are on the <a href="flow.html#tri-s">flow page</a>).
    The morph keeps each root's identity: roots that stay glide from the bigger group's picture into the smaller one's, and the rest fade out.`; }
function chStopWalk(){ CHWALK = false; clearTimeout(CHWT); $('chwalk').textContent = 'Walk the chain'; $('chwalk').classList.remove('on'); }
$('chflip').addEventListener('click', () => { chStopWalk(); chStopFlip(); if (CHU < 1) return; chFlip(); });
$('chfloop').addEventListener('click', () => { if (CHFL){ chStopFlip(); return; } chStopWalk(); CHFL = true; $('chfloop').textContent = 'Stop flipping'; $('chfloop').classList.add('on');
  const go = () => { if (!CHFL) return; CHFT = setTimeout(() => { if (CHFL) chFlip(go); }, 120); }; if (CHU >= 1) chFlip(go); else go(); });
$('chwalk').addEventListener('click', () => { chStopFlip(); if (CHWALK){ chStopWalk(); return; } CHWALK = true; $('chwalk').textContent = 'Stop'; $('chwalk').classList.add('on'); let dir = CHI === CH.length - 1 ? -1 : 1;
  const next = () => { if (!CHWALK) return; if (CHI + dir < 0 || CHI + dir >= CH.length) dir = -dir; chGo(CHI + dir); CHWT = setTimeout(next, 2300); }; next(); });

function renderStrips(){
  const box = $('c-strips'), W = Math.max(320, box.clientWidth), H = 330, m = {l: 40, r: 10, t: 26, b: 30}, gap = 26, units = 2 + 4 + 8, uw = (W - m.l - m.r - 2 * gap) / units;
  const sy = v => m.t + (1 - v / HT) * (H - m.t - m.b);
  const strips = [{name: 'Z²', d: 2, lines: [1], x0: m.l}, {name: 'Z⁴', d: 4, lines: [1, 3], x0: m.l + 2 * uw + gap}, {name: 'E8', d: 8, lines: [1, 7], x0: m.l + 6 * uw + 2 * gap}];
  let s = `<svg viewBox="0 0 ${W} ${H}"><g class="ax">`;
  for (const v of niceTicks(0, HT, 5)) s += `<line x1="${m.l}" x2="${W - m.r}" y1="${sy(v)}" y2="${sy(v)}"/><text x="${m.l - 6}" y="${sy(v) + 3.5}" text-anchor="end">${v}</text>`;
  s += `</g><text x="4" y="${m.t - 10}" class="lbl muted" style="font-size:10.5px">Im s</text>`;
  for (const st of strips){ const sx = v => st.x0 + v * uw;
    s += `<rect x="${sx(0)}" y="${m.t}" width="${st.d * uw}" height="${H - m.t - m.b}" style="fill:var(--band)"/>`;
    s += `<text x="${sx(st.d / 2)}" y="${m.t - 9}" text-anchor="middle" class="lbl" style="font-weight:650">${st.name}</text>`;
    for (let v = 0; v <= st.d; v++) s += `<text x="${sx(v)}" y="${H - m.b + 15}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">${v}</text>`;
    for (const L of st.lines) s += `<line x1="${sx(L)}" x2="${sx(L)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--ink);stroke-dasharray:4 4;opacity:.6"/>`;
    const dots = [];
    for (const L of st.lines) ZZ.forEach((g, k) => { const L0 = L === 1 ? 'ζ(s/2)' : L === 3 ? 'ζ(s/2 − 1)' : 'ζ(s/2 − 3)'; dots.push([L, 2 * g, 'var(--c1)', `s = ${L} + ${(2 * g).toFixed(3)}i<br>from ζ's zero ${k + 1}, ½ + ${g.toFixed(4)}i, through ${L0}`]); });
    if (st.d === 2) ZC.forEach((g, k) => dots.push([1, 2 * g, 'var(--c2)', `s = 1 + ${(2 * g).toFixed(3)}i<br>from L(s, χ₄)'s zero ${k + 1}, ½ + ${g.toFixed(4)}i`]));
    for (const [L, y, col, tp] of dots){ if (y > HT) continue; s += `<g data-tip="${esc(tp)}"><circle cx="${sx(L)}" cy="${sy(y)}" r="7" fill="transparent"/><circle cx="${sx(L) + (col === 'var(--c2)' ? 0 : 0)}" cy="${sy(y)}" r="3.8" style="fill:${col};stroke:var(--panel);stroke-width:1.3"/></g>`; }
    if (st.d === 4){ const step = TAU / Math.log(2); for (let k = 1; k * step <= HT; k++) s += `<g data-tip="${esc(`s = 2 + ${(k * step).toFixed(3)}i: 4<sup>1−s/2</sup> = 1, a zero of the factor 1 − 4<sup>1−s/2</sup>; the Lean statement excludes these points`)}"><circle cx="${sx(2)}" cy="${sy(k * step)}" r="7" fill="transparent"/><circle cx="${sx(2)}" cy="${sy(k * step)}" r="3.5" style="fill:var(--panel);stroke:var(--muted);stroke-width:1.5"/></g>`; } }
  s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">Re s</text>`;
  box.innerHTML = s + '</svg>';
  $('strip-cap').textContent = `0 < Im s < ${HT}; ${ZZ.length} zeros of ζ and ${ZC.length} of L(s, χ₄) with 0 < γ < ${HT / 2}, placed through the classical factorizations (w = s/2): Z²: 4ζ(w)L(w, χ₄); Z⁴: 8(1 − 4^(1−w))ζ(w)ζ(w − 1); E8: 240·2^(−w)ζ(w)ζ(w − 3)`;
  $('col-note').innerHTML = `Read across: E8 and Z⁴ carry nothing but copies of ζ's zeros, ½ + iγ moved to 1 + 2iγ and to 7 + 2iγ or 3 + 2iγ, so their line statements say no more and no less
    than RH. Z² carries ζ's zeros and the zeros of L(s, χ₄) (first at ½ + ${ZC[0].toFixed(4)}i) on the same line, which is why it needs GRH for χ₄ as well.`; }

// ---------- ζ on E8: the trace ----------
function zetaS(sr, t){ // ζ(sr + it) by Euler–Maclaurin, N ≈ t/π + 12, twelve Bernoulli terms
  const si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0;
  for (let n = 1; n < N; n++){ const l = Math.log(n), m = Math.exp(-sr * l); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const lN = Math.log(N), mN = Math.exp(-sr * lN), Nr = mN * Math.cos(t * lN), Ni = -mN * Math.sin(t * lN);
  const ar = N * Nr, ai = N * Ni, dr = sr - 1, di = t, dd = dr * dr + di * di;
  re += (ar * dr + ai * di) / dd; im += (ai * dr - ar * di) / dd; re += Nr / 2; im += Ni / 2;
  let pr = sr, pi = si, Tr = Nr / N, Ti = Ni / N;
  for (let k = 0; k < 12; k++){ re += BF[k] * (pr * Tr - pi * Ti); im += BF[k] * (pr * Ti + pi * Tr);
    for (const j of [2 * k + 1, 2 * k + 2]){ const qr = sr + j, nr = pr * qr - pi * si, ni = pr * si + pi * qr; pr = nr; pi = ni; }
    Tr /= N * N; Ti /= N * N; }
  return [re, im]; }
const EDT = 0.02, ENS = Math.round(80 / EDT), G1 = new Float64Array(2 * (ENS + 1)), G7 = new Float64Array(2 * (ENS + 1)), EAL = new Float64Array(ENS + 1), EZ = new Float64Array(ENS + 1);
let EMIRROR = 0;
(function traceE8(){ const L2P = Math.log(TAU); let prevArg = 0, wind = 0;
  for (let i = 0; i <= ENS; i++){ const t = i * EDT, [z1r, z1i] = zetaS(0.5, t), [zmr, zmi] = zetaS(-2.5, t), [z7r, z7i] = zetaS(3.5, t);
    let a3 = Math.atan2(zmi, zmr); if (i){ const d = a3 - prevArg; if (d > Math.PI) wind -= TAU; else if (d < -Math.PI) wind += TAU; } prevArg = a3;
    const [g05r, g05i] = lgam(0.5, t), [g35r, g35i] = lgam(3.5, t), psi = -t * L2P + g05i + a3 + wind;
    const E = Math.exp(-0.5 * LNPI + g05r) * 240 * Math.SQRT1_2 * Math.hypot(zmr, zmi);                 // |π^{−w}Γ(w)·240·2^{−w}·ζ(w − 3)|, w = ½ + it
    G1[2 * i] = Math.cos(psi) * z1r - Math.sin(psi) * z1i; G1[2 * i + 1] = Math.sin(psi) * z1r + Math.cos(psi) * z1i;   // Λ_E8(½ + it)/E = e^{iψ} ζ(½ + it)
    // Λ_E8(3.5 + it) from its own factors: π^{−w}Γ(w)·240·2^{−w}·ζ(w)ζ(w − 3) at w = 3.5 + it
    const mag = Math.exp(-3.5 * LNPI + g35r) * 240 * Math.pow(2, -3.5) / E, ph = -t * L2P + g35i;
    const pr = z7r * z1r - z7i * z1i, pim = z7r * z1i + z7i * z1r;
    G7[2 * i] = mag * (Math.cos(ph) * pr - Math.sin(ph) * pim); G7[2 * i + 1] = mag * (Math.sin(ph) * pr + Math.cos(ph) * pim);
    const th = lgam(0.25, t / 2)[1] - t / 2 * LNPI; EAL[i] = th - psi; EZ[i] = Math.cos(th) * z1r - Math.sin(th) * z1i;
    EMIRROR = Math.max(EMIRROR, Math.hypot(G7[2 * i] - G1[2 * i], G7[2 * i + 1] + G1[2 * i + 1])); } })();
let ET = 40, EU = 0, EPLAY = 0, EV = 0, EVANIM = 0, EVLOOP = false;   // EV: how far the mirror s ↦ 8 − s has turned the two curves
function renderE8Facts(){
  $('e8-facts').innerHTML = `<div>${ref('RH.DLadder.ZE8_eq_zeta')}: Z<sub>E8</sub>(w) = Σ<sub>v≠0</sub>(vᵀE₈v)<sup>−w</sup> = 240·2<sup>−w</sup>·ζ(w)·ζ(w − 3) for Re w &gt; 4.
      ${ref('RH.E8Absorption.hasMellin_P8_epstein')}: the spectrum is ½π<sup>−s/2</sup>Γ(s/2)Z<sub>E8</sub>(s/2); ${ref('RH.E8Absorption.mellin_P8reg_eq_zero_iff')}: in the strip it vanishes
      exactly where the continued Λ<sub>E8</sub>(s/2) does.</div>
    <div>So at s = 1 + 2it, w = ½ + it, the spectrum is ζ(½ + it) times π<sup>−w</sup>Γ(w)·240·2<sup>−w</sup>·ζ(w − 3); that factor has no zero there (ζ(−5/2 + it) ≠ 0,
      as ζ's only zeros left of the strip are −2, −4, …). ${ref('RH.DimensionCollapse.rh_iff_e8Lines')} and ${ref('RH.JHCollapse.hardy_e8')} are about exactly these zeros.</div>
    <div>${ref('RH.Counting.C.hardy_real')}: e<sup>iθ(t)</sup>ζ(½ + it) = Z(t), real; that is where both curves end at u = 1.</div>`; }
function renderE8Trace(){
  $('etv').textContent = ET.toFixed(1); $('euv').textContent = EU.toFixed(2);
  const box = $('c-e8tr'), W = Math.max(280, Math.min(box.clientWidth, 560)), H = W, cx = W / 2, cy = H / 2, pad = 24, n = Math.round(ET / EDT);
  let R = 0; for (let i = 0; i <= n; i++) R = Math.max(R, Math.hypot(G1[2 * i], G1[2 * i + 1])); R *= 1.1;
  const sc = (W / 2 - pad) / R, X = v => cx + sc * v, Y = v => cy - sc * v;
  const turn = (G, i, sgn) => { const a = sgn * EU * EAL[i], c = Math.cos(a), s2 = Math.sin(a); return [c * G[2 * i] - s2 * G[2 * i + 1], (1 - 2 * EV) * (s2 * G[2 * i] + c * G[2 * i + 1])]; };
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><g class="ax">`;
  for (const v of niceTicks(-R, R, 4)){ if (Math.abs(v) < 1e-12) continue; s += `<line x1="${X(v)}" x2="${X(v)}" y1="${pad - 8}" y2="${H - pad + 8}"/><line x1="${pad - 8}" x2="${W - pad + 8}" y1="${Y(v)}" y2="${Y(v)}"/><text x="${X(v)}" y="${cy + 14}" text-anchor="middle">${sup(v)}</text>`; }
  s += `</g><line x1="${pad - 12}" x2="${W - pad + 12}" y1="${cy}" y2="${cy}" style="stroke:var(--muted)"/><line x1="${cx}" x2="${cx}" y1="${pad - 12}" y2="${H - pad + 12}" style="stroke:var(--muted);opacity:.5"/>`;
  let imax = 0; const p1 = [], p7 = [];
  for (let i = 0; i <= n; i++){ const a = turn(G1, i, 1), b = turn(G7, i, -1); imax = Math.max(imax, Math.abs(a[1]), Math.abs(b[1])); p1.push((i ? 'L' : 'M') + X(a[0]).toFixed(1) + ',' + Y(a[1]).toFixed(1)); p7.push((i ? 'L' : 'M') + X(b[0]).toFixed(1) + ',' + Y(b[1]).toFixed(1)); }
  s += `<path d="${p1.join('')}" style="fill:none;stroke:var(--div-pos);stroke-width:${EU > 0.995 ? 3 : 1.7};stroke-linejoin:round"/><path d="${p7.join('')}" style="fill:none;stroke:var(--div-neg);stroke-width:1.5;stroke-dasharray:5 3;stroke-linejoin:round"/>`;
  const [a0] = [turn(G1, 0, 1)]; s += `<circle cx="${X(a0[0])}" cy="${Y(a0[1])}" r="3" style="fill:var(--ink)"/><text x="${X(a0[0])}" y="${Y(a0[1]) - 8}" text-anchor="middle" class="lbl muted halo" style="font-size:10.5px">t = 0</text>`;
  s += `<circle cx="${cx}" cy="${cy}" r="5" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.8"/><circle id="e8-mark1" r="5.5" style="fill:none;stroke:var(--div-pos);stroke-width:2;display:none"/><circle id="e8-mark7" r="5.5" style="fill:none;stroke:var(--div-neg);stroke-width:2;display:none"/></svg>`;
  box.innerHTML = s;
  const svg = box.querySelector('svg'), m1 = $('e8-mark1'), m7 = $('e8-mark7');
  svg.addEventListener('pointermove', ev => { const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width, py = (ev.clientY - r.top) * H / r.height;
    let best = -1, bd = 1e9; for (let i = 0; i <= n; i += 2){ const a = turn(G1, i, 1), d = (X(a[0]) - px) ** 2 + (Y(a[1]) - py) ** 2; if (d < bd){ bd = d; best = i; } }
    if (bd > 300){ m1.style.display = m7.style.display = 'none'; hideTip(); return; }
    const a = turn(G1, best, 1), b = turn(G7, best, -1); m1.setAttribute('cx', X(a[0])); m1.setAttribute('cy', Y(a[1])); m7.setAttribute('cx', X(b[0])); m7.setAttribute('cy', Y(b[1])); m1.style.display = m7.style.display = '';
    showTip(`t = ${(best * EDT).toFixed(2)}<br>Re s = 1: ${sup(a[0].toFixed(4))} ${a[1] < 0 ? '−' : '+'} ${Math.abs(a[1]).toFixed(4)}i<br>Re s = 7: ${sup(b[0].toFixed(4))} ${b[1] < 0 ? '−' : '+'} ${Math.abs(b[1]).toFixed(4)}i<br>Z(t) = ${sup(EZ[best].toFixed(4))}`, ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { m1.style.display = m7.style.display = 'none'; hideTip(); });
  const nz = ZZ.filter(g => g <= ET).length;
  $('e8-cap').textContent = `t from 0 to ${ET.toFixed(1)}: s = 1 + 2it and s = 7 + 2it` + (EU > 0.995 ? '; folded: both curves now lie on the real axis' : '') + (EV > 0.001 && EV < 0.999 ? `; mirror s ↦ 8 − s ${(100 * EV).toFixed(0)}% of the way${Math.abs(EV - 0.5) < 0.03 ? ': the two curves meet on the real line' : ''}` : EV >= 0.999 ? '; mirrored: the Re s = 1 curve now has the shape of the Re s = 7 one, and back' : '');
  $('e8-stats').innerHTML = [[`u = ${EU.toFixed(2)}`, EU < 0.005 ? 'the E8 trace and its mirror' : EU > 0.995 ? 'folded onto the real line: Hardy\'s Z(t)' : 'part of the way to the real line', true],
    [`${nz}`, 'zeros of ζ with γ ≤ t: both curves pass through 0 there'], [sup(fmtE(EMIRROR, 1)), 'largest gap between the Re s = 7 curve and the mirror of the Re s = 1 curve (t ≤ 80)'],
    [EU > 0.995 ? sup(fmtE(imax || 1e-300, 1)) : imax.toFixed(3), 'largest |imaginary part| on the curves']]
    .map(([v, l, w]) => `<div class="stat${w ? ' wide' : ''}"><b>${v}</b><span>${l}</span></div>`).join('');
  $('e8-note').innerHTML = `The Re s = 7 curve is computed from its own factors, π<sup>−w</sup>Γ(w)·240·2<sup>−w</sup>·ζ(w)ζ(w − 3) at w = 7/2 + it, and still comes out as the mirror image
    of the Re s = 1 curve: Λ<sub>E8</sub>(w) = Λ<sub>E8</sub>(4 − w), the functional equation of a weight-4 theta series, which the Lean's E8FE carries. The two lines hold the same zeros with
    opposite handedness; folding by the angle θ − ψ in opposite senses merges them into one real function, Z(t).`; }
$('et').addEventListener('input', e => { ET = +e.target.value; renderE8Trace(); });
const evStop = () => { if (EVLOOP){ EVLOOP = false; $('evloop').textContent = 'Keep flipping'; $('evloop').classList.remove('on'); } cancelAnimationFrame(EVANIM); };
$('evflip').addEventListener('click', () => { evStop(); const from = EV > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 2000); if (now - last > 30 || a === 1){ last = now; EV = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * a)); renderE8Trace(); } if (a < 1) EVANIM = requestAnimationFrame(step); };
  EVANIM = requestAnimationFrame(step); });
$('evloop').addEventListener('click', () => { const on = !EVLOOP; evStop(); if (!on) return; EVLOOP = true; $('evloop').textContent = 'Stop flipping'; $('evloop').classList.add('on');
  const t0 = performance.now() - Math.acos(1 - 2 * EV) / Math.PI * 2000; let last = 0;
  const step = now => { if (now - last > 30){ last = now; EV = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 2000); renderE8Trace(); } if (EVLOOP) EVANIM = requestAnimationFrame(step); };
  EVANIM = requestAnimationFrame(step); });
$('eu').addEventListener('input', e => { cancelAnimationFrame(EPLAY); EU = +e.target.value; renderE8Trace(); });
$('eplay').addEventListener('click', () => { cancelAnimationFrame(EPLAY); const u0 = EU > 0.995 ? 0 : EU, t0 = performance.now(), dur = 2600 * (1 - u0);
  const step = now => { const a = Math.min(1, (now - t0) / dur); EU = u0 + (1 - u0) * (0.5 - 0.5 * Math.cos(Math.PI * a)); $('eu').value = EU; renderE8Trace(); if (a < 1) EPLAY = requestAnimationFrame(step); };
  EPLAY = requestAnimationFrame(step); });

// ---------- ζ on E8: the trace by shell ----------
let BST = 10;
function shellTerm(n, t){ // T_n(½ + it) = ∫₁^∞ e^{−2πny}(y^{w−1} + y^{3−w}) dy, Simpson on y = 1 + x
  const X = 34 / (TAU * n), h = 0.0005, M = 2 * Math.ceil(X / h / 2), hh = X / M; let re = 0, im = 0;
  for (let j = 0; j <= M; j++){ const y = 1 + j * hh, ly = Math.log(y), e = Math.exp(-TAU * n * y), wgt = (j === 0 || j === M ? 1 : j % 2 ? 4 : 2) * hh / 3;
    const a = Math.exp(-0.5 * ly), b = Math.exp(2.5 * ly), c = Math.cos(t * ly), s2 = Math.sin(t * ly);
    re += wgt * e * (a * c + b * c); im += wgt * e * (a * s2 - b * s2); }
  return [re, im]; }
function lamDirect(t){ // π^{−w}Γ(w)·240·2^{−w}·ζ(w)ζ(w − 3), w = ½ + it
  const [z1r, z1i] = zetaS(0.5, t), [z3r, z3i] = zetaS(-2.5, t), [gr, gi] = lgam(0.5, t), lm = -0.5 * LNPI + gr + Math.log(240) - 0.5 * Math.log(2), la = -t * LNPI + gi - t * Math.log(2);
  const pr = z1r * z3r - z1i * z3i, pi = z1r * z3i + z1i * z3r, m = Math.exp(lm); return [m * (Math.cos(la) * pr - Math.sin(la) * pi), m * (Math.sin(la) * pr + Math.cos(la) * pi)]; }
function renderBShell(){
  $('bstv').textContent = BST.toFixed(4);
  const t = BST, wr = 0.5, wi = t, inv = (a, b) => { const d = a * a + b * b; return [a / d, -b / d]; }, [p1r, p1i] = inv(wr, wi), [p2r, p2i] = inv(4 - wr, -wi);
  let Sr = -(p1r + p2r), Si = -(p1i + p2i); const steps = [[0, Sr, Si]], terms = [];
  for (let n = 1; n <= 8; n++){ const [tr, ti] = shellTerm(n, t), c = 240 * S3[n]; terms.push(Math.hypot(c * tr, c * ti)); Sr += c * tr; Si += c * ti; steps.push([n, Sr, Si]); }
  const [Lr, Li] = lamDirect(t), Lm = Math.hypot(Lr, Li);
  const box = $('c-bshell'), W = Math.max(280, Math.min(box.clientWidth, 560)), H = 260, m = {l: 50, r: 14, t: 12, b: 32}, lg = v => Math.log10(Math.max(v, 1e-19));
  const ys = steps.map(st => lg(Math.hypot(st[1], st[2]))), ylo = Math.min(-18.5, Math.floor(Math.min(...ys, lg(Lm)) - 0.5)), yhi = Math.ceil(Math.max(...ys) + 0.5);
  const f = frame(W, H, m, [-0.5, 8.5], [ylo, yhi], {xt: [0, 1, 2, 3, 4, 5, 6, 7, 8], xfmt: v => v ? 'shell ' + v : 'photon', yt: niceTicks(ylo, yhi, 5).filter(v => Number.isInteger(v))});
  let g = `<svg viewBox="0 0 ${W} ${H}">` + f.s.replace(/text-anchor="end">(−?\d+)<\/text>/g, (mm, v) => 'text-anchor="end">10<tspan baseline-shift="super" font-size="8">' + v + '</tspan></text>');
  g += `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(lg(Lm))}" y2="${f.sy(lg(Lm))}" style="stroke:var(--c2);stroke-width:1.6;stroke-dasharray:5 4"/>`;
  g += `<path d="${steps.map((st, i) => (i ? 'L' : 'M') + f.sx(st[0]).toFixed(1) + ',' + f.sy(ys[i]).toFixed(1)).join('')}" style="fill:none;stroke:var(--c1);stroke-width:1.8"/>`;
  steps.forEach((st, i) => g += `<circle cx="${f.sx(st[0])}" cy="${f.sy(ys[i])}" r="5" style="fill:${i ? 'var(--c1)' : 'var(--ink)'};stroke:var(--panel);stroke-width:1.5" data-tip="${esc(i ? `after shell ${i} (${240 * S3[i]} vectors): |sum| = ${Math.hypot(st[1], st[2]).toExponential(3)}<br>this shell's term: ${terms[i - 1].toExponential(3)}` : `the photon term −1/w − 1/(4 − w): ${Math.hypot(st[1], st[2]).toExponential(3)}`)}"/>`);
  box.innerHTML = g + '</svg>';
  const last = steps[8], diff = Math.hypot(last[1] - Lr, last[2] - Li);
  $('bs-cap').textContent = `t = ${t.toFixed(4)}: log scale; the dashed line is the exact value, computed from ζ`;
  $('bs-stats').innerHTML = [[Math.hypot(steps[0][1], steps[0][2]).toExponential(2), 'the photon term −1/w − 1/(4 − w)'], [terms[0].toExponential(2), 'shell 1\'s term (240 roots)'],
    [Math.hypot(last[1], last[2]).toExponential(2), 'photon + shells 1–8'], [Lm.toExponential(2), '|Λ_E8(½ + it)| from 240·2^(−w)ζ(w)ζ(w − 3)'], [diff.toExponential(1), 'gap between the two (float and quadrature error)']]
    .map(([v, l]) => `<div class="stat"><b>${sup(v)}</b><span>${l}</span></div>`).join('');
  const ratio = Math.hypot(steps[0][1], steps[0][2]) / Math.max(Lm, 1e-300);
  $('bs-note').innerHTML = `The photon term and shell 1 are each about ${Math.hypot(steps[0][1], steps[0][2]).toExponential(0)}; shells 2, 3, … shrink by e<sup>−2π</sup> ≈ 1/535 each. Added up they cancel the photon to
    ${Lm < 1e-15 ? 'about 10⁻¹², the accuracy of this quadrature: here Λ is 0, a zero of ζ, and the cancellation is complete' : `one part in ${ratio.toExponential(0)}`}, and the remainder is the exact E8 spectrum, ζ(½ + it) times a factor that never vanishes. So on the line the shells are not
    separate pieces of ζ: they are what cancels the photon, and ζ is what the cancellation leaves. The shell terms here are computed by quadrature to about 10⁻¹²; past t ≈ 20 the remainder falls toward that and the split stops resolving it.`; }
$('bst').addEventListener('input', e => { BST = +e.target.value; renderBShell(); });
$('bszero').addEventListener('click', () => { BST = ZZ[0]; $('bst').value = BST; renderBShell(); });

// ---------- ζ on E8: the shells ----------
let SH = 0;
const sig3 = n => { let s = 0; for (let k = 1; k <= n; k++) if (n % k === 0) s += k ** 3; return s; };
function renderShells(){
  $('shseg').innerHTML = [['all', 0], ['1', 1], ['2', 2], ['3', 3]].map(([l, v]) => `<button type="button" class="${SH === v ? 'on' : ''}" data-v="${v}">${v ? 'shell ' + l : 'all three'}</button>`).join('');
  $('shseg').querySelectorAll('button').forEach(b => b.onclick = () => { SH = +b.dataset.v; renderShells(); });
  const wrap = $('w-sh'), W = Math.max(260, Math.min(wrap.clientWidth, 520)), H = W, c = W / 2, dpr = window.devicePixelRatio || 1, cv = $('c-sh');
  cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; wrap.style.width = W + 'px'; wrap.style.margin = '0 auto';
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const show = SH ? [SH] : [3, 2, 1]; let rmax = 0; for (const n of show){ const a = D.shxy[n]; for (let i = 0; i < a.length; i += 2) rmax = Math.max(rmax, Math.hypot(a[i], a[i + 1])); }
  const R = (W / 2 - 10) / rmax, ink = css('--ink'), blue = css('--c1'), mid = css('--muted'), col = {1: ink, 2: blue, 3: mid}, rad = {1: 2.4, 2: 1.5, 3: 1};
  for (const n of show){ const a = D.shxy[n]; g.fillStyle = col[n]; g.globalAlpha = n === 3 ? 0.7 : 0.9;
    for (let i = 0; i < a.length; i += 2){ g.beginPath(); g.arc(c + R * a[i], c - R * a[i + 1], rad[n], 0, TAU); g.fill(); } }
  g.globalAlpha = 1;
  $('sh-cap').textContent = SH ? `shell ${SH}: the ${D.counts[SH]} vectors with vᵀE₈v = ${2 * SH}, projected with the plane of the roots` : `the ${D.counts[1] + D.counts[2] + D.counts[3]} vectors of shells 1–3, projected with the plane of the roots`;
  $('sh-legend').innerHTML = [1, 2, 3].map(n => `<span><span class="dot" style="background:${n === 1 ? 'var(--ink)' : n === 2 ? 'var(--c1)' : 'var(--muted)'}"></span>shell ${n}: ${D.counts[n]} = 240·${sig3(n)}</span>`).join('');
  let t = '<table class="data"><tr><th>n</th><th>vᵀE₈v = 2n, counted</th><th>240·σ₃(n)</th></tr>';
  for (let n = 1; n <= 8; n++) t += `<tr><td>${n}</td><td>${D.counts[n] !== undefined ? D.counts[n] : '—'}</td><td>${240 * sig3(n)}</td></tr>`;
  $('sh-table').innerHTML = t + '</table><p class="note">counted for n ≤ 4 by enumerating every integer v with vᵀE₈v ≤ 8 (26 641 points with the origin). σ₃ is multiplicative: 240·σ₃(6) = 240·9·28.</p>';
  const b = $('c-hecke'), Wb = Math.max(260, Math.min(b.clientWidth, 520)), Hb = 200, m = {l: 40, r: 12, t: 12, b: 28}, P = [2, 3, 5, 7, 11, 13];
  const ly = v => Math.log10(v), f = frame(Wb, Hb, m, [-0.5, P.length - 0.5], [ly(0.5), ly(60)], {xt: P.map((p, i) => i), xfmt: i => 'p = ' + P[i], yt: [ly(0.5), ly(1), ly(2), ly(5), ly(10), ly(20), ly(50)]});
  let h = `<svg viewBox="0 0 ${Wb} ${Hb}">` + f.s.replace(/>(−?[0-9.]+)<\/text>/g, (mm, v) => '>' + (+(10 ** parseFloat(v.replace('−', '-'))).toPrecision(2)) + '</text>');
  h += `<rect x="${m.l}" y="${f.sy(ly(2))}" width="${Wb - m.l - m.r}" height="${f.sy(ly(0.5)) - f.sy(ly(2))}" style="fill:var(--band)"/><text x="${Wb - m.r - 4}" y="${f.sy(ly(2)) + 14}" text-anchor="end" class="lbl muted halo" style="font-size:10.5px">cusp band: |a<tspan baseline-shift="sub" font-size="8">p</tspan>| ≤ 2p<tspan baseline-shift="super" font-size="8">3/2</tspan></text>`;
  P.forEach((p, i) => { const v = p ** 1.5 + p ** -1.5; h += `<g data-tip="${esc(`p = ${p}: σ₃(p) = 1 + p³ = ${1 + p ** 3}<br>divided by p<sup>3/2</sup>: ${v.toFixed(3)}, outside [−2, 2]`)}"><circle cx="${f.sx(i)}" cy="${f.sy(ly(v))}" r="10" fill="transparent"/><rect x="${f.sx(i) - 5}" y="${f.sy(ly(v)) - 5}" width="10" height="10" transform="rotate(45 ${f.sx(i)} ${f.sy(ly(v))})" style="fill:var(--ink)"/></g>`; });
  b.innerHTML = h + '</svg>';
  $('sh-note').innerHTML = `The shell sizes are the Hecke numbers of E8's theta function: for a prime p, σ₃(p) = 1 + p³. Divided by p<sup>3/2</sup> that is p<sup>3/2</sup> + p<sup>−3/2</sup>, the two
    spins p<sup>±3/2</sup> never balanced, far outside the band [−2, 2] where the Hecke numbers of a weight-4 cusp form would have to lie: a photon at every prime, like q + 1 on the cusp page.
    For SL₂(ℤ) there is no cusp form of weight 4 at all (classical), so E8's theta function is pure photon, and its spectrum carries ζ and nothing else: ζ(w)ζ(w − 3).`; }

// ---------- the photon walks on E8 ----------
const S3 = [0]; for (let n = 1; n <= 240; n++) S3.push(sig3(n));
const thetaP = t => { let s = 0; for (let n = 1; n <= 240; n++){ const e = Math.exp(-TAU * n * t); if (e < 1e-30) break; s += 240 * S3[n] * e; } return s; };   // Σ_{v≠0} e^{−πt vᵀE₈v}
const Kret = tau => tau >= 0.5 ? 1 + thetaP(tau) : Math.pow(tau, -4) * (1 + thetaP(1 / tau));                                        // return density at time τ
const shareW = (tau, n) => Math.pow(tau, -4) * 240 * S3[n] * Math.exp(-TAU * n / tau) / Kret(tau);                                     // paths winding by shell n
let W8T = Math.pow(10, -0.45), W8M = 'paths', W8YAW = 0.6, W8PITCH = 1.22, W8SPIN = true, W8PLAY = 0, W8RAF = 0;
let W8U = 0, W8B = {l: -0.45, m: 'paths'};   // the flip: u of the way from the base (log τ₀, picture) to (−log τ₀, the other picture)
const W8P = (() => { const P = [{x: 0, y: 0, z: 0, n: 0}]; for (const n of [1, 2, 3]){ const a = D.shxy[n], z = D.shz[n]; for (let i = 0; i < z.length; i++) P.push({x: a[2 * i], y: a[2 * i + 1], z: z[i], n}); } return P; })();
function renderW8Facts(){
  $('w8-facts').innerHTML = `<div>In the Lean, P₈(u) = Σ<sub>v≠0</sub> e<sup>−πu² vᵀE₈v</sup> and P₈reg(u) = P₈(u) − u<sup>−8</sup>. The lemma <span class="mono">theta_E8_inversion</span>
      (proved in the frozen E8Absorption definitions) is 1 + P₈(1/u) = u⁸(1 + P₈(u)): E8 is its own dual, and ${ref('RH.E8Hodge.e8_unimodular')} makes the torus volume 1.</div>
    <div>So with u = 1/√τ the return density splits exactly: K(τ) = τ<sup>−4</sup> (the photon) + 1 (the even spread) + τ<sup>−4</sup>P₈reg(1/√τ) (what is left, the lattice's own part).</div>
    <div>${ref('RH.E8Absorption.hasMellin_P8reg')}: the Mellin transform of P₈reg is Λ₈ on 0 &lt; Re s &lt; 8; ${ref('RH.E8Absorption.mellin_P8reg_eq_zero_iff')}: it vanishes exactly where Λ<sub>E8</sub>(s/2) does,
      which on Re s = 1 and 7 is at ζ's zeros (the trace above).</div>`; }
function drawW8(){
  const wrap = $('w-w8'), Wc = Math.max(280, Math.min(wrap.clientWidth, 560)), Hc = Wc, c = Wc / 2, dpr = window.devicePixelRatio || 1, cv = $('c-w8');
  if (cv.width !== Math.round(Wc * dpr)){ cv.width = Math.round(Wc * dpr); cv.height = Math.round(Hc * dpr); cv.style.width = Wc + 'px'; cv.style.height = Hc + 'px'; wrap.style.width = Wc + 'px'; wrap.style.margin = '0 auto'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, Wc, Hc);
  const cy = Math.cos(W8YAW), sy = Math.sin(W8YAW), cp = Math.cos(W8PITCH), sp = Math.sin(W8PITCH), S = Wc / 2 / 2.05;
  const wt = n => W8M === 'paths' ? Math.exp(-TAU * n / W8T) : Math.exp(-TAU * n * W8T);
  const ws = [1, wt(1), wt(2), wt(3)], lb = w => Math.max(0, Math.min(1, (Math.log10(Math.max(w, 1e-300)) + 6) / 6));   // brightness: log weight, 10⁻⁶ → 0, 1 → 1
  const pts = W8P.map(p => { const x1 = cy * p.x - sy * p.y, y1 = sy * p.x + cy * p.y, z1 = p.z * 0.9; const y2 = cp * y1 - sp * z1, z2 = sp * y1 + cp * z1; return {X: c + S * x1, Y: c - S * z2, d: y2, n: p.n}; });
  pts.sort((a, b) => b.d - a.d);
  const blue = hexRGB(css('--c1')), mute = hexRGB(css('--muted')), ink = css('--ink');
  for (const q of pts){ if (q.n === 0) continue; const b = lb(ws[q.n]), col = mute.map((m0, i) => Math.round(m0 + (blue[i] - m0) * Math.min(1, b * 1.2)));
    g.fillStyle = `rgba(${col.join(',')},${(0.12 + 0.88 * b).toFixed(3)})`; const r = 0.8 + 2.2 * b * (q.n === 1 ? 1.15 : q.n === 2 ? 0.9 : 0.7);
    g.beginPath(); g.arc(q.X, q.Y, r, 0, TAU); g.fill(); }
  const o = pts.find(q => q.n === 0), phs = W8M === 'paths' ? Math.pow(W8T, -4) / Kret(W8T) : 1 / Kret(W8T); g.fillStyle = ink; g.beginPath(); g.arc(o.X, o.Y, 3 + 9 * phs, 0, TAU); g.fill();
  g.strokeStyle = css('--panel'); g.lineWidth = 1.5; g.stroke();
  return ws; }
function renderW8(){
  $('w8tv').textContent = W8T < 1 ? W8T.toFixed(3) : W8T.toFixed(2);
  const ws = drawW8(), K = Kret(W8T), ph = Math.pow(W8T, -4), wind = K - ph - 1;
  $('w8-cap').textContent = `${W8P.length - 1} lattice vectors (shells 1–3) and the origin; ` + (W8M === 'paths' ? `shell n lit by e^(−2πn/τ): ${ws.slice(1).map((w, i) => `shell ${i + 1} ${w.toExponential(1)}`).join(', ')}` : `shell n lit by e^(−2πnτ): ${ws.slice(1).map((w, i) => `shell ${i + 1} ${w.toExponential(1)}`).join(', ')}`);
  $('w8-stats').innerHTML = [[`τ = ${W8T < 1 ? W8T.toFixed(3) : W8T.toFixed(2)}`, W8T < 0.6 ? 'early: the walker has not felt the lattice' : W8T < 1.6 ? 'the shells are switching on' : 'late: spread over the whole torus', true],
    [K.toPrecision(5), 'K(τ), the return density'], [ph.toPrecision(5), 'τ⁻⁴, the photon (never winds)'], ['1', 'the even spread over the torus'], [wind.toPrecision(4), 'τ⁻⁴P₈reg(1/√τ): what is left, from −1 early to 0 late']]
    .map(([v, l, w]) => `<div class="stat${w ? ' wide' : ''}"><b>${v}</b><span>${l}</span></div>`).join('');
  renderW8Charts(); }
function hexRGB(v){ return [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)); }
function renderW8Charts(){
  const L = [-1, 1], xs = []; for (let i = 0; i <= 240; i++) xs.push(L[0] + (L[1] - L[0]) * i / 240);
  // shares
  const b = $('c-w8share'), W = Math.max(260, b.clientWidth), H = 190, m = {l: 38, r: 24, t: 10, b: 28};
  const f = frame(W, H, m, L, [0, 1], {xt: [-1, -0.5, 0, 0.5, 1], xfmt: v => 'τ = ' + (+(10 ** v).toPrecision(2)), yt: [0, 0.5, 1]});
  const layers = xs.map(lx => { const tau = 10 ** lx, ph = Math.pow(tau, -4) / Kret(tau), s1 = shareW(tau, 1), s2 = shareW(tau, 2), s3 = shareW(tau, 3); return [ph, s1, s2, s3, Math.max(0, 1 - ph - s1 - s2 - s3)]; });
  const cols = ['var(--ink)', 'var(--c1)', 'var(--c1)', 'var(--c1)', 'var(--muted)'], ops = [0.85, 0.85, 0.55, 0.3, 0.25], names = ['photon (v = 0)', 'shell 1', 'shell 2', 'shell 3', 'shells ≥ 4'];
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s, acc = xs.map(() => 0);
  for (let k = 0; k < 5; k++){ const lo = acc.slice(), hi = acc.map((a, i) => a + layers[i][k]); acc = hi;
    s += `<path d="${xs.map((x, i) => (i ? 'L' : 'M') + f.sx(x).toFixed(1) + ',' + f.sy(hi[i]).toFixed(1)).join('')}${xs.slice().reverse().map((x, j) => 'L' + f.sx(x).toFixed(1) + ',' + f.sy(lo[xs.length - 1 - j]).toFixed(1)).join('')}Z" style="fill:${cols[k]};fill-opacity:${ops[k]};stroke:var(--panel);stroke-width:1"/>`; }
  const X = f.sx(Math.log10(W8T)); s += `<line x1="${X}" x2="${X}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--ink);stroke-width:1.5;stroke-dasharray:3 3"/>`;
  b.innerHTML = s + '</svg>';
  crosshair(b, W, m, L, lx => { const tau = 10 ** lx, ph = Math.pow(tau, -4) / Kret(tau), sh = [1, 2, 3].map(n => shareW(tau, n)); return `τ = ${tau.toPrecision(3)}<br>photon ${(100 * ph).toFixed(1)}%<br>shell 1 ${(100 * sh[0]).toFixed(1)}%, shell 2 ${(100 * sh[1]).toFixed(1)}%, shell 3 ${(100 * sh[2]).toFixed(1)}%<br>farther ${(100 * Math.max(0, 1 - ph - sh[0] - sh[1] - sh[2])).toFixed(1)}%`; });
  $('w8-legend').innerHTML = names.map((n, k) => `<span><span class="chip" style="background:${cols[k]};opacity:${ops[k]}"></span>${n}</span>`).join('');
  // K(τ)
  const b2 = $('c-w8K'), W2 = Math.max(280, b2.clientWidth), H2 = 230, m2 = {l: 44, r: 12, t: 10, b: 30};
  const f2 = frame(W2, H2, m2, L, [-0.3, 4.3], {xt: [-1, -0.5, 0, 0.5, 1], xfmt: v => +(10 ** v).toPrecision(2), xlab: 'τ', yt: [0, 1, 2, 3, 4]});
  let t = `<svg viewBox="0 0 ${W2} ${H2}">` + f2.s.replace(/text-anchor="end">([0-4])<\/text>/g, (mm, v) => 'text-anchor="end">' + (10 ** +v).toLocaleString('en-US') + '</text>');
  const pK = xs.map(x => [x, Math.log10(Kret(10 ** x))]), pP = xs.map(x => [x, -4 * x]).filter(p => p[1] <= 4.3);
  t += `<path d="${path(pP, f2.sx, f2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.4;stroke-dasharray:5 4"/><line x1="${m2.l}" x2="${W2 - m2.r}" y1="${f2.sy(0)}" y2="${f2.sy(0)}" style="stroke:var(--muted);stroke-width:1.4;stroke-dasharray:2 4"/>`;
  t += `<path d="${path(pK, f2.sx, f2.sy)}" style="fill:none;stroke:var(--c1);stroke-width:2.4"/>`;
  t += `<line x1="${f2.sx(0)}" x2="${f2.sx(0)}" y1="${m2.t}" y2="${H2 - m2.b}" style="stroke:var(--line)"/><text x="${f2.sx(0) + 5}" y="${m2.t + 12}" class="lbl muted halo" style="font-size:10.5px">τ = 1: self-dual</text>`;
  t += `<text x="${f2.sx(-0.92)}" y="${f2.sy(3.68) + 16}" class="lbl halo" style="font-size:11px">τ⁻⁴: photon</text><text x="${f2.sx(0.62)}" y="${f2.sy(0) - 7}" class="lbl muted halo" style="font-size:11px">1: even spread</text><text x="${f2.sx(0.15)}" y="${f2.sy(Math.log10(Kret(10 ** 0.15))) - 9}" class="lbl halo" style="font-size:11px;fill:var(--c1)">K(τ)</text>`;
  const lt = Math.log10(W8T); t += `<circle cx="${f2.sx(lt)}" cy="${f2.sy(Math.log10(Kret(W8T)))}" r="5" style="fill:var(--c1);stroke:var(--panel);stroke-width:1.5"/>`;
  b2.innerHTML = t + '</svg>';
  crosshair(b2, W2, m2, L, lx => { const tau = 10 ** lx, K = Kret(tau); return `τ = ${tau.toPrecision(3)}<br>K = ${K.toPrecision(6)}<br>photon τ⁻⁴ = ${Math.pow(tau, -4).toPrecision(4)}<br>left = τ⁻⁴P₈reg(1/√τ) = ${(K - Math.pow(tau, -4) - 1).toPrecision(4)}`; });
  $('w8-note').innerHTML = `The two lightings are the two sides of the same identity: paths winding by v weigh e<sup>−π|v|²/τ</sup>, modes of the torus decay as e<sup>−πτ|v|²</sup>, and
    τ<sup>−4</sup>Σe<sup>−π|v|²/τ</sup> = Σe<sup>−πτ|v|²</sup> because E8 is its own dual (the inversion lemma). Switch the lighting at a time τ and you see the picture at time 1/τ: the walk
    and the spectrum are mirror images, equal at τ = 1. <b>Flip τ ↦ 1/τ</b> runs that: time goes from τ to 1/τ through the self-dual point, the lighting switches there, and the cloud ends exactly as it began. The 3D axes are E8's Coxeter plane (the 30-fold turn, seen from above) and one direction of the plane of exponent 11.`; }
let W8DIRTY = true;
function w8Loop(){ if (W8SPIN && !document.hidden){ W8YAW += 0.0035; W8DIRTY = true; } if (W8DIRTY){ drawW8(); W8DIRTY = false; } W8RAF = requestAnimationFrame(w8Loop); }
const w8SetMode = m => { W8M = m; $('w8mode').querySelectorAll('button').forEach(x => x.classList.toggle('on', x.dataset.m === m)); };
const w8Base = () => { W8U = 0; W8B = {l: Math.log10(W8T), m: W8M}; $('w8u').value = 0; $('w8uv').textContent = '0%'; };
function w8Apply(){ const lx = W8B.l * Math.cos(Math.PI * W8U);   // log τ runs from log τ₀ to −log τ₀ through τ = 1, where the two pictures trade places
  W8T = 10 ** lx; $('w8t').value = lx; w8SetMode(W8U > 0.5 ? (W8B.m === 'paths' ? 'modes' : 'paths') : W8B.m); $('w8u').value = W8U; $('w8uv').textContent = Math.round(100 * W8U) + '%'; renderW8(); }
$('w8t').addEventListener('input', e => { cancelAnimationFrame(W8PLAY); W8T = 10 ** +e.target.value; w8Base(); renderW8(); });
$('w8mode').querySelectorAll('button').forEach(bt => bt.addEventListener('click', () => { w8SetMode(bt.dataset.m); w8Base(); renderW8(); }));
$('w8u').addEventListener('input', e => { cancelAnimationFrame(W8PLAY); W8U = +e.target.value; w8Apply(); });
$('w8flip').addEventListener('click', () => { cancelAnimationFrame(W8PLAY); const u0 = W8U, u1 = W8U > 0.5 ? 0 : 1, t0 = performance.now(), dur = 2600 * Math.max(0.15, Math.abs(u1 - u0));
  const step = now => { const a = Math.min(1, (now - t0) / dur); W8U = u0 + (u1 - u0) * (0.5 - 0.5 * Math.cos(Math.PI * a)); w8Apply(); if (a < 1) W8PLAY = requestAnimationFrame(step); };
  W8PLAY = requestAnimationFrame(step); });
$('w8spin').addEventListener('click', () => { W8SPIN = !W8SPIN; $('w8spin').textContent = W8SPIN ? 'Pause rotation' : 'Rotate'; });
$('w8play').addEventListener('click', () => { cancelAnimationFrame(W8PLAY); let lx = -1; const t0 = performance.now();
  const step = now => { lx = -1 + 2 * Math.min(1, (now - t0) / 9000); W8T = 10 ** lx; $('w8t').value = lx; w8Base(); renderW8(); if (lx < 1) W8PLAY = requestAnimationFrame(step); }; W8PLAY = requestAnimationFrame(step); });
{ const wrap = $('w-w8'); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: W8YAW, pitch: W8PITCH}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; W8YAW = drag.yaw + (e.clientX - drag.x) * 0.01; W8PITCH = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); W8DIRTY = true; });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }

// ---------- the dimension fan ----------
// τ(n) exactly, from q dΔ/dq = E₂Δ: (n − 1)τ(n) = −24 Σ_{m<n} σ₁(m) τ(n − m)
const NTAU = 320, TAUB = [0n, 1n]; { const s1 = [0n]; for (let m = 1; m <= NTAU; m++){ let v = 0n; for (let k = 1; k <= m; k++) if (m % k === 0) v += BigInt(k); s1.push(v); }
  for (let n = 2; n <= NTAU; n++){ let acc = 0n; for (let m = 1; m < n; m++) acc += s1[m] * TAUB[n - m]; TAUB.push(-24n * acc / BigInt(n - 1)); } }
const TAUN = TAUB.map(Number);
const DE4 = [0]; for (let n = 1; n <= NTAU; n++){ let v = 0; for (let m = 0; m < n; m++) v += (m ? 240 * sig3(m) : 1) * TAUN[n - m]; DE4.push(v); }   // ΔE₄ = Σ a(n)qⁿ
// a cusp form f of weight k on SL₂(ℤ): Λ(s) = (2π)^{−s}Γ(s)L(f, s) = ∫₀^∞ f(iy) y^{s−1} dy, rotated to the rays arg z = ±φ, |z| ≥ 1
function cuspLine(a, k, T, dt){ const del = 0.3, phi = Math.PI / 2 - del, cph = Math.cos(phi), sph = Math.sin(phi), h = 0.01, R = 34, M = Math.round((R - 1) / h);
  const zr = new Float64Array(M + 1), zi = new Float64Array(M + 1), lr = new Float64Array(M + 1);
  for (let j = 0; j <= M; j++){ const r = 1 + j * h; let fr = 0, fi = 0;
    for (let n = 1; n <= 60; n++){ const e = Math.exp(-TAU * n * r * cph); if (e * Math.abs(a[n]) < 1e-300) continue; const ang = -TAU * n * r * sph; fr += a[n] * e * Math.cos(ang); fi += a[n] * e * Math.sin(ang); }
    const w = (j === 0 || j === M ? 1 : j % 2 ? 4 : 2) * h / 3, m = w * Math.pow(r, k / 2 - 1); zr[j] = fr * m; zi[j] = fi * m; lr[j] = Math.log(r); }
  const NT = Math.round(T / dt), out = new Float64Array(NT + 1), cr = Float64Array.from(zr), ci = Float64Array.from(zi), rr = lr.map(l => Math.cos(dt * l)), ri = lr.map(l => Math.sin(dt * l));
  for (let it = 0; it <= NT; it++){ const t = it * dt; let Sr = 0, Si = 0; for (let j = 0; j <= M; j++){ Sr += cr[j]; Si += ci[j]; const nr = cr[j] * rr[j] - ci[j] * ri[j]; ci[j] = cr[j] * ri[j] + ci[j] * rr[j]; cr[j] = nr; }
    // Λ(k/2 + it) = 2 Re[e^{iφ(k/2 + it)} S];  Z_f(t) = Λ (2π)^{k/2} / |Γ(k/2 + it)|, real, |Z_f| = |L(f, k/2 + it)|
    const ang = phi * k / 2, lam = 2 * (Math.cos(ang) * Sr - Math.sin(ang) * Si), lg = -phi * t + (k / 2) * Math.log(TAU) - lgam(k / 2, t)[0];
    out[it] = lam * Math.exp(lg); }
  return out; }
function zerosFromGrid(Z, dt){ const z = []; for (let i = 1; i < Z.length; i++) if (Z[i - 1] * Z[i] < 0) z.push((i - 1 + Z[i - 1] / (Z[i - 1] - Z[i])) * dt); return z; }
const FDT = 0.01, FT = 40, ZDEL = cuspLine(TAUN, 12, FT, FDT), ZDE4 = cuspLine(DE4, 16, FT, FDT), ZDELz = zerosFromGrid(ZDEL, FDT), ZDE4z = zerosFromGrid(ZDE4, FDT);
const LATS = [{D: 2, name: 'Z²', mid: 'chi'}, {D: 4, name: 'Z⁴', mid: 'factor'}, {D: 8, name: 'E8', mid: null}, {D: 16, name: 'D16⁺', mid: null}, {D: 24, name: 'Leech', mid: 'delta'}, {D: 32, name: 'E8⁴, BW32', mid: 'de4'}];
let FB = 0.5, FL = 4;
function renderFanFacts(){
  $('fan-facts').innerHTML = `<div>${ref('RH.FoldOrbits.rungM_eq_spin')}: the photon part of a weight-D/2 theta function carries ζ(w)·ζ(w − ((D − 1)/2 − ½)), so ζ's zeros sit on Re w = ½ and on the spin axis (D − 1)/2:
      ${ref('RH.FoldOrbits.spinAxis_eight')} 7/2, ${ref('RH.FoldOrbits.spinAxis_sixteen')} 15/2, ${ref('RH.FoldOrbits.spinAxis_twentyfour')} 23/2.</div>
    <div>${ref('RH.FoldOrbits.cuspLine_eq_midpoint')}: the cusp forms' line is the midpoint D/4; ${ref('RH.FoldOrbits.threeAxes_equidistant')}: the three lines are equally spaced; ${ref('RH.FoldOrbits.threeAxes_merge_iff')}: any two of them meet only at D = 2.</div>
    <div>${ref('RH.CascadeBridge.D16Rung.ZPair_eq_zeta')}: E8 ⊕ E8 (the theta of D16⁺ too) has spectrum 480·2<sup>−w</sup>ζ(w)ζ(w − 7), ζ alone; ${ref('RH.CascadeBridge.D16Rung.mellin_P16reg_eq_zero_iff_zeta')}.
      ${ref('RH.LadderRing.leechForm_apply')}: Θ<sub>Leech</sub> = Θ<sub>E8</sub>³ − 720Δ; ${ref('RH.FoldOrbits.discriminant_axes')} and ${ref('RH.FoldOrbits.discriminant_funcEq')}: Δ's reflection is s ↦ 12 − s, centre 6 = 24/4.
      ${ref('RH.Doubling.E4_pow_four_decomp')} and ${ref('RH.Doubling.E4_pow_four_cusp_component')}: E₄⁴ = E₁₆ + (3456000/3617)ΔE₄, a nonzero cusp part; ${ref('RH.Doubling.finrank_weight_sixteen')}: weight 16 has exactly these two directions.</div>
    <div>${ref('RH.FoldOrbits.orbitLines_onAxis')}: a zero on the line occupies only ½ and the spin axis; ${ref('RH.FoldOrbits.midpoint_mem_orbitLines_iff')}: a zero at β meets the middle line exactly at D = 4β or 4(1 − β);
      ${ref('RH.FoldOrbits.rh_iff_no_badRung')} and ${ref('RH.FoldOrbits.foldStep_iff_rh')}: RH holds exactly when no such crossing falls in 2 &lt; D ≤ 4.</div>
    <div><b>Numbers off the lines.</b> ζ's trivial zeros −2, −4, … are the only zeros of ζ with Re ≤ 0 (${ref('RH.FoldOrbits.zeta_ne_zero_of_re_nonpos')}). The copy ζ(w − D/2 + 1) carries them into the strip
      as real zeros w = D/2 − 1 − 2j, rising in parallel to the spin axis and passing between the lines in mirror pairs around D/4; the one at w = 1 is swallowed by ζ's pole. ${ref('RH.FoldOrbits.rungDefinite_iff')}:
      a rung is definite when nothing of ζ or its copy sits on the corner line; ${ref('RH.FoldOrbits.not_rungDefinite_twelve_add')} and ${ref('RH.FoldOrbits.rungDefinite_gt_four_iff')}: above D = 4 that fails exactly at
      D = 8n + 12, where a trivial zero's copy lands on the corner. A nontrivial zero off the line would instead split into four distinct lines (${ref('RH.FoldOrbits.orbitLines_nodup_iff')}).</div>`; }
function renderFan(){
  $('fbv').textContent = FB.toFixed(3);
  $('fseg').innerHTML = LATS.map((L, i) => `<button type="button" class="${i === FL ? 'on' : ''}" data-i="${i}">${L.name.split(',')[0]}</button>`).join('');
  $('fseg').querySelectorAll('button').forEach(b => b.onclick = () => { FL = +b.dataset.i; renderFan(); renderFanStrip(); });
  const box = $('c-fan'), W = Math.max(320, box.clientWidth), H = 380, m = {l: 40, r: 118, t: 14, b: 42};
  const f = frame(W, H, m, [1, 34], [0, 16.6], {xt: [2, 4, 8, 16, 24, 32], xlab: 'D', yt: [0.5, 2, 4, 6, 8, 12, 16]});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s + `<rect x="${f.sx(2)}" y="${m.t}" width="${f.sx(4) - f.sx(2)}" height="${H - m.t - m.b}" style="fill:var(--band)"/>`;
  const line = (F, st) => `<path d="M${f.sx(2).toFixed(1)},${f.sy(F(2)).toFixed(1)} L${f.sx(34).toFixed(1)},${f.sy(F(34)).toFixed(1)}" style="${st}"/>`;
  s += line(() => 0.5, 'stroke:var(--c1);stroke-width:2.4') + line(D => (D - 1) / 2, 'stroke:var(--c1);stroke-width:2.4') + line(D => D / 4, 'stroke:var(--c2);stroke-width:2.2;stroke-dasharray:7 5');
  s += `<text x="${f.sx(34) + 6}" y="${f.sy(0.5) + 4}" class="lbl halo">½ photon line</text><text x="${f.sx(34) + 6}" y="${f.sy(16.5) + 4}" class="lbl halo">(D − 1)/2 spin axis</text><text x="${f.sx(34) + 6}" y="${f.sy(8.5) + 4}" class="lbl halo" style="fill:var(--c2)">D/4 middle line</text>`;
  s += `<line x1="${f.sx(2)}" x2="${f.sx(34)}" y1="${f.sy(1)}" y2="${f.sy(1)}" style="stroke:var(--muted);stroke-width:1;opacity:.6"/><text x="${f.sx(34) + 6}" y="${f.sy(1) - 6}" class="lbl muted halo" style="font-size:10.5px">w = 1: ζ's pole</text>`;
  for (let j = 1; j <= 7; j++){ const D0 = 4 + 4 * j; // the copy of ζ's trivial zero −2j: w = D/2 − 1 − 2j, from w = 1 (absorbed by the pole) upward
    s += `<path d="M${f.sx(D0).toFixed(1)},${f.sy(1).toFixed(1)} L${f.sx(34).toFixed(1)},${f.sy(16 - 2 * j).toFixed(1)}" style="stroke:var(--muted);stroke-width:1.1;stroke-dasharray:2 3"/>`;
    if (16 - 2 * j > 0.8) s += `<text x="${f.sx(34) - 2}" y="${f.sy(16 - 2 * j) - 4}" text-anchor="end" class="lbl muted" style="font-size:9.5px">from −${2 * j}</text>`;
    const Dc = 4 + 8 * j; if (Dc <= 34) s += `<g data-tip="${esc(`D = ${Dc} = 8·${j - 1} + 12: the copy of ζ's trivial zero −${2 * j} sits on the corner line Re w = ${Dc / 4}, so rung ${Dc} is not definite (not_rungDefinite_twelve_add)`)}"><circle cx="${f.sx(Dc)}" cy="${f.sy(Dc / 4)}" r="8" fill="transparent"/><path d="M${f.sx(Dc) - 4},${f.sy(Dc / 4) - 4} l8,8 m0,-8 l-8,8" style="stroke:var(--ink);stroke-width:2"/></g>`; }
  if (FB > 0.5025){ const red = 'stroke:var(--div-neg);stroke-width:1.5;stroke-dasharray:3 3'; s += line(() => FB, red) + line(() => 1 - FB, red) + line(D => FB + D / 2 - 1, red) + line(D => D / 2 - FB, red);
    const Dc = 4 * FB; s += `<circle cx="${f.sx(Dc)}" cy="${f.sy(FB)}" r="7" style="fill:none;stroke:var(--div-neg);stroke-width:2.4"/><text x="${f.sx(Dc) + 10}" y="${f.sy(FB) - 10}" class="lbl halo" style="font-weight:650">crossing at D = 4β = ${Dc.toFixed(2)}: a bad rung</text>`; }
  s += `<circle cx="${f.sx(2)}" cy="${f.sy(0.5)}" r="5" style="fill:var(--ink);stroke:var(--panel);stroke-width:1.5" data-tip="${esc('D = 2: the photon line, the middle line and the spin axis meet (threeAxes_merge_iff)')}"/>`;
  LATS.forEach((L, i) => { const X = f.sx(L.D), sel = i === FL, ys = [0.5, L.D / 4, (L.D - 1) / 2];
    s += `<line x1="${X}" x2="${X}" y1="${f.sy(ys[2])}" y2="${f.sy(0)}" style="stroke:var(--line);stroke-width:${sel ? 2 : 1}"/>`;
    const midTxt = L.mid === 'delta' ? `Δ's zeros (first at 6 + ${ZDELz[0].toFixed(3)}i)` : L.mid === 'de4' ? `ΔE₄'s zeros (first at 8 + ${ZDE4z[0].toFixed(3)}i)` : L.mid === 'factor' ? 'zeros of the factor 1 − 4^(1−w), excluded' : L.mid === 'chi' ? 'all three lines meet: ζ and L(s, χ₄)' : 'empty: no cusp form of this weight';
    if (L.D > 2){ for (const y of [ys[0], ys[2]]) s += `<circle cx="${X}" cy="${f.sy(y)}" r="5" style="fill:var(--c1);stroke:var(--panel);stroke-width:1.5" data-tip="${esc(`${L.name}: ζ's zeros on Re w = ${y}`)}"/>`;
      const fill = L.mid === 'delta' || L.mid === 'de4' ? 'var(--c2)' : 'var(--panel)', stroke = L.mid === 'factor' ? 'var(--muted)' : 'var(--c2)';
      s += `<circle cx="${X}" cy="${f.sy(ys[1])}" r="5" style="fill:${fill};stroke:${stroke};stroke-width:1.8" data-tip="${esc(`${L.name}: middle line Re w = ${ys[1]}: ${midTxt}`)}"/>`; }
    s += `<g style="cursor:pointer" data-fl="${i}"><rect x="${X - 26}" y="${H - m.b + 18}" width="52" height="20" fill="transparent"/><text x="${X}" y="${H - m.b + 32}" text-anchor="middle" class="lbl" style="font-weight:${sel ? 700 : 500}">${L.name.split(',')[0]}</text></g>`; });
  box.innerHTML = s + '</svg>';
  box.querySelectorAll('[data-fl]').forEach(g => g.addEventListener('click', () => { FL = +g.dataset.fl; renderFan(); renderFanStrip(); }));
  $('fan-cap').textContent = FB > 0.5025 ? `a hypothetical zero at β = ${FB.toFixed(3)}: its four lines β, 1 − β, β + D/2 − 1, D/2 − β; the middle line meets them at D = 4β = ${(4 * FB).toFixed(3)}` : 'β = ½: every zero on the line, so its two lines are exactly ½ and the spin axis, and nothing crosses the middle line after D = 2'; }
function renderFanStrip(){
  const L = LATS[FL], box = $('c-fstrip'), W = Math.max(280, box.clientWidth), H = 300, m = {l: 40, r: 12, t: 12, b: 32}, x1 = Math.max(1, L.D / 2);
  const f = frame(W, H, m, [0, x1], [0, FT], {xlab: 'Re w', xt: [...new Set([0, 0.5, L.D / 4, (L.D - 1) / 2].concat(L.D <= 4 ? [x1] : []).map(v => +v.toFixed(2)))].sort((a, b) => a - b)});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s;
  for (const [x, col, dash] of [[0.5, 'var(--c1)', ''], [(L.D - 1) / 2, 'var(--c1)', ''], [L.D / 4, 'var(--c2)', '6 4']]) s += `<line x1="${f.sx(x)}" x2="${f.sx(x)}" y1="${m.t}" y2="${H - m.b}" style="stroke:${col};stroke-width:1.2;opacity:.55;${dash ? 'stroke-dasharray:' + dash : ''}"/>`;
  const dot = (x, y, fill, stroke, tp) => y <= FT ? `<g data-tip="${esc(tp)}"><circle cx="${f.sx(x)}" cy="${f.sy(y)}" r="7" fill="transparent"/><circle cx="${f.sx(x)}" cy="${f.sy(y)}" r="3.8" style="fill:${fill};stroke:${stroke};stroke-width:1.4"/></g>` : '';
  const ax = [...new Set([0.5, (L.D - 1) / 2])];
  for (const x of ax) ZZ.forEach((g, k) => s += dot(x, g, 'var(--c1)', 'var(--panel)', `w = ${x} + ${g.toFixed(4)}i: ζ's zero ${k + 1}${x !== 0.5 ? ', copied to the spin axis' : ''}`));
  let leg = `<span><span class="dot" style="background:var(--c1)"></span>ζ's zeros</span>`;
  if (L.mid === 'chi'){ ZC.forEach((g, k) => s += dot(0.5, g, 'var(--c2)', 'var(--panel)', `w = ½ + ${g.toFixed(4)}i: L(s, χ₄)'s zero ${k + 1}`)); leg += `<span><span class="dot" style="background:var(--c2)"></span>L(s, χ₄)'s zeros, on the same line</span>`; }
  if (L.mid === 'factor'){ const st = TAU / Math.log(4); for (let k = 1; k * st <= FT; k++) s += dot(1, k * st, 'var(--panel)', 'var(--muted)', `w = 1 + ${(k * st).toFixed(4)}i: 4<sup>1−w</sup> = 1, excluded in the Lean statement`); leg += `<span><span class="dot" style="background:var(--panel);box-shadow:inset 0 0 0 1.5px var(--muted)"></span>the factor 1 − 4<sup>1−w</sup>, on the middle line</span>`; }
  if (L.mid === 'delta'){ ZDELz.forEach((g, k) => s += dot(6, g, 'var(--c2)', 'var(--panel)', `w = 6 + ${g.toFixed(4)}i: zero ${k + 1} of L(Δ, s)`)); leg += `<span><span class="dot" style="background:var(--c2)"></span>Δ's zeros, ${ZDELz.length} up to height ${FT}</span>`; }
  if (L.mid === 'de4'){ ZDE4z.forEach((g, k) => s += dot(8, g, 'var(--c2)', 'var(--panel)', `w = 8 + ${g.toFixed(4)}i: zero ${k + 1} of L(ΔE₄, s)`)); leg += `<span><span class="dot" style="background:var(--c2)"></span>ΔE₄'s zeros, ${ZDE4z.length} up to height ${FT}</span>`; }
  if (!L.mid) leg += `<span>middle line empty: no cusp form of weight ${L.D / 2}</span>`;
  const reals = []; for (let j = 1; L.D / 2 - 1 - 2 * j > 1; j++) reals.push([L.D / 2 - 1 - 2 * j, j]);
  for (const [x, j] of reals) s += `<g data-tip="${esc(`w = ${x}, on the real axis: the copy of ζ's trivial zero −${2 * j}, a real zero of this rung between the lines`)}"><rect x="${f.sx(x) - 5}" y="${f.sy(0) - 10}" width="10" height="10" fill="transparent"/><path d="M${f.sx(x)},${f.sy(0) - 9} l5,9 h-10 z" style="fill:var(--ink)"/></g>`;
  if (reals.length) leg += `<span>▲ real zeros at w = ${reals.map(r => r[0]).join(', ')}: ζ's trivial zeros −${reals.map(r => 2 * r[1]).join(', −')} carried in</span>`;
  box.innerHTML = s + '</svg>';
  $('fs-h').textContent = `${L.name}: the strip 0 < Re w < ${x1}`;
  $('fs-cap').textContent = L.mid === 'delta' || L.mid === 'de4' ? `the zeros of the two pieces: ζ on the outer lines, the cusp form on the middle line; the lattice's own spectrum is their sum, and its zeros are not drawn` : L.D === 2 ? 'the three lines are one: Re w = ½' : `Im w up to ${FT}; the spectrum vanishes exactly at these zeros`;
  $('fs-legend').innerHTML = leg;
  // Leech shells
  let t = '<table class="data"><tr><th>n</th><th>leech_values</th><th>(65520/691)(σ₁₁(n) − τ(n))</th><th></th></tr>'; let ok = 0;
  const s11 = n => { let v = 0n; for (let k = 1; k <= n; k++) if (n % k === 0) v += BigInt(k) ** 11n; return v; };
  for (let n = 1; n < D.leech.length; n++){ const num = 65520n * (s11(n) - TAUB[n]), q = num / 691n, exact = num % 691n === 0n, same = exact && q === BigInt(D.leech[n]); if (same) ok++;
    t += `<tr><td>${n}</td><td>${D.leech[n]}</td><td>${q}</td><td>${same ? '✓' : '✗'}</td></tr>`; }
  $('leech-table').innerHTML = t + `</table><p class="note">${ok} of ${D.leech.length - 1} agree; the left column is the sealed ${ref('RH.LadderRing.leech_values')}, the right is computed here from τ(n). ${ref('Thermo47.leech_shells')} states the first four. Shell 1 is empty: Leech has no vectors of norm 2.</p>`;
  $('fan-note').innerHTML = `Δ's zeros here are computed in this browser: τ(n) by the exact recurrence (n − 1)τ(n) = −24Σσ₁(m)τ(n − m), then Λ(Δ, s) = ∫₀^∞ Δ(iy)y<sup>s−1</sup>dy taken along rays at ±(π/2 − 0.3)
    from |z| = 1, which keeps the e<sup>−πt/2</sup> decay out of the arithmetic; the same for ΔE₄ with weight 16. First zeros: L(Δ) at 6 + ${ZDELz[0].toFixed(4)}i, L(ΔE₄) at 8 + ${ZDE4z[0].toFixed(4)}i.
    For Leech and dimension 32 the lattice's spectrum is a sum, photon part minus cusp part, with no Euler product: ζ still walks on the outer lines inside the photon part, but the lattice's own zeros are neither ζ's nor Δ's. That is where the collapse onto ζ stops.`; }
$('fb').addEventListener('input', e => { FB = +e.target.value; renderFan(); });

// ---------- the rungs as Kerr holes, in 3D ----------
let K3U = 0, K3FL = 0, K3FLON = false;
let K3D = 8, K3B = 0.5, K3SCALE = 'fit', K3PLAY = 0, K3T0 = performance.now(), K3A = {yaw: 0.5, pitch: 0.32}, K3F = {yaw: -0.72, pitch: 0.38};
const kerrOf = D => { const M = D / 4, a = Math.sqrt(D - 1) / 2, sq = Math.sqrt(Math.max(0, M * M - a * a)); const rp = M + sq, rm = M - sq;
  return {M, a, rp, rm, kp: (rp - rm) / (2 * (rp * rp + a * a)), km: (rp - rm) / (2 * (rm * rm + a * a)), op: a / (rp * rp + a * a), om: a / (rm * rm + a * a)}; };
const latName = D => ({4: 'Z⁴', 8: 'E8', 16: 'D16⁺', 24: 'Leech', 32: 'E8⁴, BW32'})[Math.round(D * 100) / 100] || null;
function proj3(v){ const cy = Math.cos(v.yaw), sy = Math.sin(v.yaw), cp = Math.cos(v.pitch), sp = Math.sin(v.pitch);
  return (x, y, z) => { const x1 = cy * x - sy * y, y1 = sy * x + cy * y; return [x1, sp * y1 + cp * z, cp * y1 - sp * z]; }; }
function setupCanvas(wrapId, cvId, maxW){ const wrap = $(wrapId), W = Math.max(260, Math.min(wrap.clientWidth, maxW)), dpr = window.devicePixelRatio || 1, cv = $(cvId);
  if (cv.width !== Math.round(W * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(W * dpr); cv.style.width = W + 'px'; cv.style.height = W + 'px'; wrap.style.width = W + 'px'; wrap.style.margin = '0 auto'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, W); return {g, W}; }
function drawK3A(time){
  const {g, W} = setupCanvas('w-k3a', 'c-k3a', 520), c = W / 2, k = kerrOf(K3D), P = proj3(K3A);
  const fitR = Math.sqrt(4 * k.M * k.M + k.a * k.a), maxR = Math.sqrt(4 * 64 + 31 / 4), S = (W / 2 - 14) / (K3SCALE === 'fit' ? fitR : maxR);
  const to = (x, y, z) => { const q = P(x, y, z); return [c + S * q[0], c - S * q[1]]; };
  const surf = (rOf, mer, par, phase, col, alpha, lw, dash) => { g.strokeStyle = col; g.globalAlpha = alpha; g.lineWidth = lw; g.setLineDash(dash || []);
    for (let i = 0; i < mer; i++){ const ph = phase + i * TAU / mer; g.beginPath(); for (let j = 0; j <= 40; j++){ const th = Math.PI * j / 40, r = rOf(th), R = Math.sqrt(r * r + k.a * k.a) * Math.sin(th), [X, Y] = to(R * Math.cos(ph), R * Math.sin(ph), r * Math.cos(th)); j ? g.lineTo(X, Y) : g.moveTo(X, Y); } g.stroke(); }
    for (let i = 1; i <= par; i++){ const th = Math.PI * i / (par + 1), r = rOf(th), R = Math.sqrt(r * r + k.a * k.a) * Math.sin(th), z = r * Math.cos(th); g.beginPath(); for (let j = 0; j <= 64; j++){ const ph = phase + TAU * j / 64, [X, Y] = to(R * Math.cos(ph), R * Math.sin(ph), z); j ? g.lineTo(X, Y) : g.moveTo(X, Y); } g.stroke(); }
    g.globalAlpha = 1; g.setLineDash([]); };
  const sp = 0.9 * time / 1000, blue = css('--c1'), mag = css('--c2'), mut = css('--muted'), ink = css('--ink');
  // spin axis
  { const [x1, y1] = to(0, 0, -1.25 * k.rp - 1), [x2, y2] = to(0, 0, 1.25 * k.rp + 1); g.strokeStyle = mut; g.setLineDash([3, 4]); g.beginPath(); g.moveTo(x1, y1); g.lineTo(x2, y2); g.stroke(); g.setLineDash([]); }
  const u = K3U, fl = r => (1 - u) * r + u * (2 * k.M - r), ergo = th => Math.sqrt(Math.max(0, k.M * k.M - k.a * k.a * Math.cos(th) ** 2));   // the flip r ↦ 2M − r, u of the way
  surf(th => fl(k.M + ergo(th)), 12, 3, sp * k.op, mut, 0.32, 1);
  surf(th => fl(k.M - ergo(th)), 8, 2, sp * k.om, mut, 0.3, 1, [2, 3]);
  surf(() => fl(k.rp), 14, 5, sp * k.op, blue, 0.85, 1.3);
  surf(() => k.M, 2, 1, 0, mag, 0.75, 1.3, [5, 4]);
  surf(() => fl(k.rm), 10, 3, sp * k.om, blue, 0.45, 1);
  { const rr = Math.sqrt(fl(0) ** 2 + k.a * k.a); g.strokeStyle = ink; g.lineWidth = 2.2; g.beginPath(); for (let j = 0; j <= 80; j++){ const ph = TAU * j / 80, [X, Y] = to(rr * Math.cos(ph), rr * Math.sin(ph), 0); j ? g.lineTo(X, Y) : g.moveTo(X, Y); } g.stroke(); }
  if (u > 0.001){ g.font = '600 12px ' + css('--sans'); g.fillStyle = css('--ink'); g.fillText(`r ↦ 2M − r: ${(100 * u).toFixed(0)}% of the way`, 10, 18); }
  const lab = (t, x, y, z, col) => { const [X, Y] = to(x, y, z); g.font = '600 11.5px ' + css('--sans'); g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(t, X + 6, Y); g.fillStyle = col; g.fillText(t, X + 6, Y); };
  const rq = Math.sqrt(k.M * k.M + k.a * k.a); lab((u > 0.5 ? 'was r₊, now r = ' : 'r₊ = ') + fl(k.rp).toFixed(2), 0, 0, fl(k.rp), blue); lab((u > 0.5 ? 'was r₋, now r = ' : 'r₋ = ') + fl(k.rm).toFixed(2), Math.sqrt(fl(k.rm) ** 2 + k.a * k.a), 0, -0.45 * k.rp - 0.3, blue);
  if (K3D > 2.3) lab('M = ' + k.M.toFixed(2), -rq * 0.75, 0, rq * 0.62, mag); }
function drawK3B(){
  const {g, W} = setupCanvas('w-k3b', 'c-k3b', 520), c = W / 2, P = proj3(K3F), S = W / 2 / 2.0;
  const X = D => (D - 17) / 15, Y = re => re / 8 - 1, Z = im => im / 25 - 1;
  const to = (D, re, im) => { const q = P(X(D), Y(re), Z(im)); return [c + S * q[0], c - S * q[1]]; };
  const line = (a, b, col, alpha, lw, dash) => { const [x1, y1] = to(...a), [x2, y2] = to(...b); g.strokeStyle = col; g.globalAlpha = alpha; g.lineWidth = lw; g.setLineDash(dash || []); g.beginPath(); g.moveTo(x1, y1); g.lineTo(x2, y2); g.stroke(); g.globalAlpha = 1; g.setLineDash([]); };
  const quad = (pts, col, alpha) => { g.fillStyle = col; g.globalAlpha = alpha; g.beginPath(); pts.forEach((p0, i) => { const [x, y] = to(...p0); i ? g.lineTo(x, y) : g.moveTo(x, y); }); g.closePath(); g.fill(); g.globalAlpha = 1; };
  const fx = (D, re) => (1 - K3U) * re + K3U * (D / 2 - re), F = q => [q[0], fx(q[0], q[1]), q[2]];   // the rung's mirror w ↦ D/2 − w, K3U of the way
  const lineF = (a, b, ...r) => line(F(a), F(b), ...r), quadF = (pts, col, alpha) => quad(pts.map(F), col, alpha);
  const blue = css('--c1'), mag = css('--c2'), mut = css('--muted'), red = css('--div-neg'), ink = css('--ink'), band = css('--band');
  // floor: the band and the lattice lines
  quad([[2, 0, 0], [4, 0, 0], [4, 1.5, 0], [2, 0.5, 0]], mut, 0.18);
  for (const D of [8, 16, 24, 32]) line([D, 0, 0], [D, (D - 1) / 2, 0], mut, 0.5, 1);
  lineF([2, 1, 0], [32, 1, 0], mut, 0.6, 1); for (let j = 1; j <= 7; j++) lineF([4 + 4 * j, 1, 0], [32, 15 - 2 * j, 0], ink, 0.55, 1.1, [2, 3]);
  line([2, 0, 0], [32, 0, 0], mut, 0.7, 1); line([2, 0, 0], [2, 0, 50], mut, 0.5, 1); line([32, 0, 0], [32, 16, 0], mut, 0.5, 1);
  // the three sheets
  const sheet = (S, col, alpha) => { quadF([[2, 0.5, 0], [32, S(32), 0], [32, S(32), 50], [2, 0.5, 50]], col, alpha); lineF([2, 0.5, 50], [32, S(32), 50], col, 0.5, 1); lineF([2, 0.5, 0], [32, S(32), 0], col, 0.5, 1); lineF([32, S(32), 0], [32, S(32), 50], col, 0.5, 1); };
  sheet(() => 0.5, blue, 0.07); sheet(D => D / 4, mag, 0.06); sheet(D => (D - 1) / 2, blue, 0.07);
  line([2, 0.5, 0], [2, 0.5, 50], ink, 0.8, 2);
  // ζ's threads: each zero on the inner sheet, and its copy riding the outer sheet
  for (const gm of ZZ){ if (gm > 50) continue; lineF([2, 0.5, gm], [32, 0.5, gm], blue, 0.55, 1.2); lineF([2, 0.5, gm], [32, 15.5, gm], blue, 0.55, 1.2); }
  // the cusp forms' zeros on the corner sheet
  const dot = (D, re, im, col, r) => { const [x, y] = to(D, fx(D, re), im); g.fillStyle = col; g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill(); g.strokeStyle = css('--panel'); g.lineWidth = 1; g.stroke(); };
  for (const gm of ZDELz) dot(24, 6, gm, mag, 3.2); for (const gm of ZDE4z) dot(32, 8, gm, mag, 3.2);
  // the slice at rung D: its three lines and the zeros on it
  const D = K3D; for (const re of [0.5, D / 4, (D - 1) / 2]) lineF([D, re, 0], [D, re, 50], re === D / 4 ? mag : blue, 0.95, 2.2);
  lineF([D, 0.5, 0], [D, (D - 1) / 2, 0], ink, 0.6, 1.4, [3, 3]); lineF([D, 0.5, 50], [D, (D - 1) / 2, 50], ink, 0.6, 1.4, [3, 3]);
  for (const gm of ZZ){ if (gm > 50) continue; dot(D, 0.5, gm, blue, 3.6); dot(D, (D - 1) / 2, gm, blue, 3.6); }
  // a zero off the line
  if (K3B > 0.5025){ const b = K3B, rd = [4, 3];
    lineF([2, b, 18], [32, b, 18], red, 0.9, 1.4, rd); lineF([2, 1 - b, 18], [32, 1 - b, 18], red, 0.9, 1.4, rd); lineF([2, b, 18], [32, b + 15, 18], red, 0.9, 1.4, rd); lineF([2, 1 - b, 18], [32, 16 - b, 18], red, 0.9, 1.4, rd);
    const [x, y] = to(4 * b, fx(4 * b, b), 18); g.strokeStyle = red; g.lineWidth = 2.4; g.beginPath(); g.arc(x, y, 7, 0, TAU); g.stroke(); }
  const lab = (t, p0, col) => { const [x, y] = to(...p0); g.font = '600 11px ' + css('--sans'); g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(t, x + 5, y - 4); g.fillStyle = col; g.fillText(t, x + 5, y - 4); };
  lab('outer horizon (D − 1)/2', F([32, 15.5, 52]), blue); lab('corner D/4', [32, 8, 52], mag); lab('inner horizon ½', F([32, 0.5, 52]), blue);
  lab('D = 2: one line', [2, 0.5, 54], ink); for (const Dl of [8, 16, 24, 32]) lab(latName(Dl).split(',')[0], [Dl, 0, -4], mut);
  lab('Im w', [2, 0, 50], mut); lab('Re w', [32, 16, 0], mut); }
function renderK3(){
  renderK3U();
  $('k3dv').textContent = K3D.toFixed(2) + (latName(K3D) ? ' (' + latName(K3D) + ')' : ''); $('k3bv').textContent = K3B.toFixed(3);
  $('k3seg').innerHTML = [2, 4, 8, 16, 24, 32].map(D => `<button type="button" class="${Math.abs(K3D - D) < 0.005 ? 'on' : ''}" data-d="${D}">${D === 2 ? 'D = 2' : latName(D).split(',')[0]}</button>`).join('');
  $('k3seg').querySelectorAll('button').forEach(b => b.onclick = () => { cancelAnimationFrame(K3PLAY); K3D = +b.dataset.d; $('k3d').value = K3D; renderK3(); });
  const k = kerrOf(K3D);
  $('k3-stats').innerHTML = [[K3D.toFixed(2), 'rung D' + (latName(K3D) ? ': ' + latName(K3D) : '')], [k.M.toFixed(3), 'mass M = D/4: the corner'], [k.a.toFixed(3), 'spin a = √(D − 1)/2'],
    ['½', 'inner horizon r₋: ζ\'s line'], [k.rp.toFixed(3), 'outer horizon r₊: ζ\'s copy'], [(k.rp - k.rm).toFixed(3), 'gap r₊ − r₋ = D/2 − 1 (the spin 3, 7, 11, 15 at 8, 16, 24, 32)'],
    [k.km.toFixed(4), 'κ₋ = (D − 2)/D'], [k.kp.toFixed(4), 'κ₊ = (D − 2)/(D(D − 1))'], [K3D - 2 < 1e-9 ? '0 / 0' : (k.km / k.kp).toFixed(3), K3D - 2 < 1e-9 ? 'κ₋/κ₊: both are 0 at D = 2 (D − 1 = 1 is the limit)' : 'κ₋/κ₊ = D − 1'], [k.om.toFixed(3) + ' / ' + k.op.toFixed(3), 'Ω₋ / Ω₊, the horizons\' spin rates']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('k3-cap').textContent = K3D - 2 < 1e-9 ? 'D = 2 exactly: M = a = ½, the two horizons coincide at r = ½, κ± = 0: the extremal hole (the intake theorems are stated for D > 2; this is their limit)' : K3D < 2.4 ? `D = ${K3D.toFixed(2)}: the outer horizon has come down almost onto the inner one (extremal), r₊ − r₋ = ${(k.rp - k.rm).toFixed(3)}` : `D = ${K3D.toFixed(2)}: r₋ = ½, M = ${k.M.toFixed(2)}, r₊ = ${k.rp.toFixed(2)}; embedded as oblate spheroids, x² + y² = (r² + a²)sin²θ, z = r cos θ`;
  $('k3b-cap').textContent = `rung D = ${K3D.toFixed(2)}: ${ZZ.filter(gm => gm <= 50).length} zeros of ζ (γ < 50), each on ½ and on (D − 1)/2 = ${k.rp.toFixed(2)}` + (K3B > 0.5025 ? `; the off-line zero pierces the corner sheet at D = 4β = ${(4 * K3B).toFixed(2)}` : ''); }
function renderK3U(){
  const k = kerrOf(K3D), box = $('c-k3u'), W = Math.max(280, Math.min(box.clientWidth, 520)), H = W, m = {l: 40, r: 14, t: 14, b: 34}, R = 16.5;
  const f = frame(W, H, m, [0, R], [0, R], {xt: [0, 4, 8, 12, 16], yt: [0, 4, 8, 12, 16], xlab: 'e (= r₊)'});
  const sx = f.sx, sy = f.sy;
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><rect x="${sx(0)}" y="${sy(R)}" width="${sx(R) - sx(0)}" height="${sy(0) - sy(R)}" style="fill:var(--c1);fill-opacity:.05"/>` + f.s;
  s += `<text x="${m.l + 4}" y="${m.t + 10}" class="lbl muted" style="font-size:10.5px">f (= r₋)</text>`;
  const hyp = (c, st) => { const pts = []; for (let i = 0; i <= 120; i++){ const e = c / R + (R - c / R) * Math.pow(i / 120, 2.2); const ff = c / e; if (ff <= R) pts.push([e, ff]); } return `<path d="${path(pts, sx, sy)}" style="${st}"/>`; };
  for (const D of [4, 8, 16, 24, 32]) s += hyp((D - 1) / 4, 'fill:none;stroke:var(--muted);stroke-width:.9;opacity:.45');
  s += hyp(k.a * k.a, 'fill:none;stroke:var(--c1);stroke-width:1.8');
  s += `<line x1="${sx(0)}" y1="${sy(0)}" x2="${sx(R)}" y2="${sy(R)}" style="stroke:var(--ink);stroke-dasharray:5 4;stroke-width:1.4"/><text x="${sx(13.2)}" y="${sy(13.2) - 8}" text-anchor="end" class="lbl halo" style="font-size:11px">photon line e = f</text>`;
  s += `<line x1="${sx(0.5)}" y1="${sy(0.5)}" x2="${sx(R)}" y2="${sy(0.5)}" style="stroke:var(--c1);stroke-width:1;opacity:.5"/><line x1="${sx(0.5)}" y1="${sy(0.5)}" x2="${sx(0.5)}" y2="${sy(R)}" style="stroke:var(--c1);stroke-width:1;opacity:.35;stroke-dasharray:3 3"/>`;
  s += `<line x1="${sx(k.rp)}" y1="${sy(k.rm)}" x2="${sx(k.rm)}" y2="${sy(k.rp)}" style="stroke:var(--c2);stroke-width:1.6"/>`;
  for (const D of [4, 8, 16, 24, 32]){ const rp = (D - 1) / 2; s += `<circle cx="${sx(rp)}" cy="${sy(0.5)}" r="3.5" style="fill:var(--c1);opacity:.55" data-tip="${esc(`${latName(D)}: x = (${rp}, ½), a² = ${(D - 1) / 4}, M = ${D / 4}`)}"/><text x="${sx(rp)}" y="${sy(0.5) + 15}" text-anchor="middle" class="lbl muted" style="font-size:10px">${latName(D).split(',')[0]}</text>`; }
  s += `<circle cx="${sx(k.M)}" cy="${sy(k.M)}" r="5" style="fill:var(--c2);stroke:var(--panel);stroke-width:1.5" data-tip="${esc(`(M, M) = (${k.M.toFixed(3)}, ${k.M.toFixed(3)}): the midpoint of the flip, on the photon line; the mass line e + f = 2M is tangent there to the hyperbola ef = M²`)}"/>`;
  const ue = (1 - K3U) * k.rp + K3U * k.rm, uf = (1 - K3U) * k.rm + K3U * k.rp;   // the rung, K3U of the way along its flip
  s += `<circle cx="${sx(uf)}" cy="${sy(ue)}" r="5.5" style="fill:var(--panel);stroke:var(--c1);stroke-width:2" data-tip="${esc(`the flip of the rung: (r₋, r₊) = (½, ${k.rp.toFixed(3)}), the reflection of U in the photon line`)}"/>`;
  s += `<circle cx="${sx(ue)}" cy="${sy(uf)}" r="6" style="fill:var(--c1);stroke:var(--panel);stroke-width:1.5" data-tip="${esc(`rung D = ${K3D.toFixed(2)}: x = (r₊, r₋) = (${k.rp.toFixed(3)}, ½)<br>U(x, x) = 2a² = ${(2 * k.a * k.a).toFixed(3)}, U(H, x) = 2M = ${(2 * k.M).toFixed(3)}<br>Hodge: U(x,x)·U(H,H) = ${(4 * k.a * k.a).toFixed(3)} ≤ U(H,x)² = ${(4 * k.M * k.M).toFixed(3)}`)}"/>`;
  box.innerHTML = s + '</svg>';
  // the hyperbolic line
  const b2 = $('c-k3y'), W2 = Math.max(280, b2.clientWidth), H2 = 120, m2 = {l: 18, r: 18, t: 30, b: 34}, Y = 2.3, X = y => m2.l + (y + Y) / (2 * Y) * (W2 - m2.l - m2.r), y0 = H2 - m2.b;
  let t = `<svg viewBox="0 0 ${W2} ${H2}"><line x1="${X(-Y)}" x2="${X(Y)}" y1="${y0}" y2="${y0}" style="stroke:var(--ink);stroke-width:1.4"/>`;
  t += `<path d="M${X(Y) + 10},${y0} l-9,-5 v10 z" style="fill:var(--ink)"/><path d="M${X(-Y) - 10},${y0} l9,-5 v10 z" style="fill:var(--ink)"/>`;
  t += `<text x="${X(Y)}" y="${y0 + 22}" text-anchor="end" class="lbl muted" style="font-size:10.5px">cusp f = 0 →</text><text x="${X(-Y)}" y="${y0 + 22}" class="lbl muted" style="font-size:10.5px">← cusp e = 0</text>`;
  t += `<circle cx="${X(0)}" cy="${y0}" r="5" style="fill:var(--ink)"/><text x="${X(0)}" y="${y0 + 22}" text-anchor="middle" class="lbl halo" style="font-size:11px">photon H, D = 2</text>`;
  [4, 8, 16, 24, 32].forEach((D, i) => { const y = Math.log(D - 1) / 2; t += `<circle cx="${X(y)}" cy="${y0}" r="3.6" style="fill:var(--c1);opacity:.6" data-tip="${esc(`${latName(D)}: y = ½ log ${D - 1} = ${y.toFixed(4)}`)}"/><circle cx="${X(-y)}" cy="${y0}" r="3.2" style="fill:var(--panel);stroke:var(--c1);opacity:.6"/>`;
    t += `<text x="${X(y)}" y="${y0 - 10 - (i % 2) * 12}" text-anchor="middle" class="lbl muted" style="font-size:10px">${latName(D).split(',')[0]}</text>`; });
  const yD = Math.log(k.rp / k.rm) / 2, yU = Math.log(ue / uf) / 2; t += `<circle cx="${X(yU)}" cy="${y0}" r="6" style="fill:var(--c1);stroke:var(--panel);stroke-width:1.5"/><circle cx="${X(-yU)}" cy="${y0}" r="5.5" style="fill:var(--panel);stroke:var(--c1);stroke-width:2"/>`;
  t += `<text x="${m2.l}" y="${14}" class="lbl halo" style="font-size:11.5px;font-weight:650">D = ${K3D.toFixed(2)}: y = ½ log(D − 1) = ${yD.toFixed(4)}, cosh y = M/a = ${(k.M / k.a).toFixed(4)}</text>`;
  b2.innerHTML = t + '</svg>'; }
function renderK3Facts(){
  const im = n => `<span class="mono" style="font-size:11.5px">${n}</span> <span class="badge b-missing">intake</span>`;
  $('k3-facts').innerHTML = `<div>${ref('RH.FoldOrbits.rungM_copy_zero')}: if ζ(ρ) = 0, rung D vanishes at ρ and at ρ + ((D − 1)/2 − ½): every zero rides the moving axis.
      ${ref('RH.FoldOrbits.re_rungRefl')}: the mirror w ↦ D/2 − w; ${ref('RH.FoldOrbits.rungRefl_fixed_iff')}: it fixes exactly the line Re w = D/4; ${ref('RH.FoldOrbits.threeAxes_merge_iff')}: the lines meet only at D = 2.</div>
    <div>In <span class="mono">intake/raw/plans_2026-11-07/kerr_complex_time</span> (compiled, standard axioms, not yet in the DAG): ${im('foldKerr_horizons')} with M = D/4, a = √(D − 1)/2 the horizons are r₊ = (D − 1)/2 and r₋ = ½;
      ${im('foldKerr_reflect')} the flip swaps them; ${im('foldKerr_corner')} both ergosurfaces reach r = M at the touching angle, the line the mirror fixes; ${im('foldKerr_kappa')} and ${im('foldKerr_ratio')} the surface gravities;
      ${im('foldKerr_lattice_rungs')} the gaps 3, 7, 11, 15; ${im('rh_iff_corner')} RH holds exactly when no rung with 2 &lt; D ≤ 4 has a zero on its corner line (the sealed ${ref('RH.FoldOrbits.rh_iff_no_badRung')} in Kerr words).</div>`;
  $('k3u-facts').innerHTML = `<div>${ref('RH.E8Hodge.lattice_hodge_index')} gives B(x, x)·B(H, H) ≤ B(x, H)² for B = U ⊕ E8(−1) and H = e + f. For x = (r₊, r₋) in U this is 2a²·2 ≤ (2M)²: Kerr's bound a ≤ M,
      with equality only on the photon line, the extremal hole at D = 2. On U alone it is (r₊ − r₋)² ≥ 0; the Hodge index says the same inequality holds with all of E8 added.</div>
    <div>The flip r ↦ 2M − r is e ↔ f, the reflection of U in the photon line; it keeps U(x, x) and U(H, x), and its midpoint (M, M) is the corner. The distance from the photon along U's
      hyperbolic line is y with cosh y = U(H, x)/√(U(H,H)U(x,x)) = M/a: ${im('ergo_touch')} a·cosh(½ log(r₊/r₋)) = M, the angle where the ergosurfaces touch, and ${im('foldKerr_touch')} y = ½ log(D − 1).
      As D grows the rungs pack toward the cusp, slowly, like a logarithm: E8 at 0.97, D16⁺ at 1.35, Leech at 1.57, BW32 at 1.72.</div>`;
  $('k3-note').innerHTML = `What the motion shows: the inner horizon never moves, r₋ = ½ at every D, and every zero of ζ sits on it. The outer horizon moves out with the dimension, and the same
    zeros move out with it (${ref('RH.FoldOrbits.rungM_copy_zero')}): that is the copy ζ(w − (D/2 − 1)) the lattice spectra carry. In between, at r = M = D/4, is the corner, empty for E8 and D16⁺, holding
    Δ's zeros for Leech and ΔE₄'s for dimension 32. Run D down to 2 and the outer horizon falls back onto the inner one, κ₋ = (D − 2)/D → 0: the extremal hole, the collapse. An off-line zero
    would show up as threads crossing the corner sheet just above that collapse, at D = 4β; RH is that they never do. The 3D pictures embed Kerr in Kerr–Schild form and draw the fan with γ < 50;
    the spin rates Ω± = a/(r±² + a²) set how fast each horizon's lines turn.
    <b>Flip r ↦ 2M − r</b> runs the involution on all three pictures at once: on the hole the two horizons trade places through the corner sphere r = M, which never moves; the outer and inner ergosurfaces
    trade places (the intake's <span class="mono">ergo_mirror</span>); and the ring singularity at r = 0 goes out to r = 2M, the outer ergosurface's equator. In the fan the inner and outer sheets trade places through the corner
    sheet, carrying ζ's threads, and the floor's trivial-zero lines swing to their mirrors. In the U plane the rung slides along its mass line, crosses the photon line at (M, M) halfway, and lands on its
    reflection; on the hyperbolic line it passes through the photon at the halfway point.`; }
function k3Loop(now){ if (!document.hidden){ drawK3A(now); } requestAnimationFrame(k3Loop); }
$('k3d').addEventListener('input', e => { cancelAnimationFrame(K3PLAY); K3D = +e.target.value; renderK3(); drawK3B(); });
const k3StopLoop = () => { if (K3FLON){ K3FLON = false; $('k3floop').textContent = 'Keep flipping'; $('k3floop').classList.remove('on'); } cancelAnimationFrame(K3FL); };
$('k3flip').addEventListener('click', () => { k3StopLoop(); const from = K3U > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 2200); if (now - last > 30 || a === 1){ last = now; K3U = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * a)); drawK3B(); renderK3U(); } if (a < 1) K3FL = requestAnimationFrame(step); };
  K3FL = requestAnimationFrame(step); });
$('k3floop').addEventListener('click', () => { const on = !K3FLON; k3StopLoop(); if (!on) return; K3FLON = true; $('k3floop').textContent = 'Stop flipping'; $('k3floop').classList.add('on');
  const t0 = performance.now() - Math.acos(1 - 2 * K3U) / Math.PI * 2200; let last = 0;
  const step = now => { if (now - last > 30){ last = now; K3U = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 2200); drawK3B(); renderK3U(); } if (K3FLON) K3FL = requestAnimationFrame(step); };
  K3FL = requestAnimationFrame(step); });
$('k3b').addEventListener('input', e => { K3B = +e.target.value; renderK3(); drawK3B(); });
$('k3scale').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { K3SCALE = b.dataset.s; $('k3scale').querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)); }));
$('k3play').addEventListener('click', () => { cancelAnimationFrame(K3PLAY); const t0 = performance.now(), D0 = 2; K3SCALE = 'fixed'; $('k3scale').querySelectorAll('button').forEach(x => x.classList.toggle('on', x.dataset.s === 'fixed'));
  const step = now => { const u = Math.min(1, (now - t0) / 12000), e = 0.5 - 0.5 * Math.cos(Math.PI * u); K3D = D0 + (32 - D0) * e; $('k3d').value = K3D; renderK3(); drawK3B(); if (u < 1) K3PLAY = requestAnimationFrame(step); };
  K3PLAY = requestAnimationFrame(step); });
for (const [wid, view, redraw] of [['w-k3a', K3A, null], ['w-k3b', K3F, () => drawK3B()]]){ const wrap = $(wid); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: view.yaw, pitch: view.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; view.yaw = drag.yaw + (e.clientX - drag.x) * 0.01; view.pitch = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); if (redraw) redraw(); });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }

// ---------- section 2: Hodge index ----------
function renderHodge(){
  $('hod-facts').innerHTML = `<div>${ref('RH.E8Hodge.lattice_photonFree')}: for A₀ = (−U) ⊕ E₈ and H = e + f, ⟨A₀H, H⟩ = −2, and ⟨A₀H, w⟩ = 0 ⟹ wᵀA₀w ≥ 0: photon-free positive.</div>
    <div>${ref('RH.E8Hodge.photonFree_iff_hodgeHyp')}: for any A₀, photon-free positivity is the Hodge hypothesis for (−A₀, x₀).</div>
    <div>${ref('RH.E8Hodge.lattice_hodge_index')} and ${ref('RH.E8Hodge.lattice_signature_1_9')}: B = −A₀ = U ⊕ E8(−1) has signature (1, 9): negative on H<sup>⊥</sup>, at most one positive direction.</div>
    <div>${ref('RH.E8Hodge.shioda_e8')}: orthogonal to U is exactly the E8 summand, where the height −B is the Cartan form wᵀE₈w, positive definite;
      ${ref('RH.E8Hodge.e8_height_two_card')}: 240 classes of height 2; ${ref('RH.E8Hodge.e8_unimodular')}: det E₈ = 1.</div>
    <div>The same Weil form read as a sphere-packing bound (the Cohn–Elkies linear program, E8's packing in dimension 8) is in <span class="mono">RH.Hammer.WeilCohnElkies</span>, ${D.wce} statements.</div>`;
  // the matrix
  const b1 = $('c-a0'), W = Math.max(220, Math.min(b1.clientWidth, 380)), lab = ['e', 'f', 'α₁', 'α₂', 'α₃', 'α₄', 'α₅', 'α₆', 'α₇', 'α₈'], o = 26, cs = (W - o - 4) / 10;
  const neg = css('--div-neg'), pos = css('--div-pos');
  let s = `<svg viewBox="0 0 ${W} ${W}" style="max-width:${W}px;margin:0 auto">`;
  lab.forEach((l, i) => { s += `<text x="${o + (i + 0.5) * cs}" y="${o - 8}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">${l}</text><text x="${o - 5}" y="${o + (i + 0.5) * cs + 4}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${l}</text>`; });
  D.A0.forEach((row, i) => row.forEach((v, j) => { const fill = v > 0 ? pos : v < 0 ? neg : 'transparent', op = v > 0 ? 0.25 + 0.3 * v / 2 : v < 0 ? 0.45 : 0;
    s += `<rect x="${o + j * cs + 1}" y="${o + i * cs + 1}" width="${cs - 2}" height="${cs - 2}" rx="3" style="fill:${fill};fill-opacity:${op};stroke:var(--line)" data-tip="A₀(${lab[i]}, ${lab[j]}) = ${sup(v)}"/>`;
    if (v) s += `<text x="${o + (j + 0.5) * cs}" y="${o + (i + 0.5) * cs + 4}" text-anchor="middle" class="lbl" style="font-size:${Math.min(12, cs * 0.45)}px;font-weight:600">${sup(v)}</text>`; }));
  s += `<rect x="${o}" y="${o}" width="${2 * cs}" height="${2 * cs}" style="fill:none;stroke:var(--ink);stroke-width:1.5"/><rect x="${o + 2 * cs}" y="${o + 2 * cs}" width="${8 * cs}" height="${8 * cs}" style="fill:none;stroke:var(--ink);stroke-width:1.5"/>`;
  b1.innerHTML = s + '</svg>';
  // Dynkin diagram from the Cartan matrix: the longest path on a line, the rest above
  const C = D.E8, n = 8, adj = [...Array(n)].map((_, i) => [...Array(n).keys()].filter(j => j !== i && C[i][j] === -1));
  const far = (a) => { const dist = Array(n).fill(-1), par = Array(n).fill(-1); dist[a] = 0; const q = [a]; while (q.length){ const u = q.shift(); for (const v of adj[u]) if (dist[v] < 0){ dist[v] = dist[u] + 1; par[v] = u; q.push(v); } } let b = 0; for (let i = 0; i < n; i++) if (dist[i] > dist[b]) b = i; return {b, par}; };
  const A = far(0).b, {b: Bn, par} = far(A), chain = []; for (let v = Bn; v >= 0; v = par[v]) chain.push(v);
  const pos2 = {}; chain.forEach((v, i) => pos2[v] = [i, 0]); for (let i = 0; i < n; i++) if (!(i in pos2)){ const nb = adj[i].find(j => j in pos2); pos2[i] = [pos2[nb][0], 1]; }
  const b2 = $('c-dyn'), W2 = Math.max(220, Math.min(b2.clientWidth, 380)), H2 = 88, gx = (W2 - 40) / (chain.length - 1);
  const P2 = i => [20 + pos2[i][0] * gx, 62 - pos2[i][1] * 34];
  let d = `<svg viewBox="0 0 ${W2} ${H2}" style="max-width:${W2}px;margin:0 auto">`;
  for (let i = 0; i < n; i++) for (const j of adj[i]) if (j > i){ const [x1, y1] = P2(i), [x2, y2] = P2(j); d += `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" style="stroke:var(--ink);stroke-width:1.6"/>`; }
  for (let i = 0; i < n; i++){ const [x, y] = P2(i); d += `<circle cx="${x}" cy="${y}" r="6" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.8"/><text x="${x}" y="${pos2[i][1] ? y - 10 : y + 19}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">α${'₀₁₂₃₄₅₆₇₈₉'[i + 1]}</text>`; }
  b2.innerHTML = d + '</svg>';
  // the spectrum
  const b3 = $('c-eig'), W3 = Math.max(220, Math.min(b3.clientWidth, 380)), H3 = 150, m = {l: 30, r: 6, t: 8, b: 24};
  const f = frame(W3, H3, m, [-0.5, 9.5], [-1.4, 4.2], {xt: [], yt: [-1, 0, 1, 2, 3, 4]});
  let e = `<svg viewBox="0 0 ${W3} ${H3}">` + f.s; const bw = (W3 - m.l - m.r) / 10 - 4;
  const e8e = D.exps.map(mm => [mm, 2 - 2 * Math.cos(mm * Math.PI / 30)]);
  D.eig.forEach((v, i) => { const X = f.sx(i) - bw / 2, y0 = f.sy(0), y1 = f.sy(v), from = e8e.find(([mm, x]) => Math.abs(x - v) < 1e-8);
    const lbl = v < 0 ? 'the photon direction of −U: eigenvalue −1' : Math.abs(v - 1) < 1e-8 && !from ? 'the other eigenvalue of −U: +1' : `E₈: 2 − 2cos(${from[0]}π/30), exponent ${from[0]}`;
    e += `<rect x="${X}" y="${Math.min(y0, y1)}" width="${bw}" height="${Math.abs(y1 - y0)}" rx="2" style="fill:${v < 0 ? 'var(--div-neg)' : 'var(--div-pos)'}" data-tip="${esc(`${v.toFixed(6)}<br>${lbl}`)}"/>`; });
  e += `<text x="${f.sx(0) + bw / 2 + 4}" y="${f.sy(-1) + 4}" class="lbl" style="font-size:10.5px">photon</text>`;
  b3.innerHTML = e + '</svg>';
  // the U plane
  const b4 = $('c-u'), W4 = Math.max(220, Math.min(b4.clientWidth, 380)), c = W4 / 2, R = W4 / 2 - 22, sc = R / 1.6;
  const X = v => c + sc * v, Y = v => c - sc * v;
  let u = `<svg viewBox="0 0 ${W4} ${W4}" style="max-width:${W4}px;margin:0 auto">`;
  u += `<rect x="${X(0)}" y="${Y(1.6)}" width="${sc * 1.6}" height="${sc * 1.6}" style="fill:var(--div-neg);fill-opacity:.16"/><rect x="${X(-1.6)}" y="${Y(0)}" width="${sc * 1.6}" height="${sc * 1.6}" style="fill:var(--div-neg);fill-opacity:.16"/>`;
  u += `<rect x="${X(-1.6)}" y="${Y(1.6)}" width="${sc * 1.6}" height="${sc * 1.6}" style="fill:var(--div-pos);fill-opacity:.16"/><rect x="${X(0)}" y="${Y(0)}" width="${sc * 1.6}" height="${sc * 1.6}" style="fill:var(--div-pos);fill-opacity:.16"/>`;
  for (const k of [-1, 1]){ const pts = []; for (let i = 1; i <= 60; i++){ const e1 = 0.32 + i * (1.6 - 0.32) / 60; pts.push([e1, k / e1 * 0.5]); }
    for (const sgn of [1, -1]) u += `<path d="${pts.map((p, i) => (i ? 'L' : 'M') + X(sgn * p[0]).toFixed(1) + ',' + Y(sgn * p[1]).toFixed(1)).join('')}" style="fill:none;stroke:var(--muted);stroke-width:.9;opacity:.6"/>`; }
  u += `<line x1="${X(-1.6)}" x2="${X(1.6)}" y1="${Y(0)}" y2="${Y(0)}" style="stroke:var(--muted)"/><line x1="${X(0)}" x2="${X(0)}" y1="${Y(-1.6)}" y2="${Y(1.6)}" style="stroke:var(--muted)"/>`;
  u += `<text x="${X(1.6)}" y="${Y(0) - 5}" text-anchor="end" class="lbl muted" style="font-size:10.5px">e</text><text x="${X(0) + 5}" y="${Y(1.6) + 10}" class="lbl muted" style="font-size:10.5px">f</text>`;
  u += `<line x1="${X(-1.45)}" y1="${Y(1.45)}" x2="${X(1.45)}" y2="${Y(-1.45)}" style="stroke:var(--div-pos);stroke-width:2.4"/><text x="${X(-1.6)}" y="${Y(-1.6) + 14}" class="lbl halo" style="font-size:11px;font-weight:650">blue line e + f = 0: photon-free, A₀ = 2a² ≥ 0</text>`;
  u += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(1)}" y2="${Y(1)}" style="stroke:var(--ink);stroke-width:2.2" marker-end="url(#uah)"/><defs><marker id="uah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L10,5 L0,9 z" style="fill:var(--ink)"/></marker></defs>`;
  u += `<text x="${X(1) - 2}" y="${Y(1) - 12}" text-anchor="end" class="lbl halo" style="font-weight:650">H = e + f, A₀(H, H) = −2</text>`;
  u += `<text x="${X(0.8)}" y="${Y(-1.2)}" text-anchor="middle" class="lbl muted halo" style="font-size:10.5px">A₀ = −2ef &gt; 0</text><text x="${X(0.8)}" y="${Y(0.35)}" text-anchor="middle" class="lbl muted halo" style="font-size:10.5px">−2ef &lt; 0</text>`;
  b4.innerHTML = u + '</svg>';
  $('hod-note').innerHTML = `The ten eigenvalues: −1 and +1 from −U, and the eight eigenvalues of the E8 Cartan matrix, 2 − 2cos(mπ/30) for the exponents
    m = ${D.exps.join(', ')}, the numbers below 30 prime to it. The 30 is the Coxeter number, the same 30-fold turn as the root picture above. Only the photon is
    negative: everything orthogonal to it, the photon-free line in U and all of E8, is non-negative. On the Weil side the live step ${ref('RH.Stitch.TransferStep.widen_core')}
    asks for that same shape for the real Weil form; this lattice has it.`; }

// ---------- section 3: Wick ----------
const contK = t => digammaRe(0.5, t) - Math.log(TAU), flipK = t => (Math.PI / 2) / Math.cosh(Math.PI * t);
const kEven = t => digammaRe(0.25, t / 2) - LNPI, kOdd = t => digammaRe(0.75, t / 2) - LNPI;
function renderWick(){
  $('wick-facts').innerHTML = `<div>${ref('RH.HornWick.Wick.sector_even')}: sectorKernel 1 = contKernel − flip is the archimedean kernel k; ${ref('RH.HornWick.Wick.sector_odd')}: sectorKernel −1 = contKernel + flip is the odd kernel.
      ${ref('RH.HornWick.Wick.sector_cancel')}: their sum is 2 · contKernel; ${ref('RH.HornWick.Wick.sector_diff')}: their difference is 2 · flip.</div>
    <div>${ref('RH.HornWick.Wick.weilForm_wick')}: W = (2M₀² + (1/π)∫ĝ² contKernel − 2 · primes) − (1/π)∫ĝ² flip; ${ref('RH.HornWick.Wick.flipForm_nonneg')}: the flip term is ≥ 0;
      ${ref('RH.HornWick.Wick.weilForm_le_cont')}: so W is at most the contKernel form.</div>
    <div>${ref('RH.HornWick.Wick.cosh_pole')}: cosh(π · i/2) = 0, the pole of the flip kernel at τ = i/2; ${ref('RH.HornWick.Wick.flipKernel_eq_ell2')}: flip = 2π · ellipticKernel 2.</div>`;
  const b1 = $('c-kern'), W = Math.max(280, b1.clientWidth), H = 250, m = {l: 40, r: 12, t: 12, b: 30}, T = 10;
  const pts = F => { const o = []; for (let i = 0; i <= 400; i++){ const t = T * i / 400; o.push([t, F(t)]); } return o; };
  const f = frame(W, H, m, [0, T], [-6.4, 1.4], {xlab: 'τ'});
  const up = pts(kOdd), lo = pts(kEven);
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s + `<path d="${path(up, f.sx, f.sy)}L${lo.slice().reverse().map(p => f.sx(p[0]).toFixed(1) + ',' + f.sy(p[1]).toFixed(1)).join('L')}Z" style="fill:var(--band)"/>`;
  s += `<path d="${path(pts(contK), f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.5;stroke-dasharray:5 4"/>`;
  s += `<path d="${path(lo, f.sx, f.sy)}" style="fill:none;stroke:var(--c1);stroke-width:2"/><path d="${path(up, f.sx, f.sy)}" style="fill:none;stroke:var(--c2);stroke-width:2"/>`;
  s += `<text x="${f.sx(0) + 6}" y="${f.sy(kEven(0)) + 14}" class="lbl halo">k(0) = ${kEven(0).toFixed(3)}</text><text x="${f.sx(0) + 6}" y="${f.sy(kOdd(0)) - 6}" class="lbl halo">odd: ${kOdd(0).toFixed(3)}</text>`;
  b1.innerHTML = s + '</svg>';
  crosshair(b1, W, m, [0, T], t => `τ = ${t.toFixed(2)}<br>k (even) = ${kEven(t).toFixed(4)}<br>odd = ${kOdd(t).toFixed(4)}<br>contKernel = ${contK(t).toFixed(4)}<br>flip = ${flipK(t).toExponential(3)}`);
  const b2 = $('c-flip'), m2 = {l: 40, r: 12, t: 12, b: 30}, YM = 12, f2 = frame(W, H, m2, [0, 0.5], [0, YM], {xlab: 'u'});
  const re = [], im = []; for (let i = 0; i <= 300; i++){ const u = 0.5 * i / 300; re.push([u, flipK(u)]); const v = (Math.PI / 2) / Math.cos(Math.PI * u); if (v <= YM) im.push([u, v]); }
  let t2 = `<svg viewBox="0 0 ${W} ${H}">` + f2.s + `<line x1="${f2.sx(0.5)}" x2="${f2.sx(0.5)}" y1="${m2.t}" y2="${H - m2.b}" style="stroke:var(--div-neg);stroke-dasharray:3 3"/>`;
  t2 += `<path d="${path(re, f2.sx, f2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/><path d="${path(im, f2.sx, f2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2;stroke-dasharray:6 4"/>`;
  t2 += `<text x="${f2.sx(0.01)}" y="${f2.sy(flipK(0)) - 8}" class="lbl halo">real τ = u: (π/2)/cosh(πu)</text>`;
  const iu = im[im.length - 1]; t2 += `<text x="${f2.sx(iu[0]) - 8}" y="${f2.sy(iu[1]) + 4}" text-anchor="end" class="lbl halo">imaginary τ = iu: (π/2)/cos(πu)</text>`;
  t2 += `<text x="${f2.sx(0.5) - 4}" y="${H - m2.b - 8}" text-anchor="end" class="lbl halo" style="font-size:11px">u = ½: τ = i/2, s = 0</text>`;
  b2.innerHTML = t2 + '</svg>';
  crosshair(b2, W, m2, [0, 0.5], u => `u = ${u.toFixed(3)}<br>flip(u) = ${flipK(u).toFixed(4)}<br>flip(iu) = ${((Math.PI / 2) / Math.cos(Math.PI * u)).toFixed(4)}`);
  $('wick-note').innerHTML = `The flip kernel is the only thing that separates the even kernel from the odd one, and it dies like e<sup>−πτ</sup>: by τ = 3 it is below 10<sup>−3</sup>.
    So the low frequencies, where k is negative (k(0) = ${kEven(0).toFixed(3)}, zero near τ = 6.29), are where the even and odd worlds differ. Its pole at τ = i/2 is
    s = ½ + iτ = 0, the point where the Weil form's photon M₀ = ĝ(i/2) lives.`; }

// ---------- section 4: walk angle ----------
let Q = 2, SG = 0.3, TQ = 0.9;
function renderWalk(){
  $('walk-facts').innerHTML = `<div>${ref('RH.WalkAngle.tree_on_line')}: on s = ½ + it, q<sup>s</sup> + q<sup>1−s</sup> = 2√q cos(t log q); ${ref('RH.WalkAngle.tree_im')}: off it the imaginary part is (q<sup>σ</sup> − q<sup>1−σ</sup>) sin(t log q).</div>
    <div>${ref('RH.WalkAngle.tree_real_iff')}: λ is real only on the line or where sin(t log q) = 0; ${ref('RH.WalkAngle.two_sqrt_le_tree')} and ${ref('RH.WalkAngle.tree_eq_two_sqrt_iff')}: for real s, λ ≥ 2√q with equality only at σ = ½.</div>
    <div>${ref('RH.WalkAngle.re_eq_half_of_real_of_lt')}: a real λ strictly inside the band forces Re s = ½; the only way off the line is a real eigenvalue outside the band.</div>
    <div>${ref('RH.WalkAngle.gap_eq_angle')}: if cos²θ = 1/(q + 1) then (√q − 1)² = 2(q + 1) sin²(θ − π/4); ${ref('RH.WalkAngle.magic_angle')}: for q = 2, tan(arccos(1/√3) − π/4) = (√2 − 1)²;
      ${ref('RH.WalkAngle.gap_three')}: for q = 3 the angle is π/3.</div>`;
  $('qseg').innerHTML = [2, 3, 5, 7].map(q => `<button type="button" class="${q === Q ? 'on' : ''}" data-q="${q}">${q}</button>`).join('');
  $('qseg').querySelectorAll('button').forEach(b => b.onclick = () => { Q = +b.dataset.q; renderWalk(); });
  $('sgv').textContent = SG.toFixed(3); $('tqv').textContent = TQ.toFixed(2);
  const box = $('c-ell'), W = Math.max(280, Math.min(box.clientWidth, 560)), H = Math.round(W * 0.8), cx = W / 2, cy = H / 2, A = Q + 1, sc = (W / 2 - 20) / (A * 1.05);
  const X = v => cx + sc * v, Y = v => cy - sc * v, ell = s => { const a = Math.pow(Q, s) + Math.pow(Q, 1 - s), b = Math.pow(Q, s) - Math.pow(Q, 1 - s); return [a, b]; };
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto"><line x1="10" x2="${W - 10}" y1="${cy}" y2="${cy}" style="stroke:var(--muted)"/><line x1="${cx}" x2="${cx}" y1="8" y2="${H - 8}" style="stroke:var(--muted);opacity:.5"/>`;
  for (const sg of [0, 0.1, 0.2, 0.3, 0.4]){ const [a, b] = ell(sg); s += `<ellipse cx="${cx}" cy="${cy}" rx="${sc * a}" ry="${sc * Math.abs(b)}" style="fill:none;stroke:var(--grid);stroke-width:1.2"/>`; }
  const [a, b] = ell(SG); s += `<ellipse cx="${cx}" cy="${cy}" rx="${sc * a}" ry="${Math.max(0.5, sc * Math.abs(b))}" style="fill:none;stroke:var(--ink);stroke-width:1.8"/>`;
  if (Math.abs(b) * sc > 6) for (let k = 0; k < 8; k++){ const ph = (k + 0.5) * Math.PI / 4, px = X(a * Math.cos(ph)), py = Y(b * Math.sin(ph)), tx = -a * Math.sin(ph) * sc, ty = -b * Math.cos(ph) * sc, L = Math.hypot(tx, ty) || 1, ux = tx / L, uy = ty / L;
    s += `<path d="M${(px + 7 * ux).toFixed(1)},${(py + 7 * uy).toFixed(1)} L${(px - 5 * ux - 4.5 * uy).toFixed(1)},${(py - 5 * uy + 4.5 * ux).toFixed(1)} L${(px - 5 * ux + 4.5 * uy).toFixed(1)},${(py - 5 * uy - 4.5 * ux).toFixed(1)} Z" style="fill:var(--ink)"/>`; }
  const f2 = 2 * Math.sqrt(Q); s += `<line x1="${X(-f2)}" x2="${X(f2)}" y1="${cy}" y2="${cy}" style="stroke:var(--ink);stroke-width:4;stroke-linecap:round"/>`;
  for (const sgn of [-1, 1]) s += `<circle cx="${X(sgn * f2)}" cy="${cy}" r="4" style="fill:var(--panel);stroke:var(--ink);stroke-width:2" data-tip="${esc(`${sgn < 0 ? '−' : ''}2√${Q} = ${(sgn * f2).toFixed(4)}: an end of the Ramanujan band and a focus of every ellipse`)}"/>`;
  s += `<rect x="${X(A) - 5}" y="${cy - 5}" width="10" height="10" transform="rotate(45 ${X(A)} ${cy})" style="fill:var(--ink)" data-tip="${esc(`q + 1 = ${A}: s = 0 or 1, the photon (the trivial eigenvalue, σ = 0 ellipse at t = 0)`)}"/>`;
  s += `<text x="${X(A)}" y="${cy + 20}" text-anchor="middle" class="lbl halo" style="font-weight:650">${A}</text><text x="${X(f2)}" y="${cy - 9}" text-anchor="middle" class="lbl muted halo" style="font-size:10.5px">2√${Q}</text><text x="${X(-f2)}" y="${cy - 9}" text-anchor="middle" class="lbl muted halo" style="font-size:10.5px">−2√${Q}</text>`;
  const lr = a * Math.cos(TQ), li = b * Math.sin(TQ), qa = Math.pow(Q, SG), qb = Math.pow(Q, 1 - SG), p1x = qa * Math.cos(TQ), p1y = qa * Math.sin(TQ);
  s += `<defs><marker id="mp" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M0,1 L10,5 L0,9 z" style="fill:var(--div-pos)"/></marker><marker id="mn" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M0,1 L10,5 L0,9 z" style="fill:var(--div-neg)"/></marker></defs>`;
  s += `<g data-tip="${esc(`q<sup>σ</sup>e<sup>+it log q</sup>: length ${qa.toFixed(3)}, turning counterclockwise as t grows`)}"><line x1="${cx}" y1="${cy}" x2="${X(p1x)}" y2="${Y(p1y)}" style="stroke:var(--div-pos);stroke-width:2.4" marker-end="url(#mp)"/></g>`;
  s += `<g data-tip="${esc(`q<sup>1−σ</sup>e<sup>−it log q</sup>: length ${qb.toFixed(3)}, turning clockwise as t grows`)}"><line x1="${X(p1x)}" y1="${Y(p1y)}" x2="${X(lr)}" y2="${Y(li)}" style="stroke:var(--div-neg);stroke-width:2.4" marker-end="url(#mn)"/></g>`;
  s += `<circle cx="${X(lr)}" cy="${Y(li)}" r="5" style="fill:var(--panel);stroke:var(--ink);stroke-width:2"/>`;
  const sense = Math.abs(SG - 0.5) < 0.0026 ? 'σ = ½: the two spins are equal, λ stays on the band, a standing wave' : SG > 0.5 ? 'σ > ½: the counterclockwise spin is longer, so λ turns counterclockwise' : 'σ < ½: the clockwise spin is longer, so λ turns clockwise';
  s += `<text x="12" y="${H - 10}" class="lbl halo" style="font-size:11.5px">${sense}</text>`;
  s += `<text x="12" y="20" class="lbl halo" style="font-weight:650">λ = ${sup(lr.toFixed(3))} ${li < 0 ? '−' : '+'} ${Math.abs(li).toFixed(3)}i</text>`;
  box.innerHTML = s + '</svg>';
  $('ell-cap').textContent = `q = ${Q}: λ = q^σ e^(it log q) + q^(1−σ) e^(−it log q); semi-axes ${a.toFixed(3)} and ${Math.abs(b).toFixed(3)}, foci ±2√q = ±${f2.toFixed(3)}; faint: σ = 0, 0.1, 0.2, 0.3, 0.4`;
  // the angle chart
  const b2 = $('c-ang'), W2 = Math.max(280, Math.min(b2.clientWidth, 520)), H2 = Math.round(W2 * 0.78), ox = 34, oy = H2 - 30, R = Math.min(W2 - ox - 30, oy - 20);
  const ang = q => Math.acos(1 / Math.sqrt(q + 1)), P2 = (th, r) => [ox + r * Math.cos(th), oy - r * Math.sin(th)];
  let g = `<svg viewBox="0 0 ${W2} ${H2}" style="max-width:${W2}px;margin:0 auto"><path d="M${ox},${oy} L${ox + R},${oy} A${R},${R} 0 0 0 ${ox},${oy - R} Z" style="fill:var(--soft);stroke:var(--line)"/>`;
  const thQ = ang(Q), [ax, ay] = P2(Math.PI / 4, R * 0.42), [bx, by] = P2(thQ, R * 0.42);
  g += `<path d="M${ox},${oy} L${ax},${ay} A${R * 0.42},${R * 0.42} 0 0 0 ${bx},${by} Z" style="fill:var(--c1);fill-opacity:.22"/>`;
  for (const q of [1, 2, 3, 4, 5, 7, 11]){ const th = ang(q), [x, y] = P2(th, R), on = q === Q, lab = q === 1 ? 'q = 1: π/4, balance' : q === 2 ? 'q = 2: the magic angle' : q === 3 ? 'q = 3: π/3' : `q = ${q}`;
    g += `<g data-tip="${esc(`q = ${q}: θ = arccos(1/√${q + 1}) = ${(th * 180 / Math.PI).toFixed(4)}°<br>gap (√q − 1)² = ${((Math.sqrt(q) - 1) ** 2).toFixed(5)} = 2(q + 1) sin²(θ − π/4)`)}"><line x1="${ox}" y1="${oy}" x2="${x}" y2="${y}" style="stroke:${on ? 'var(--c1)' : q === 1 ? 'var(--ink)' : 'var(--muted)'};stroke-width:${on || q === 1 ? 2.4 : 1.2};${q === 1 ? 'stroke-dasharray:5 4' : ''}"/>
      <circle cx="${x}" cy="${y}" r="8" fill="transparent"/></g>`;
    if (q <= 3 || on){ const [tx, ty] = P2(th, R + 8); g += `<text x="${tx}" y="${ty}" class="lbl halo" style="font-size:11px;font-weight:${on ? 700 : 500}">${lab}</text>`; } }
  g += `<text x="${ox + R}" y="${oy + 16}" text-anchor="end" class="lbl muted" style="font-size:10.5px">θ = 0</text><text x="${ox - 4}" y="${oy - R}" text-anchor="end" class="lbl muted" style="font-size:10.5px">π/2</text></svg>`;
  b2.innerHTML = g;
  const gap = (Math.sqrt(Q) - 1) ** 2;
  $('walk-note').innerHTML = `q = ${Q}: walk angle θ = ${(thQ * 180 / Math.PI).toFixed(4)}°, ${((thQ - Math.PI / 4) * 180 / Math.PI).toFixed(4)}° past the balance angle; gap (√q − 1)² = ${gap.toFixed(5)}${Q === 2 ? '; θ is the magic angle arccos(1/√3), the angle between a cube\'s diagonal and its edge, and tan(θ − π/4) = (√2 − 1)²' : Q === 3 ? '; θ = π/3 exactly' : ''}.
    The two arrows are the two opposite spins q<sup>σ</sup>e<sup>+it log q</sup> and q<sup>1−σ</sup>e<sup>−it log q</sup>: their sum is λ, and
    its imaginary part is (q<sup>σ</sup> − q<sup>1−σ</sup>) sin(t log q) (${ref('RH.WalkAngle.tree_im')}). σ and 1 − σ give the same ellipse run in opposite senses; at σ = ½ the
    spins have equal length and the ellipse closes to the band. For q = 2 these are the 3-regular Brandt graphs of the cusp page: their cusp eigenvalues lie on the band [−2√2, 2√2] (σ = ½) and the photon 3 = q + 1 is the σ = 0 ellipse at t = 0.`; }
$('sg').addEventListener('input', e => { SG = +e.target.value; renderWalk(); });
$('tq').addEventListener('input', e => { TQ = +e.target.value; renderWalk(); });

// ---------- wiring ----------
// ---------- the E series as a stack, in 3D ----------
const ES3 = {yaw: 0.5, pitch: 0.5, spin: true, threads: true, drag: null, top: CH.length - 1, climb: 0, dirty: true, flow: false, fu: 0, floop: false, ft0: 0};
// the Weyl reflection in node 0's root: s(r) = r − ⟨α₀, r⟩α₀ (Cartan form); node 0 lies in every layer, so s permutes each layer's roots
const ES3MIR = (() => { const key = r => r.join(','), ix = {}; D.e8r.forEach((r, i) => { ix[key(r)] = i; });
  return D.e8r.map(r => { const c = D.E8[0].reduce((s, a, j) => s + a * r[j], 0), im = r.slice(); im[0] -= c; return ix[key(im)]; }); })();
const ES3COL = ['#e34948', '#f0a020', '#d4c22a', '#2a9d6f', '#2a78d6', '#7c5cd6', '#d55181', '#888', '#888'];
const ES3LAST = (() => { const last = new Array(240).fill(0); CH.forEach((c, k) => c.idx.forEach(i => { last[i] = Math.max(last[i], k); })); return last; })();
function drawEs3(){
  const wrap = $('w-es3'), W = Math.max(280, Math.min(wrap.clientWidth, 760)), H = Math.round(W * 0.85), dpr = window.devicePixelRatio || 1, cv = $('c-es3');
  if (cv.width !== Math.round(W * dpr) || cv.height !== Math.round(H * dpr)){ cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px'; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const n = CH.length, gap = 0.62, sc = Math.min(W, H) / 3.4, cy = Math.cos(ES3.yaw), sy = Math.sin(ES3.yaw), cp = Math.cos(ES3.pitch), sp = Math.sin(ES3.pitch);
  const P = (x, y, z) => { const x1 = x * cy + y * sy, y1 = -x * sy + y * cy, zz = z * cp + y1 * sp, d = -z * sp + y1 * cp; return [W / 2 + x1 * sc, H / 2 - zz * sc, d]; };
  const Z = k => (k - (n - 1) / 2) * gap, cs = getComputedStyle(document.documentElement), ink = cs.getPropertyValue('--ink').trim(), muted = cs.getPropertyValue('--muted').trim();
  const pos = CH.map(c => { const m = {}; c.idx.forEach((i, t) => { m[i] = c.xy[t]; }); return m; });
  const top = Math.min(ES3.top, n - 1), fe = 0.5 - 0.5 * Math.cos(Math.PI * ES3.fu);
  const at = (k, i) => { const a = pos[k][i]; if (fe === 0) return a; const b = pos[k][ES3MIR[i]]; return b ? [a[0] + (b[0] - a[0]) * fe, a[1] + (b[1] - a[1]) * fe] : a; };
  for (let k = 0; k <= top; k++){                                     // layer discs
    g.beginPath(); for (let j = 0; j <= 60; j++){ const f = 2 * Math.PI * j / 60, p = P(Math.cos(f) * 1.05, Math.sin(f) * 1.05, Z(k)); j ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); }
    g.strokeStyle = 'rgba(128,128,128,0.35)'; g.lineWidth = 1; g.stroke();
    const lp = P(-1.25, 0, Z(k)); g.fillStyle = k === top ? ink : muted; g.font = (k === top ? '600 ' : '') + '12px ' + getComputedStyle(document.body).fontFamily;
    g.fillText(`${CH[k].name} · ${CH[k].idx.length}`, lp[0] - 64, lp[1] + 4); }
  if (ES3.threads) for (let i = 0; i < 240; i++){                    // threads: one root through every layer that holds it
    const last = Math.min(ES3LAST[i], top); if (last < 1) continue; g.beginPath();
    for (let k = 0; k <= last; k++){ const xy = at(k, i), p = P(xy[0], xy[1], Z(k)); k ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); }
    g.strokeStyle = ES3COL[ES3LAST[i]] + (ES3.flow ? '44' : '88'); g.lineWidth = 1; g.stroke(); }
  const dots = [];
  for (let k = 0; k <= top; k++) for (const i of CH[k].idx){ const xy = at(k, i); dots.push([P(xy[0], xy[1], Z(k)), ES3COL[ES3LAST[i]], k]); }
  dots.sort((a, b) => a[0][2] - b[0][2]).forEach(([p, c, k]) => { g.beginPath(); g.arc(p[0], p[1], k === top ? 3.4 : 2.4, 0, 2 * Math.PI); g.fillStyle = c; g.fill(); });
  if (ES3.flow){                                                     // the flow: a particle climbs each root's thread to the layer where it drops out
    const tnow = performance.now() / 900;
    for (let i = 0; i < 240; i++){ const last = Math.min(ES3LAST[i], top); if (last < 1) continue;
      const h = (tnow + (i * 0.618034) % 1 * (last + 1)) % (last + 1), k = Math.min(Math.floor(h), last), f = h - k;
      const a = at(k, i), b = k < last ? at(k + 1, i) : a, xy = [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f], p = P(xy[0], xy[1], Z(k + (k < last ? f : 0)));
      g.beginPath(); g.arc(p[0], p[1], 3.6, 0, 2 * Math.PI); g.fillStyle = '#ffffff'; g.fill(); g.strokeStyle = ES3COL[ES3LAST[i]]; g.lineWidth = 2; g.stroke(); } }
  $('es3fu').value = ES3.fu; $('es3fuv').textContent = Math.round(100 * ES3.fu) + '%';   // the slider follows the buttons
  const T = CH[top];
  $('es3-stats').innerHTML = [[T.name, T.tri ? 'triangle ' + T.tri + (T.comp ? ' · ' + T.comp : '') : (T.comp || '')], [String(T.idx.length), 'roots in the top layer'],
    [T.W.toLocaleString('en-US'), '|W|, the Weyl group order'], [T.h ? String(T.h) : '—', 'Coxeter number h (|Φ| = n·h)']]
    .map(([v, l]) => `<div class="stat"><b style="font-size:16px">${v}</b><span>${l}</span></div>`).join('');
  $('es3-note').textContent = `Roots lost at each step, from E8 up: ${CH.slice(1).map((c, k) => (CH[k].idx.length - c.idx.length) + ' leaving ' + CH[k].name).join(', ')}. `
    + 'Each layer is exactly the roots of E8 in the span of its nodes (the generator checks this against the subsystem\'s own roots), so every thread is one root of E8. '
    + `The flip is the reflection in node 0's root, s(r) = r − ⟨α₀, r⟩α₀: node 0 is in every layer, so it carries each layer's roots onto themselves (${ES3MIR.every(j => j !== undefined) ? 'all 240 images found among the roots' : 'some image missing'}), and ${ES3MIR.filter((j, i) => j === i).length} roots, those orthogonal to α₀, stay put.`;
}
function es3Loop(now){ if (!document.hidden){ if (ES3.spin && !ES3.drag){ ES3.yaw += 0.0035; ES3.dirty = true; }
    if (ES3.floop){ const c = ((now - ES3.ft0) / 1600) % 2; ES3.fu = c > 1 ? 2 - c : c; ES3.dirty = true; }
    if (ES3.flow) ES3.dirty = true; if (ES3.dirty){ drawEs3(); ES3.dirty = false; } } requestAnimationFrame(es3Loop); }
function es3Flip(){ ES3.floop = false; $('es3floop').textContent = 'Keep flipping'; const from = ES3.fu, to = from > 0.5 ? 0 : 1, t0 = performance.now();
  const step = now => { const a = Math.min(1, (now - t0) / 1600); ES3.fu = from + (to - from) * a; ES3.dirty = true; if (a < 1) requestAnimationFrame(step); }; requestAnimationFrame(step); }
$('es3flip').addEventListener('click', es3Flip);
$('es3fu').addEventListener('input', e => { ES3.floop = false; $('es3floop').textContent = 'Keep flipping'; ES3.fu = +e.target.value; ES3.dirty = true; });
$('es3floop').addEventListener('click', () => { ES3.floop = !ES3.floop; $('es3floop').textContent = ES3.floop ? 'Stop flipping' : 'Keep flipping'; ES3.ft0 = performance.now() - ES3.fu * 1600; });
$('es3flow').addEventListener('click', () => { ES3.flow = !ES3.flow; $('es3flow').textContent = ES3.flow ? 'Stop the flow' : 'Show the flow'; ES3.dirty = true; });
$('es3spin').addEventListener('click', () => { ES3.spin = !ES3.spin; $('es3spin').textContent = ES3.spin ? 'Stop turning' : 'Turn'; });
$('es3thr').addEventListener('click', () => { ES3.threads = !ES3.threads; $('es3thr').textContent = ES3.threads ? 'Hide threads' : 'Show threads'; ES3.dirty = true; });
$('es3climb').addEventListener('click', () => { clearInterval(ES3.climb); ES3.top = 0; ES3.dirty = true;
  ES3.climb = setInterval(() => { if (ES3.top >= CH.length - 1){ clearInterval(ES3.climb); return; } ES3.top++; ES3.dirty = true; }, 900); });
$('c-es3').addEventListener('pointerdown', e => { ES3.drag = {x: e.clientX, y: e.clientY, yaw: ES3.yaw, pitch: ES3.pitch}; e.target.setPointerCapture(e.pointerId); });
$('c-es3').addEventListener('pointermove', e => { if (!ES3.drag) return; ES3.yaw = ES3.drag.yaw + (e.clientX - ES3.drag.x) * 0.01; ES3.pitch = Math.max(-1.4, Math.min(1.4, ES3.drag.pitch + (e.clientY - ES3.drag.y) * 0.01)); ES3.dirty = true; });
$('c-es3').addEventListener('pointerup', () => { ES3.drag = null; });
addEventListener('resize', () => { ES3.dirty = true; });

// ---------- the golden sheets ----------
const GD = D.gold, GPHI = GD.phi;
let GU = 0, GANIM = 0, GLOOP = false;
const iref = n => { const i = (D.intake || {})[n]; if (!i) return ref(n);
  return `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span><span class="ax">${i.ax ? esc(i.ax) : 'no axiom line'}</span>`; };
const goldColor = k => `hsl(${Math.round(k * 45)},62%,52%)`;
function renderGold(){
  const e = 0.5 - 0.5 * Math.cos(Math.PI * GU), W = 400, H = 400, R = 180, cx = 200, cy = 200;
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the 240 roots of E8 moved by the Galois swap" style="display:block;width:100%;max-width:520px;margin:0 auto">`;
  GD.rings1.forEach(r => s += `<circle cx="${cx}" cy="${cy}" r="${(R * r).toFixed(1)}" style="fill:none;stroke:var(--grid);stroke-dasharray:2 3;opacity:${(1 - e).toFixed(2)}"/>`);
  GD.rings7.forEach(r => s += `<circle cx="${cx}" cy="${cy}" r="${(R * r).toFixed(1)}" style="fill:none;stroke:var(--grid);opacity:${e.toFixed(2)}"/>`);
  for (let k = 0; k < 240; k++){ const p = D.e8xy[k], q = GD.xy7[k], x = cx + R * ((1 - e) * p[0] + e * q[0]), y = cy - R * ((1 - e) * p[1] + e * q[1]);
    s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="3.2" style="fill:${goldColor(GD.r1[k])};opacity:.9"/>`; }
  $('c-gold').innerHTML = s + '</svg>';
  const left = e < 0.5;
  $('gold-cap').textContent = e < 1e-6 ? 'the Coxeter plane (exponent 1), inside the sheet where g acts by 1/φ; colour = ring in this plane'
    : e > 1 - 1e-6 ? 'the exponent-7 plane, inside the sheet where g acts by −φ; colours kept from the first plane' : `swapping: ${Math.round(100 * e)}%`;
  $('gold-stats').innerHTML = [[(1 / GPHI).toFixed(6), 'g = c⁶ + c²⁴ on the 1/φ sheet (exponents 1, 11, 19, 29)', left], [(-GPHI).toFixed(6), 'g on the −φ sheet (exponents 7, 13, 17, 23)', !left],
    ['−4', 'trace g = 4·(1/φ) + 4·(−φ)'], ['30', 'the order of c, E8’s Coxeter number']]
    .map(([v, l, on]) => `<div class="stat"${on ? ' style="border-color:var(--c1);box-shadow:inset 0 0 0 1px var(--c1)"' : ''}><b>${v}</b><span>${l}</span></div>`).join('');
  renderGoldRings();
}
function renderGoldRings(){
  const W = 360, H = 236, xL = 80, xR = 280, Y = r => 214 - r * 180;
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="ring radii on the two golden sheets" style="display:block;width:100%">`;
  s += `<text x="${xL}" y="14" text-anchor="middle" class="lbl muted">exponent 1 · 1/φ</text><text x="${xR}" y="14" text-anchor="middle" class="lbl muted">exponent 7 · −φ</text>`;
  s += `<line x1="${xL}" y1="${Y(0)}" x2="${xL}" y2="${Y(1)}" style="stroke:var(--grid)"/><line x1="${xR}" y1="${Y(0)}" x2="${xR}" y2="${Y(1)}" style="stroke:var(--grid)"/>`;
  for (const [a, b] of GD.map) s += `<line x1="${xL}" y1="${Y(GD.rings1[a])}" x2="${xR}" y2="${Y(GD.rings7[b])}" style="stroke:${goldColor(a)};stroke-width:1.6;opacity:.8"/>`;
  GD.rings1.forEach((r, k) => s += `<circle cx="${xL}" cy="${Y(r)}" r="4" style="fill:${goldColor(k)}"/><text x="${xL - 8}" y="${Y(r) + 4}" text-anchor="end" class="lbl">${r.toFixed(4)}</text>`);
  GD.rings7.forEach(r => s += `<circle cx="${xR}" cy="${Y(r)}" r="4" style="fill:var(--panel);stroke:var(--ink)"/><text x="${xR + 8}" y="${Y(r) + 4}" class="lbl">${r.toFixed(4)}</text>`);
  $('c-goldrings').innerHTML = s + '</svg>';
  const ratios = rs => rs.slice(1).map((r, k) => r / rs[k]);
  const nearPhi = rs => ratios(rs).filter(q => Math.abs(q - GPHI) < 1e-3).length;
  $('gold-note').innerHTML = `Computed here from Mathlib's E₈ Cartan matrix (the generator also checks c³⁰ = 1, g² + g − 1 = 0, trace g = −4, and that g acts by 1/φ and −φ on the two planes): `
    + `consecutive ring ratios on the first plane ${ratios(GD.rings1).map(q => q.toFixed(4)).join(', ')} (${nearPhi(GD.rings1)} equal φ = ${GPHI.toFixed(4)} to 10⁻³); on the second ${ratios(GD.rings7).map(q => q.toFixed(4)).join(', ')}. `
    + `The swap sends the rings innermost to outermost as ${GD.map.map(([a, b]) => (a + 1) + '→' + (b + 1)).join(', ')}.`;
}
function renderGoldFacts(){
  $('gold-facts').innerHTML = [
    ['E8’s Coxeter element c has order 30', ['RH.Thesis.GoldenFive.coxE8_pow_thirty']],
    ['g = c⁶ + c²⁴ satisfies the golden equation g² + g − 1 = 0, whose roots are 1/φ and −φ; its trace is −4', ['RH.Thesis.GoldenFive.goldE8_eq', 'RH.Thesis.GoldenFive.goldE8_golden', 'RH.GoldenDigamma.goldE8_trace']],
    ['A 2 × 2 matrix of determinant 1 and order 5 has golden trace; the sheet projections E(±√5) of the golden matrix both have trace 4, paired by the Galois matrix σ', ['RH.Thesis.GoldenFive.order_five_golden', 'RH.SheetSwap.sheets_goldE8']],
    ['The same field ℚ(√5): ζ of ℚ(√5) has residue 2 log φ / √5 at s = 1, L(1, χ₅) = 2 log φ / √5, regulator log φ', ['RH.GoldenResidue.residue', 'RH.GoldenResidue.LFunction_chi5_one', 'RH.GoldenResidue.regulator_K']],
    ['Its unit φ gives the closed orbit of length 2 log φ whose local half-density weight is exactly 1; 2 sinh(log φ) = 1', ['RH.KnotsPrimes.golden_halfTrace', 'RH.KnotsPrimes.golden_selberg']],
    ['The doors: right of 1, ζ of ℚ(√5) is ζ · L(·, χ₅); its regularisation (s − 1)ζ<sub>K</sub> is 2 log φ / √5 at s = 1; GoldenRH is that it has no zero right of ½; any holomorphic continuation of (s − 1)ζ<sub>K</sub> with no zero there gives RH, and so does a reader of it bounded on one side, given L(t, χ₅) ≠ 0 on real ½ &lt; t &lt; 1', ['RH.GoldenResidue.dedekindZeta_eq', 'RH.GoldenResidue.goldenReg_one', 'RH.GoldenResidue.goldenRH_iff_goldenReg', 'RH.GoldenResidue.riemannHypothesis_of_dedekindGolden', 'RH.GoldenResidue.riemannHypothesis_of_oneSided_golden']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(iref).join(' · ')}</div>`).join('');
}
function goldTo(target){ cancelAnimationFrame(GANIM); GLOOP = false; $('goldloop').textContent = 'Keep swapping'; const from = GU, t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 1800); if (now - last > 33 || a === 1){ last = now; GU = from + (target - from) * a; renderGold(); } if (a < 1) GANIM = requestAnimationFrame(step); };
  GANIM = requestAnimationFrame(step); }
$('goldswap').addEventListener('click', () => goldTo(GU > 0.5 ? 0 : 1));
$('goldloop').addEventListener('click', () => { cancelAnimationFrame(GANIM); if (GLOOP){ GLOOP = false; $('goldloop').textContent = 'Keep swapping'; return; }
  GLOOP = true; $('goldloop').textContent = 'Stop swapping'; let last = 0, t0 = performance.now() - GU * 1800, dir = 1;
  const step = now => { if (now - last > 33){ last = now; GU = ((now - t0) / 1800) % 2; if (GU > 1) GU = 2 - GU; renderGold(); } if (GLOOP) GANIM = requestAnimationFrame(step); };
  GANIM = requestAnimationFrame(step); });

// ---------- where Weil positivity lives: the window space of one level ----------
// span: b_j(w) = cos⁴(πw/2a) cos(jπw/a) on |w| ≤ a = log x / 2, j < d.  Q(g) = (1/π) ∫ ĝ² K_x (archimedean − primes), M₀(g) = ∫ g cosh(w/2),
// W = 2M₀² + Q (RH.Thesis.weilForm).  Everything below is float64 in this browser.
const HV = {yaw: 0.62, pitch: 0.3}; let HX = 2.5, HDIM = 8, HOME = null;
const hArch = t => digammaRe(0.25, t / 2) - Math.log(Math.PI);
const HLAM = [[2, 2], [3, 3], [4, 2], [5, 5], [7, 7], [8, 2]].map(([n, p]) => [n, Math.log(p) / Math.sqrt(n), Math.log(n)]);
function jacobiSym(A){ const n = A.length, a = A.map(r => Array.from(r)), V = a.map((_, i) => a.map((_, j) => +(i === j)));
  for (let sw = 0; sw < 80; sw++){ let off = 0, dg = 0; for (let i = 0; i < n; i++){ dg += a[i][i] * a[i][i]; for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j]; } if (off <= 1e-30 * dg) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (a[p][q] === 0) continue; const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = (th < 0 ? -1 : 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
      for (let k = 0; k < n; k++){ const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; }
      for (let k = 0; k < n; k++){ const x = V[k][p], y = V[k][q]; V[k][p] = c * x - s * y; V[k][q] = s * x + c * y; } } }
  const ix = a.map((_, i) => i).sort((i, j) => a[i][i] - a[j][j]); return {val: ix.map(i => a[i][i]), vec: ix.map(i => V.map(r => r[i]))}; }
function homeForms(x, d, DT){
  const a = Math.log(x) / 2, k = Math.PI / (2 * a), NT = Math.ceil((2 * (d + 1) + 40) * k / DT), lam = HLAM.filter(l => l[0] <= x);
  const Q = [...Array(d)].map(() => Array(d).fill(0)), G = [...Array(d)].map(() => Array(d).fill(0)), E = new Float64Array(d + 3), B = new Float64Array(d);
  const sinc = u => Math.abs(u) < 1e-9 ? 2 * a : 2 * Math.sin(u * a) / u;
  for (let i = 0; i <= NT; i++){ const tau = i * DT, wt = (i ? 1 : 0.5) * DT / Math.PI;
    for (let n = 0; n < d + 2; n++) E[n] = 0.5 * (sinc(tau - 2 * k * n) + sinc(tau + 2 * k * n));              // ∫ cos(nπw/a) cos(τw) dw over |w| ≤ a
    for (let j = 0; j < d; j++) B[j] = 0.375 * E[j] + 0.25 * (E[Math.abs(j - 1)] + E[j + 1]) + 0.0625 * (E[Math.abs(j - 2)] + E[j + 2]);
    let K = hArch(tau); for (const l of lam) K -= 2 * l[1] * Math.cos(tau * l[2]);                                // K_x(τ)
    for (let p = 0; p < d; p++){ const bp = wt * B[p]; for (let q = 0; q <= p; q++){ const v = bp * B[q]; G[p][q] += v; Q[p][q] += v * K; } } }
  for (let p = 0; p < d; p++) for (let q = p + 1; q < d; q++){ G[p][q] = G[q][p]; Q[p][q] = Q[q][p]; }
  const sh = Math.sinh(a / 2), J = n => (n % 2 ? -1 : 1) * sh / (0.25 + 4 * k * k * n * n);                        // ∫ cos(nπw/a) cosh(w/2) dw
  const m = [...Array(d)].map((_, j) => 0.375 * J(j) + 0.25 * (J(Math.abs(j - 1)) + J(j + 1)) + 0.0625 * (J(Math.abs(j - 2)) + J(j + 2)));
  // whiten by ∫g²: G = LLᵀ, y = Lᵀv, so ∫g² = |y|²
  const L = [...Array(d)].map(() => Array(d).fill(0)); for (let i = 0; i < d; i++) for (let j = 0; j <= i; j++){ let s = G[i][j]; for (let q = 0; q < j; q++) s -= L[i][q] * L[j][q]; L[i][j] = i === j ? Math.sqrt(s) : s / L[j][j]; }
  const fs = b => { const y = Array(d); for (let i = 0; i < d; i++){ let s = b[i]; for (let q = 0; q < i; q++) s -= L[i][q] * y[q]; y[i] = s / L[i][i]; } return y; };
  const bs = y => { const v = Array(d); for (let i = d - 1; i >= 0; i--){ let s = y[i]; for (let q = i + 1; q < d; q++) s -= L[q][i] * v[q]; v[i] = s / L[i][i]; } return v; };
  const Xc = [...Array(d)].map((_, j) => fs(Q.map(r => r[j]))), C = [...Array(d)].map((_, i) => fs(Xc.map(c => c[i])));   // C = L⁻¹ Q L⁻ᵀ
  for (let i = 0; i < d; i++) for (let j = i + 1; j < d; j++) C[i][j] = C[j][i] = 0.5 * (C[i][j] + C[j][i]);
  const nw = fs(m), M0 = Math.hypot(...nw), nh = nw.map(v => v / M0);                                             // M₀(g) = nw · y; nh is the pole direction
  const eC = jacobiSym(C), eW = jacobiSym(C.map((r, i) => r.map((v, j) => v + 2 * nw[i] * nw[j])));
  // the photon-free hyperplane y ⟂ nh, through the Householder reflection that carries e₀ to nh
  const u = nh.map((v, i) => v - (i === 0 ? 1 : 0)), un = Math.hypot(...u), H = [...Array(d)].map((_, i) => [...Array(d)].map((_, j) => (i === j ? 1 : 0) - (un > 1e-12 ? 2 * u[i] * u[j] / (un * un) : 0)));
  const mul = (A, Bm) => A.map(r => Bm[0].map((_, j) => r.reduce((s, v, q) => s + v * Bm[q][j], 0))), HCH = mul(mul(H, C), H);
  const ePF = jacobiSym(HCH.slice(1).map(r => r.slice(1))), yOf = z => H.map(r => r.slice(1).reduce((s, v, q) => s + v * z[q], 0));
  const fix = y => (bs(y).reduce((s, v) => s + v, 0) < 0 ? y.map(v => -v) : y);                                    // sign: positive at w = 0
  const q1 = fix(yOf(ePF.vec[0])), q2 = fix(yOf(ePF.vec[1])), F = [q1, q2, nh], Cv = v => C.map(r => r.reduce((s, c, q) => s + c * v[q], 0));
  const M3 = F.map(fi => { const c = Cv(fi); return F.map(fj => fj.reduce((s, v, q) => s + v * c[q], 0)); }), e3 = jacobiSym(M3);
  return {a, k, d, lam, eC, eW, ePF, M0, nh, q1, q2, M3, e3, coef: bs, align: Math.abs(eC.vec[0].reduce((s, v, q) => s + v * nh[q], 0))};
}
function drawHome(){ if (!HOME) return; const {g, W} = setupCanvas('w-home', 'c-home', 520), c = W / 2, S = W / 2 - 40, P = proj3(HV), h = HOME;
  const to = v => { const q = P(v[0], v[1], v[2]); return [c + S * q[0], c - S * q[1]]; };
  const neg = css('--div-neg'), pos = css('--div-pos'), ink = css('--ink'), mut = css('--muted');
  const line = (p, q, col, lw, dash, al) => { const A = to(p), B2 = to(q); g.strokeStyle = col; g.lineWidth = lw; g.setLineDash(dash || []); g.globalAlpha = al == null ? 1 : al; g.beginPath(); g.moveTo(A[0], A[1]); g.lineTo(B2[0], B2[1]); g.stroke(); g.setLineDash([]); g.globalAlpha = 1; };
  const loop = (pts, col, lw, fillAl) => { g.beginPath(); pts.forEach((p, i) => { const A = to(p); i ? g.lineTo(A[0], A[1]) : g.moveTo(A[0], A[1]); }); g.closePath(); g.fillStyle = col; g.globalAlpha = fillAl; g.fill(); g.globalAlpha = 1; g.strokeStyle = col; g.lineWidth = lw; g.stroke(); };
  const lab = (t, v, col, dy) => { const A = to(v), r = A[0] > c + 4; g.font = '600 11.5px ' + css('--sans'); g.textAlign = r ? 'right' : 'left'; g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(t, A[0] + (r ? -6 : 6), A[1] + (dy || -4)); g.fillStyle = col; g.fillText(t, A[0] + (r ? -6 : 6), A[1] + (dy || -4)); g.textAlign = 'left'; };
  g.strokeStyle = mut; g.globalAlpha = 0.35; g.lineWidth = 1; g.beginPath(); g.arc(c, c, S, 0, TAU); g.stroke(); g.globalAlpha = 1;      // the sphere ∫g² = 1
  const half = sgn => { const pts = h.gen.map(v => v.map(x => sgn * x)); if (!pts.length) return; loop(pts, neg, 1.6, 0.13); pts.forEach((p, i) => { if (i % 5 === 0) line([0, 0, 0], p, neg, 1, null, 0.4); }); };
  const far = HV.pitch >= 0 ? -1 : 1;                                                                               // which half of the cone is behind the plane
  half(far * (h.axis[2] >= 0 ? 1 : -1));
  loop([...Array(96)].map((_, i) => [Math.cos(TAU * i / 96), Math.sin(TAU * i / 96), 0]), pos, 1.4, 0.16);
  line([-1.12, 0, 0], [1.12, 0, 0], mut, 1); line([0, -1.12, 0], [0, 1.12, 0], mut, 1);
  half(-far * (h.axis[2] >= 0 ? 1 : -1));
  line([0, 0, -1.15], [0, 0, 1.15], ink, 1.8); line(h.axis.map(v => -1.1 * v), h.axis.map(v => 1.1 * v), neg, 1.4, [5, 4]);
  lab('pole direction', [0, 0, 1.15], ink); lab('softest photon-free window', [1.12, 0, 0], pos); lab('next softest', [0, 1.12, 0], mut);
  if (h.gen.length) lab('photon: Q most negative', h.axis.map(v => -1.1 * v * (h.axis[2] >= 0 ? 1 : -1)), neg, 14);
  else { const n3 = h.e3.val.filter(v => v < 0).length; g.font = '600 13px ' + css('--sans'); g.fillStyle = ink; g.fillText(n3 ? 'no cone: in these three directions Q has ' + n3 + ' negative' : 'no cone at this level: Q is positive in all three directions', 14, 22); } }
function renderHome(){
  const h = homeForms(HX, HDIM, 0.1), h2 = homeForms(HX, HDIM, 0.13), nu = h.ePF.val, tol = 20 * Math.abs(nu[0] - h2.ePF.val[0]) + 1e-11;
  $('hxv').textContent = HX.toFixed(2); $('hav').textContent = h.a.toFixed(3); $('hdv').textContent = HDIM;
  const [l0, l1, l2] = h.e3.val; h.gen = []; h.clear = null; h.axis = h.e3.vec[0];
  if (l0 < 0 && l1 > 0){ let mn = 1; for (let i = 0; i < 720; i++){ const ph = TAU * i / 720, r = 1 / Math.sqrt(l1 * Math.cos(ph) ** 2 + l2 * Math.sin(ph) ** 2),
      v = [0, 1, 2].map(q => h.e3.vec[0][q] / Math.sqrt(-l0) + r * (Math.cos(ph) * h.e3.vec[1][q] + Math.sin(ph) * h.e3.vec[2][q])), n = Math.hypot(...v), w = v.map(x => x / n);
      mn = Math.min(mn, Math.abs(w[2])); if (i % 6 === 0) h.gen.push(w); } h.clear = Math.asin(mn) * 180 / Math.PI; }
  HOME = h;
  const nneg = h.eC.val.filter(v => v < 0).length, sg = v => (v < 0 ? '−' : '') + Math.abs(v).toPrecision(3), small = Math.abs(nu[0]) < tol;
  const tolW = 20 * Math.abs(h.eW.val[0] - h2.eW.val[0]) + 1e-11, smallW = Math.abs(h.eW.val[0]) < tolW;
  $('home-stats').innerHTML = [[h.lam.length, 'prime powers in this level (n ≤ x)'], [nneg, `negative direction${nneg === 1 ? '' : 's'} of Q on this span`], [sg(h.eC.val[0]), nneg ? 'Q there, per unit ∫g²' : 'the least of Q on the span: no negative direction at this level'],
    [small ? '0 ± ' + tol.toExponential(0) : sg(nu[0]), 'the margin on this span: the least of Q on the photon-free plane'], [smallW ? '0 ± ' + tolW.toExponential(0) : sg(h.eW.val[0]), 'the least of W = Q + 2M₀² on the whole span'],
    [h.clear === null ? '—' : h.clear < 0.01 ? h.clear.toExponential(1) + '°' : h.clear.toFixed(2) + '°', 'the angle by which the cone clears the photon-free plane, in these three directions']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  drawHome();
  // the spectrum, three ways
  const be = $('c-homeeig'), We = Math.max(260, be.clientWidth), He = 134, me = {l: 10, r: 14, t: 6, b: 24}, rows = [['Q on the span', h.eC.val], ['Q on the photon-free plane M₀ = 0', nu], ['W = Q + 2M₀² on the span', h.eW.val]];
  const mags = rows.flatMap(r => r[1].map(Math.abs)).filter(v => v > 0), lo = Math.max(-12, Math.floor(Math.log10(Math.min(...mags)))), hi = Math.ceil(Math.log10(Math.max(...mags)));
  const sxe = v => me.l + (Math.max(lo, Math.log10(Math.abs(v) || 1e-300)) - lo) / (hi - lo) * (We - me.l - me.r);
  let se = `<svg viewBox="0 0 ${We} ${He}"><g class="ax">`; for (let e = lo; e <= hi; e += (hi - lo > 8 ? 2 : 1)) se += `<line x1="${sxe(10 ** e)}" x2="${sxe(10 ** e)}" y1="${me.t}" y2="${He - me.b}"/><text x="${sxe(10 ** e)}" y="${He - me.b + 15}" text-anchor="middle">1e${sup(e)}</text>`;
  se += '</g>'; rows.forEach(([name, vals], r) => { const y = me.t + 14 + r * 34; se += `<text x="${me.l}" y="${y - 3}" class="lbl muted" style="font-size:11px">${name}</text>`;
    vals.slice().sort((p, q) => q - p).forEach(v => { se += `<circle cx="${sxe(v).toFixed(1)}" cy="${y + 11}" r="${v < 0 ? 6.5 : 5}" style="fill:${v < 0 ? 'var(--div-neg)' : 'var(--div-pos)'};fill-opacity:${v < 0 ? 1 : .8};stroke:var(--panel);stroke-width:${v < 0 ? 2 : 1}" data-tip="${esc(name + ': ' + (v < 0 ? '−' : '+') + Math.abs(v).toExponential(3))}"/>`; }); });
  be.innerHTML = se + '</svg>';
  // the three windows
  const bw = $('c-homewin'), Ww = Math.max(260, bw.clientWidth), Hw = 190, mw = {l: 36, r: 10, t: 8, b: 26};
  const shape = y => { const v = h.coef(y); return w => { let s = 0; for (let j = 0; j < h.d; j++) s += v[j] * Math.cos(2 * j * h.k * w); return Math.cos(h.k * w) ** 4 * s; }; };
  const fn = [shape(h.nh), shape(h.q1), shape(h.q2)], cur = [[], [], []], csh = []; let ym = 0;
  for (let i = 0; i <= 200; i++){ const w = -h.a + 2 * h.a * i / 200; fn.forEach((f, q) => { const v = f(w); cur[q].push([w, v]); ym = Math.max(ym, Math.abs(v)); }); csh.push([w, Math.cosh(w / 2) / h.M0]); }
  const fw = frame(Ww, Hw, mw, [-h.a, h.a], [-1.1 * ym, 1.1 * ym], {xlab: 'w'});
  bw.innerHTML = `<svg viewBox="0 0 ${Ww} ${Hw}">` + fw.s + `<path d="${path(csh, fw.sx, fw.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.4;stroke-dasharray:5 4"/><path d="${path(cur[2], fw.sx, fw.sy)}" style="fill:none;stroke:var(--c2);stroke-width:1.4"/>`
    + `<path d="${path(cur[1], fw.sx, fw.sy)}" style="fill:none;stroke:var(--c1);stroke-width:2"/><path d="${path(cur[0], fw.sx, fw.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/></svg>`;
  const pi = D.pidx || {};
  $('home-note').innerHTML = `At level x = ${HX.toFixed(2)}, on these ${HDIM} windows: Q has ${nneg || 'no'} negative direction${nneg === 1 ? '' : 's'}${nneg === 1 ? `, and the cosine of its angle to the pole direction is ${h.align.toFixed(4)}` : ''};
    on the photon-free plane the least of Q is ${small ? 'below what this page resolves (' + tol.toExponential(0) + ')' : nu[0].toExponential(2)}; with the pole square back, the least of W is ${smallW ? 'below what this page resolves (' + tolW.toExponential(0) + ')' : h.eW.val[0].toExponential(2)}.
    The margin shown is the least over this span only; over all windows of the level it is smaller, and the Step page draws the measured minima by level.
    The span is cos⁴(πw/2a) · cos(jπw/a), j &lt; ${HDIM}, which is even and finitely smooth (<span class="mono">IsWindow</span> asks for smooth); the integrals are trapezoid sums over τ in float64, repeated at a second step to set the resolution: pictures of the definitions, not receipts.`
    + (pi.id ? `<br>The record's own measurement of the count, receipt <span class="mono">${esc(pi.id)}</span> (${esc(pi.verdict || '?')}), in the words of <span class="mono">LIVE_PROOF.md</span>: ${pi.para}` : '');
}
function renderHomeFacts(){ $('home-facts').innerHTML = [
    ['W ≥ 0 on every window of every level is RH, and W ≥ 0 on the windows with M₀ = 0 at every level is RH', ['RH.Thesis.TheSwing.stability_iff_rh', 'RH.Thesis.PhotonFree.photonFree_iff_rh']],
    ['On M₀ = 0 the pole square is gone and W is Q, the window’s light ĝ² resting on the level kernel: W = (1/π) ∫ ĝ² K<sub>x</sub>', ['RH.Hammer.WeilCohnElkies.weilForm_eq_Kx']],
    ['A zero off the line gives a level and a photon-free window with W &lt; 0: sealed through the explicit formula, and in intake a second time through Landau’s theorem with no explicit formula', ['RH.Thesis.PhotonFree.exists_photonFree_window_neg', 'RH.OneSided.exists_photonFree_window_neg_of_offLine']],
    ['Why a hyperplane cannot dodge that: a sum of squares, minus one square, plus the cross term of one more pair of functionals has a negative plane, two negative directions, and a plane always meets a hyperplane', ['RH.Bridge.VisibleZeros.offline_pair_negPlane']],
    ['At a Brandt level the count is sealed: a pencil Gram matrix, and the shift-invariant kernel, have at most one negative eigenvalue', ['RH.PencilGaps.pencilGram_card_negEigen_le_one', 'RH.KreinLanger.kernel_card_negEigen_le_one']],
    ['On functions that need not be even: positivity at length log x is W ≥ 0 on every window of level x (pole square included) together with the odd sector at x; at every length it is RH', ['RH.LevinsonStep.statPos_iff_sectors', 'RH.LevinsonEquiv.rh_iff_statPos']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(iref).join(' · ')}</div>`).join(''); }
let hraf = 0; const homeSoon = () => { cancelAnimationFrame(hraf); hraf = requestAnimationFrame(renderHome); };
$('hx').addEventListener('input', e => { HX = +e.target.value; homeSoon(); });
$('hd').addEventListener('input', e => { HDIM = +e.target.value; homeSoon(); });
{ const wrap = $('w-home'); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: HV.yaw, pitch: HV.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; HV.yaw = drag.yaw + (e.clientX - drag.x) * 0.01; HV.pitch = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); drawHome(); });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }

let HRUN = 0; $('hplay').addEventListener('click', () => { if (HRUN){ cancelAnimationFrame(HRUN); HRUN = 0; $('hplay').textContent = 'Play the level'; return; }
  $('hplay').textContent = 'Stop'; const step = () => { HX = HX + 0.006 > 6 ? 1.2 : HX + 0.006; $('hx').value = HX; renderHome(); HRUN = requestAnimationFrame(step); }; HRUN = requestAnimationFrame(step); });

// ---------- the walk that comes home ----------
// F(s) = Σ a(n) n^{−s}: the integers a = 1; ℤ² a = r₂; ℤ⁴ a = r₄; E8 a = 240σ₃ (n = |v|²/2). p: the pole; c: its residue; the line drawn is Re s = p − ½.
const SPN = 2700, SPLOG = Float64Array.from({length: SPN + 1}, (_, n) => Math.log(n || 1)), SPA = (() => { const one = new Float64Array(SPN + 1).fill(1), r2 = new Float64Array(SPN + 1), r4 = new Float64Array(SPN + 1), s3 = new Float64Array(SPN + 1);
  for (let d = 1; d <= SPN; d++){ const c4 = d % 2 ? (d % 4 === 1 ? 1 : -1) : 0; for (let n = d; n <= SPN; n += d){ r2[n] += 4 * c4; if (d % 4) r4[n] += 8 * d; s3[n] += 240 * d * d * d; } }
  return [{name: 'the integers', a: one, p: 1, c: 1}, {name: 'ℤ²', a: r2, p: 1, c: Math.PI, chi: true}, {name: 'ℤ⁴', a: r4, p: 2, c: Math.PI ** 2}, {name: 'E8', a: s3, p: 4, c: 240 * Math.PI ** 4 / 90}]; })();
let SPL = 0, SPT = 14.13, SPD = 0, SPRUN = 0, SPRES = {key: '', pts: [], ym: 1};
function spVal(L, sig, t){ // the sum continued to σ + it: Σ a(n) n^{−s} e^{−(n/N)⁸} minus the pole's share c · N^{p−s} · ⅛Γ((p − s)/8); N grows like t² so the cut is past the sum's turning point
  const N = Math.max(160, 0.66 * t * t), M = Math.min(SPN, Math.ceil(1.6 * N)); let re = 0, im = 0;
  for (let n = 1; n <= M; n++){ const a = L.a[n]; if (!a) continue; const u = n / N, u2 = u * u, u4 = u2 * u2, w = a * Math.exp(-sig * SPLOG[n] - u4 * u4), ph = -t * SPLOG[n]; re += w * Math.cos(ph); im += w * Math.sin(ph); }
  const lg = lgam((L.p - sig) / 8, -t / 8), mag = L.c * 0.125 * Math.exp(lg[0] + (L.p - sig) * Math.log(N)), ph = lg[1] - t * Math.log(N); return [re - mag * Math.cos(ph), im - mag * Math.sin(ph)]; }
// the lattices themselves: ℤ² to norm 36; ℤ⁴ to norm 6, projected with eightfold symmetry; E8's shells 1 to 3 in the Coxeter plane (the page's own data)
const spHue = (n, t) => `hsl(${((((-t * SPLOG[n]) % TAU) + TAU) % TAU * 360 / TAU).toFixed(0)},72%,56%)`;
const SPPTS = (() => { const z2 = [], z4 = [], e8 = [], q = Math.SQRT1_2; for (let a = -6; a <= 6; a++) for (let b = -6; b <= 6; b++){ const n = a * a + b * b; if (n && n <= 36) z2.push([a, b, n]); }
  for (let a = -2; a <= 2; a++) for (let b = -2; b <= 2; b++) for (let c = -2; c <= 2; c++) for (let d = -2; d <= 2; d++){ const n = a * a + b * b + c * c + d * d; if (n && n <= 6) z4.push([a + (b - d) * q, c + (b + d) * q, n]); }
  for (const n of [3, 2, 1]){ const a = D.shxy[n]; for (let i = 0; i < a.length; i += 2) e8.push([a[i], a[i + 1], n]); } return [null, z2, z4, e8]; })();
function drawSpLat(L, t){ const {g, W} = setupCanvas('w-splat', 'c-splat', 520), c = W / 2;
  if (SPL === 0){ const per = 20, s = (W - 24) / per; for (let n = 1; n <= 200; n++){ g.fillStyle = spHue(n, t); g.beginPath(); g.arc(12 + ((n - 1) % per + 0.5) * s, 12 + (Math.floor((n - 1) / per) + 0.5) * s, s * 0.36, 0, TAU); g.fill(); }
    $('splat-cap').textContent = 'the integers 1 to 200, twenty to a row: a lattice in one dimension, every point its own shell'; return; }
  const P = SPPTS[SPL], S = (c - 12) / Math.max(...P.map(p => Math.hypot(p[0], p[1])));
  if (SPL === 1){ g.lineWidth = 1; g.globalAlpha = 0.3; for (let n = 1; n <= 36; n++){ if (!L.a[n]) continue; g.strokeStyle = spHue(n, t); g.beginPath(); g.arc(c, c, S * Math.sqrt(n), 0, TAU); g.stroke(); } g.globalAlpha = 1; }
  const r = SPL === 3 ? 1.5 : SPL === 2 ? 3.6 : 4.4; for (const p of P){ g.fillStyle = spHue(p[2], t); g.beginPath(); g.arc(c + S * p[0], c - S * p[1], r, 0, TAU); g.fill(); }
  g.fillStyle = css('--ink'); g.beginPath(); g.arc(c, c, 3, 0, TAU); g.fill();
  $('splat-cap').textContent = SPL === 1 ? `ℤ²: the ${P.length} points with a² + b² ≤ 36; shell n is the circle of radius √n` : SPL === 2 ? `ℤ⁴: the ${P.length} points of norm at most 6, projected to the plane with eightfold symmetry; a shell is all points of one norm` : `E8: shells 1, 2 and 3 (${P.length} vectors) in the Coxeter plane`; }
function renderSpin(){ const L = SPA[SPL], sig = L.p - 0.5 + SPD, t = SPT, F = spVal(L, sig, t), dist = Math.hypot(F[0], F[1]), Nw = Math.min(220, Math.ceil(3 * t / Math.PI) + 25), pts = [[0, 0]]; let x = 0, y = 0;
  for (let n = 1; n <= Nw; n++){ const a = L.a[n]; if (!a) continue; const w = a * Math.exp(-sig * SPLOG[n]), ph = -t * SPLOG[n]; x += w * Math.cos(ph); y += w * Math.sin(ph); pts.push([x, y, n]); }
  drawSpLat(L, t);
  $('sptv').textContent = t.toFixed(2); $('spdv').textContent = (SPD > 0 ? '+' : SPD < 0 ? '−' : '') + Math.abs(SPD).toFixed(2) + (SPD === 0 ? ' (on the line)' : '');
  // the mirror walk, at the same height on the other side of the line
  const sigM = L.p - 0.5 - SPD, FM = SPD ? spVal(L, sigM, t) : F, ptsM = [[0, 0]]; if (SPD){ let xm = 0, ymm = 0; for (let n = 1; n <= Nw; n++){ const a = L.a[n]; if (!a) continue; const w = a * Math.exp(-sigM * SPLOG[n]), ph = -t * SPLOG[n]; xm += w * Math.cos(ph); ymm += w * Math.sin(ph); ptsM.push([xm, ymm]); } }
  const R = 1.08 * Math.max(...pts.concat(ptsM, [F, FM]).map(p => Math.hypot(p[0], p[1]))) || 1, b = $('c-spin'), W = Math.max(260, Math.min(b.clientWidth, 560)), c = W / 2, X = v => c + v / R * (c - 10), Y = v => c - v / R * (c - 10), pd = P => P.map((p, i) => (i ? 'L' : 'M') + X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1)).join('');
  b.innerHTML = `<svg viewBox="0 0 ${W} ${W}" style="max-width:${W}px;margin:0 auto">` + (SPD ? `<path d="${pd(ptsM)}" style="fill:none;stroke:var(--c2);stroke-width:1;stroke-linejoin:round;opacity:.75"/><circle cx="${X(FM[0])}" cy="${Y(FM[1])}" r="5" style="fill:none;stroke:var(--c2);stroke-width:2"/>` : '')
    + pts.slice(1).map((p, i) => `<line x1="${X(pts[i][0]).toFixed(1)}" y1="${Y(pts[i][1]).toFixed(1)}" x2="${X(p[0]).toFixed(1)}" y2="${Y(p[1]).toFixed(1)}" style="stroke:${spHue(p[2], t)};stroke-width:1.6;stroke-linecap:round"/>`).join('')
    + `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(F[0])}" y2="${Y(F[1])}" style="stroke:var(--div-neg);stroke-dasharray:4 3"/><circle cx="${X(0)}" cy="${Y(0)}" r="8" style="fill:none;stroke:var(--ink);stroke-width:2"/>`
    + `<circle cx="${X(F[0])}" cy="${Y(F[1])}" r="5" style="fill:var(--div-neg);stroke:var(--panel);stroke-width:1.5"/><text x="${X(0) + 12}" y="${Y(0) - 10}" class="lbl halo">home</text></svg>`;
  $('spin-cap').textContent = `${L.name}: step n has length a(n) · n^−σ with σ = ${sig.toFixed(2)}, ${SPD === 0 ? 'on' : 'off'} the line; ${pts.length - 1} steps drawn`;
  const key = SPL + '|' + SPD; if (SPRES.key !== key){ const res = []; let ym = 0; for (let i = 0; i <= 198; i++){ const tt = 0.5 + 0.25 * i, v = spVal(L, sig, tt), a = Math.hypot(v[0], v[1]); res.push([tt, a]); ym = Math.max(ym, a); } SPRES = {key, pts: res, ym}; }
  const b2 = $('c-spinres'), W2 = Math.max(260, b2.clientWidth), H2 = 250, m = {l: 44, r: 10, t: 8, b: 26}, f = frame(W2, H2, m, [0, 50], [0, 1.08 * SPRES.ym], {xlab: 'height t'}), vl = (z, st) => `<line x1="${f.sx(z).toFixed(1)}" x2="${f.sx(z).toFixed(1)}" y1="${m.t}" y2="${H2 - m.b}" style="${st}"/>`;
  b2.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + ZZ.map(z => vl(z, 'stroke:var(--c2);stroke-dasharray:4 3;opacity:.8')).join('') + (L.chi ? ZC.map(z => vl(z, 'stroke:var(--muted);stroke-dasharray:1 3')).join('') : '')
    + `<path d="${path(SPRES.pts, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.6"/><circle cx="${f.sx(t)}" cy="${f.sy(Math.min(dist, 1.08 * SPRES.ym))}" r="5" style="fill:var(--div-neg);stroke:var(--panel);stroke-width:1.5"/></svg>`;
  const zs = L.chi ? ZZ.concat(ZC) : ZZ, near = zs.reduce((q, z) => Math.abs(z - t) < Math.abs(q - t) ? z : q, zs[0]), ez = zetaS(sig, t), chk = SPL === 0 ? Math.hypot(F[0] - ez[0], F[1] - ez[1]) : null;
  $('spin-stats').innerHTML = [[dist.toPrecision(3), 'how far from home the walk settles: the size of the sum at σ + it'], [SPD ? Math.hypot(FM[0], FM[1]).toPrecision(3) : 'the same walk', SPD ? `how far from home its mirror walk settles, at σ = ${sigM.toFixed(2)}` : 'on the line the walk is its own mirror'],
    [near.toFixed(3), 'the nearest zero on the line, as a height'], [(t - near >= 0 ? '+' : '−') + Math.abs(t - near).toFixed(2), 'this height minus that zero']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('spin-note').innerHTML = `The settled point is the lattice's sum continued to σ + it, computed here in float64 as Σ a(n) n<sup>−s</sup> e<sup>−(n/N)⁸</sup> minus the pole's share`
    + (chk === null ? '.' : `; for the integers it agrees with ζ(σ + it) by Euler–Maclaurin to ${chk.toExponential(1)} at this height.`)
    + ` The sums are, classically, 4ζ(s)L(s, χ₄) for ℤ², 8(1 − 4<sup>1−s</sup>)ζ(s)ζ(s − 1) for ℤ⁴ and 240ζ(s)ζ(s − 3) for E8, drawn on the line where the ζ factor is critical. Pictures of the definitions, not receipts.`;
}
function renderSpinFacts(){ $('spin-facts').innerHTML = `<div>What Lean has on where these lattice sums vanish and on RH is stated in the Collapse and ζ on E8 sections above:<br>${['RH.DimensionCollapse.rh_iff_e8Lines', 'RH.DimensionCollapse.rh_iff_d4Lines', 'RH.DimensionCollapse.d2Lines_iff', 'RH.DLadder.ZE8_eq_zeta'].map(ref).join(' · ')}</div>
  <div>The walk on a tree, where the same line is the line of real eigenvalues, is in the Walk angle section below:<br>${['RH.WalkAngle.tree_on_line', 'RH.WalkAngle.re_eq_half_of_real_of_lt'].map(ref).join(' · ')}</div>`; }
$('spinlat').querySelectorAll('button').forEach(bt => bt.addEventListener('click', () => { SPL = +bt.dataset.l; $('spinlat').querySelectorAll('button').forEach(o => o.classList.toggle('on', o === bt)); renderSpin(); }));
$('spt').addEventListener('input', e => { SPT = +e.target.value; renderSpin(); });
$('spd').addEventListener('input', e => { SPD = +e.target.value; renderSpin(); });
let SPSW = 0; $('spswap').addEventListener('click', () => { cancelAnimationFrame(SPSW); const d0 = SPD || 0.3, t0 = performance.now();   // carry δ across the line to −δ
  const step = now => { const u = Math.min(1, (now - t0) / 2200), e = 0.5 - 0.5 * Math.cos(Math.PI * u); SPD = Math.round((d0 * (1 - 2 * e)) * 1000) / 1000; $('spd').value = SPD; renderSpin(); if (u < 1) SPSW = requestAnimationFrame(step); }; SPSW = requestAnimationFrame(step); });
$('spplay').addEventListener('click', () => { if (SPRUN){ cancelAnimationFrame(SPRUN); SPRUN = 0; $('spplay').textContent = 'Play'; return; }
  $('spplay').textContent = 'Stop'; const step = () => { SPT = SPT + 0.02 > 50 ? 0.5 : SPT + 0.02; $('spt').value = SPT; renderSpin(); SPRUN = requestAnimationFrame(step); }; SPRUN = requestAnimationFrame(step); });

// ---------- where the two ergospheres touch ----------
// r_E±(θ) = M ± √(M² − a²cos²θ); at θ = iy, cos θ = cosh y, and both reach r = M at y* = arcosh(M/a) = ½ log(r₊/r₋). Drawn in (Re ρ, Im ρ, z), ρ = √(r² + a²) sin θ, z = r cos θ.
const EGV = {yaw: 0.85, pitch: 0.3}; let EGD = 8, EGU = 0, EGRUN = 0;
const EGW = {T: 0, run: 0, R: null};   // the two walkers on the unrolled loop: T legs travelled, the animation frame, their routes in pixels
function placeWalkers(){ if (!EGW.R) return; const NL = EGW.R.A.length, T = EGW.T % NL, j = Math.floor(T), fr = T - j;
  for (const w of ['A', 'B']){ const L = EGW.R[w][j], q = L[Math.round(fr * (L.length - 1))], c = $('egw' + w), t = $('egw' + w + 't'); if (!c) continue;
    c.setAttribute('cx', q[0]); c.setAttribute('cy', q[1]); t.setAttribute('x', q[0] + 10); t.setAttribute('y', q[1] + 4); } }
function ergoCurves(D, u){ const k = kerrOf(D), M = k.M, a = k.a, ys = Math.acosh(M / a), fl = r => (1 - u) * r + u * (2 * M - r), out = [[], []];
  for (const sg of [1, -1]){ const P = out[sg > 0 ? 0 : 1];
    for (let i = 0; i <= 90; i++){ const th = Math.PI / 2 * (1 - i / 90), r = fl(M + sg * Math.sqrt(Math.max(0, M * M - a * a * Math.cos(th) ** 2))); P.push([Math.sqrt(r * r + a * a) * Math.sin(th), 0, r * Math.cos(th), i / 90, r, 0]); }
    // past the pole: r = M ± √(M² − a² cosh² y) has a square-root edge at the touch, so the steps in y bunch up there (ys − y ∝ t²) and r moves evenly into r = M
    for (let i = 0; i <= 120; i++){ const t = 1 - i / 120, y = ys * (1 - t * t), r = fl(M + sg * Math.sqrt(Math.max(0, M * M - a * a * Math.cosh(y) ** 2))); P.push([0, Math.sqrt(r * r + a * a) * Math.sinh(y), r * Math.cosh(y), 1 + y / ys, r, 1]); } }
  return {k, ys, out}; }
// the loop and the torus as large as the window allows below the header and the section's control bar
function ergoCap(){ const h = document.querySelector('header').offsetHeight + $('ergo-s').querySelector('.stick').offsetHeight; return Math.max(260, Math.min(520, innerHeight - h - 90)); }
function renderErgo(){ const E = ergoCurves(EGD, EGU), k = E.k, {g, W} = setupCanvas('w-ergo', 'c-ergo', ergoCap()), c = W / 2, P = proj3(EGV), all = E.out[0].concat(E.out[1]);
  const S = (c - 26) / Math.max(...all.map(p => Math.max(Math.abs(p[0]), Math.abs(p[1]), Math.abs(p[2])))), to = (x, y, z) => { const q = P(x, y, z); return [c + S * q[0], c - S * q[1]]; };
  const ink = css('--ink'), mut = css('--muted'), cols = [css('--c1'), css('--c2')], ext = 1.12 * (c - 26) / S;
  for (const [A, B, dash] of [[[-ext, 0, 0], [ext, 0, 0], []], [[0, -ext, 0], [0, ext, 0], [3, 4]], [[0, 0, -ext], [0, 0, ext], []]]){ const p = to(...A), q = to(...B); g.strokeStyle = mut; g.globalAlpha = 0.5; g.lineWidth = 1; g.setLineDash(dash); g.beginPath(); g.moveTo(p[0], p[1]); g.lineTo(q[0], q[1]); g.stroke(); }
  g.globalAlpha = 1;
  E.out.forEach((C, w) => { for (const im of [0, 1]) for (const sa of [1, -1]) for (const sz of [1, -1]){ g.strokeStyle = cols[w]; g.lineWidth = im ? 1.5 : 2.2; g.setLineDash(im ? [5, 4] : []); g.beginPath(); let first = true;
      for (const p of C){ if (p[5] !== im) continue; const q = to(sa * p[0], sa * p[1], sz * p[2]); first ? g.moveTo(q[0], q[1]) : g.lineTo(q[0], q[1]); first = false; } g.stroke(); } });
  g.setLineDash([]); const T = E.out[0][E.out[0].length - 1]; for (const sa of [1, -1]) for (const sz of [1, -1]){ const q = to(0, sa * T[1], sz * T[2]); g.fillStyle = ink; g.beginPath(); g.arc(q[0], q[1], 4.5, 0, TAU); g.fill(); }
  const lab = (t, x, y, z, col) => { const q = to(x, y, z); g.font = '600 11.5px ' + css('--sans'); g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(t, q[0] + 6, q[1] - 5); g.fillStyle = col; g.fillText(t, q[0] + 6, q[1] - 5); };
  lab('touch: r = M', 0, T[1], T[2], ink); lab('real angles', ext, 0, 0, mut); lab('imaginary angles', 0, ext, 0, mut); lab('axis', 0, 0, ext, mut);
  $('egdv').textContent = EGD.toFixed(1); $('eguv').textContent = Math.round(100 * EGU) + '%';
  $('ergo-stats').innerHTML = [[k.rp.toFixed(3), 'outer horizon r₊'], [k.rm.toFixed(3), 'inner horizon r₋'], [k.M.toFixed(3), 'r = M: the radius the flip fixes, where the two surfaces touch'], [E.ys.toFixed(4), 'the imaginary angle of the touch, ½ log(r₊/r₋)'], [(k.rp / k.rm).toFixed(2), 'r₊/r₋ = D − 1: the level whose window has that half-width']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  // the two walkers unrolled: EGK windings of four legs, two units a leg (real angle 0..1, imaginary 1..2), a leg run back drawn mirrored.
  // A starts at its home, the outer equator, and runs drawErgoTorus's loop (outer north forth, inner north back, inner south forth, outer south back);
  // B starts at its home, the ring, and runs the flip of it (inner, outer, outer, inner). At every touch (x ≡ 2 mod 4) they meet at r = M and the flip
  // trades their surfaces; at every equator (x ≡ 0 mod 4) the reflection takes north to south. So each arrives at the other's home, then at its own.
  const b = $('c-ergo2'), W2 = Math.max(260, b.clientWidth), H2 = 270, m = {l: 40, r: 12, t: 24, b: 30}, NL = 4 * EGK, X1 = 2 * NL, ppu = (W2 - m.l - m.r) / X1;
  const xs = (j, s) => 2 * j + (j % 2 ? 2 - s : s), SURF_A = [0, 1, 1, 0], tick = v => v % 4 === 0 ? ((v / 4) % 2 ? 'swapped' : 'home') : v % 4 === 2 ? 'touch' : 'pole';
  const xt = []; for (let v = 0; v <= X1; v++) if (ppu >= 34 || (ppu >= 17 ? v % 2 === 0 : v % 4 === 2)) xt.push(v);
  const f = frame(W2, H2, m, [0, X1], [0, 2 * k.M * 1.04], {xt, xfmt: tick}), yM = f.sy(k.M), small = 'class="lbl muted" style="font-size:10.5px"';
  let sv = '';
  for (let i = 0; i < EGK * 2; i++) sv += `<rect x="${f.sx(1 + 4 * i)}" y="${m.t}" width="${f.sx(3 + 4 * i) - f.sx(1 + 4 * i)}" height="${H2 - m.t - m.b}" style="fill:var(--muted);fill-opacity:.07"/>`;
  for (let j = 0; j < NL; j++) E.out.forEach((C, w) => { const d = path(C.map(p => [xs(j, p[3]), p[4]]), f.sx, f.sy);
    sv += `<path d="${d}L${f.sx(xs(j, 0)).toFixed(1)},${yM.toFixed(1)}Z" style="fill:var(--c${w + 1});fill-opacity:.16;stroke:none"/>`; });
  { const r0 = E.out[0][0][4], r1 = E.out[1][0][4]; for (let i = 0; i <= NL / 2; i++) sv += `<line x1="${f.sx(4 * i)}" x2="${f.sx(4 * i)}" y1="${f.sy(r0)}" y2="${f.sy(r1)}" style="stroke:var(--ink);stroke-opacity:.45;stroke-width:1.2"/>`; }   // the equator, ring to outer equator: where the reflection acts
  sv += `<line x1="${m.l}" x2="${W2 - m.r}" y1="${yM}" y2="${yM}" style="stroke:var(--muted);stroke-dasharray:4 3"/><text x="${m.l + 6}" y="${yM - 5}" ${small}>r = M, fixed by the flip</text>`;
  for (let i = 0; i < 2 * EGK; i++){ if (4 * ppu >= 24) sv += `<text x="${f.sx(2 + 4 * i)}" y="${m.t - 8}" text-anchor="middle" ${small}>flip</text>`; if (i && 4 * ppu >= 40) sv += `<text x="${f.sx(4 * i)}" y="${m.t - 8}" text-anchor="middle" ${small}>reflect</text>`; }
  const route = sa => { const out = []; for (let j = 0; j < NL; j++){ const C = E.out[sa ? SURF_A[j % 4] : 1 - SURF_A[j % 4]], seq = j % 2 ? C.slice().reverse() : C; out.push(seq.map(p => [f.sx(xs(j, p[3])), f.sy(p[4])])); } return out; };
  const RA = route(1), RB = route(0), pd = R => R.flat().map((q, i) => (i ? 'L' : 'M') + q[0].toFixed(1) + ',' + q[1].toFixed(1)).join('');
  sv += `<path d="${pd(RB)}" style="fill:none;stroke:var(--equiv);stroke-width:2.4;stroke-linejoin:round"/><path d="${pd(RA)}" style="fill:none;stroke:var(--live);stroke-width:2.4;stroke-linejoin:round"/>`;
  for (let i = 0; i < 2 * EGK; i++) sv += `<circle cx="${f.sx(2 + 4 * i)}" cy="${yM}" r="4" style="fill:var(--ink)"/>`;
  sv += ['A', 'B'].map(w => `<circle id="egw${w}" r="6.5" style="fill:var(${w === 'A' ? '--live' : '--equiv'});stroke:var(--panel);stroke-width:2"/><text id="egw${w}t" class="lbl" style="font-size:12px;font-weight:700;fill:var(${w === 'A' ? '--live' : '--equiv'});paint-order:stroke;stroke:var(--panel);stroke-width:3">${w}</text>`).join('');
  b.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + sv + `</svg>`; EGW.R = {A: RA, B: RB}; placeWalkers();
  $('ergo2-cap').textContent = `r against the angle travelled, wound ${EGK} time${EGK > 1 ? 's' : ''} round the loop. Walker A starts at its home, the outer equator (r = 2M); walker B at its home, the ring (r = 0). Both run from the equator through the pole (real angles) into imaginary angles (shaded) up to the touch. There they meet at r = M and the flip trades their surfaces, so each comes back along the other's surface and arrives at the other's home. At the equator the reflection takes north to south, and the next passage brings each walker home. The steps alternate, flip at every touch and reflection at every equator, and since a leg run back is drawn mirrored, the two paths cross into a chain of triangles, forth ▷ and back ◁. A's way to B's home, followed by B's way to A's home reflected through the equator, is one turn of the cycle on the torus. The flip slider applies the same flip to everything: halfway it lays the triangles flat on r = M, and at the end A starts from B's home.`;
  $('ergo-note').innerHTML = `Rung D = ${EGD.toFixed(1)}: M = D/4 = ${k.M.toFixed(3)}, a = √(D − 1)/2 = ${k.a.toFixed(3)}. At real angles the outer surface runs from r = 2M at the equator to r₊ at the pole and the inner one from the ring at r = 0 to r₋; past the pole, at the angle iy, both move toward r = M and meet at y = ${E.ys.toFixed(4)} = ½ log ${(k.rp / k.rm).toFixed(2)}.
    The drawing puts the imaginary part of ρ = √(r² + a²) sin θ on its own axis. An illustration computed here from the formulas in the intake notes, not a receipt.`; drawErgoTorus(E); renderTouchD(); }
// how the two ergospheres touch: the bridge past the pole (imaginary angles) in the drawing plane (Im ρ, z) = (√(r² + a²) sinh y, r cosh y), with y = ys − t²,
// the outer surface for t > 0 and the inner for t < 0; the common tangent and the osculating circle at the touch (finite differences in t), and the tangent's
// angle and the bend κ·M against D. The same formulas as the quick test intake/raw/plans_2026-11-07/kerr_complex_time/scratch/touch_vs_D.py.
function touchGeom(D){ const k = kerrOf(D), M = k.M, a = k.a, ys = Math.acosh(M / a);
  const X = t => { const y = ys - t * t, r = M + (t < 0 ? -1 : 1) * Math.sqrt(Math.max(0, M * M - a * a * Math.cosh(y) ** 2)); return [Math.sqrt(r * r + a * a) * Math.sinh(y), r * Math.cosh(y)]; };
  const H = 1e-3, q0 = X(-H), q1 = X(0), q2 = X(H), x1 = [(q2[0] - q0[0]) / (2 * H), (q2[1] - q0[1]) / (2 * H)], x2 = [(q2[0] - 2 * q1[0] + q0[0]) / H ** 2, (q2[1] - 2 * q1[1] + q0[1]) / H ** 2];
  const L = Math.hypot(x1[0], x1[1]), kap = Math.abs(x1[0] * x2[1] - x1[1] * x2[0]) / L ** 3, T = [x1[0] / L, x1[1] / L], dn = x2[0] * T[0] + x2[1] * T[1], Nv = [x2[0] - dn * T[0], x2[1] - dn * T[1]], Nl = Math.hypot(Nv[0], Nv[1]);
  return {k, M, a, ys, X, P: q1, T, N: [Nv[0] / Nl, Nv[1] / Nl], kap, phi: Math.atan2(T[0], T[1]) * 180 / Math.PI}; }
const TOUCHD = (() => { const out = []; for (let D = 2.2; D <= 32.0001; D += 0.05){ const g = touchGeom(D); out.push([D, g.phi, Math.log10(g.kap * g.M)]); } return out; })();
function renderTouchD(){ const G = touchGeom(EGD), {M, ys} = G, k = G.k;
  const box = $('c-etz'), W = Math.max(260, box.clientWidth), H = Math.round(Math.min(W, 380)), pad = 34, n = 120;
  const outer = [], inner = []; for (let i = 0; i <= n; i++){ const t = Math.sqrt(ys) * i / n; outer.push(G.X(t)); inner.push(G.X(-t)); }
  const pts = outer.concat(inner), xs = pts.map(p => p[0]), zs = pts.map(p => p[1]), x0 = Math.min(0, ...xs), x1 = Math.max(...xs), z0 = Math.min(...zs), z1 = Math.max(...zs);
  const S = Math.min((W - 2 * pad) / Math.max(1e-9, x1 - x0), (H - 2 * pad) / Math.max(1e-9, z1 - z0)), cx = (W - S * (x1 - x0)) / 2, cz = (H + S * (z1 - z0)) / 2;
  const sx = v => cx + S * (v - x0), sz = v => cz - S * (v - z0), pl = A => A.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sz(p[1]).toFixed(1)).join('');
  const P = G.P, Lt = 0.6 * Math.max(x1 - x0, z1 - z0), R = 1 / G.kap, C = [P[0] + R * G.N[0], P[1] + R * G.N[1]];
  box.innerHTML = `<svg viewBox="0 0 ${W} ${H}"><defs><clipPath id="etzc"><rect x="0" y="0" width="${W}" height="${H}"/></clipPath></defs><g clip-path="url(#etzc)">`
    + `<line x1="${sx(0)}" x2="${sx(0)}" y1="${pad / 2}" y2="${H - pad / 2}" style="stroke:var(--muted);stroke-opacity:.5;stroke-dasharray:3 4"/>`
    + `<circle cx="${sx(C[0])}" cy="${sz(C[1])}" r="${S * R}" style="fill:none;stroke:var(--muted);stroke-dasharray:4 4;stroke-opacity:.8"/>`
    + `<line x1="${sx(P[0] - Lt * G.T[0])}" y1="${sz(P[1] - Lt * G.T[1])}" x2="${sx(P[0] + Lt * G.T[0])}" y2="${sz(P[1] + Lt * G.T[1])}" style="stroke:var(--live);stroke-width:1.6"/>`
    + `<path d="${pl(outer)}" style="fill:none;stroke:var(--c1);stroke-width:2.4"/><path d="${pl(inner)}" style="fill:none;stroke:var(--c2);stroke-width:2.4"/>`
    + `<circle cx="${sx(P[0])}" cy="${sz(P[1])}" r="5" style="fill:var(--ink)"/></g>`
    + `<text x="${sx(0) + 6}" y="${sz(outer[n][1]) - 6}" class="lbl muted" style="font-size:10.5px">pole, r₊ = ${k.rp.toFixed(2)}</text><text x="${sx(0) + 6}" y="${sz(inner[n][1]) + 14}" class="lbl muted" style="font-size:10.5px">pole, r₋ = ${k.rm.toFixed(2)}</text>`
    + `<text x="${sx(P[0]) + 8}" y="${sz(P[1]) - 8}" class="lbl" style="font-size:11px;font-weight:600">touch, r = M</text></svg>`;
  const mini = (id, idx, yr, yt, label, mark) => { const b = $(id), W2 = Math.max(240, b.clientWidth), H2 = 165, m = {l: 40, r: 10, t: 18, b: 26};
    const f = frame(W2, H2, m, [2.2, 32], yr, {yt, xt: [4, 8, 12, 16, 20, 24, 28, 32]}), cur = idx === 1 ? G.phi : Math.log10(G.kap * M);
    b.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + (mark || '') + `<text x="${m.l + 4}" y="${m.t - 6}" class="lbl muted" style="font-size:10.5px">${label}</text>`
      + `<path d="${path(TOUCHD.map(r => [r[0], r[idx]]), f.sx, f.sy)}" style="fill:none;stroke:var(--accent);stroke-width:2"/>`
      + `<line x1="${f.sx(EGD)}" x2="${f.sx(EGD)}" y1="${m.t}" y2="${H2 - m.b}" style="stroke:var(--muted);stroke-dasharray:3 3"/><circle cx="${f.sx(EGD)}" cy="${f.sy(cur)}" r="4.5" style="fill:var(--live)"/></svg>`; return f; };
  { const f = mini('c-etd1', 1, [0, 48], [0, 15, 30, 45], 'φ: the common tangent\'s angle from the axis, degrees, against D', '');
    $('c-etd1').querySelector('svg').insertAdjacentHTML('afterbegin', `<line x1="40" x2="${f.sx(32)}" y1="${f.sy(45)}" y2="${f.sy(45)}" style="stroke:var(--muted);stroke-dasharray:5 4"/>`); }
  mini('c-etd2', 2, [-2, 1.5], [-2, -1, 0, 1], 'log₁₀ κM: how sharply the joined loop bends at the touch, against D', '');
  const c = Math.sqrt(EGD * (EGD - 2) / 8);
  $('etch-cap').textContent = `Left, at rung D = ${EGD.toFixed(1)}: the two ergospheres past the pole, from the poles (r₊ = ${k.rp.toFixed(2)} and r₋ = ${k.rm.toFixed(2)}, at y = 0) to the touch (r = M at y = ${ys.toFixed(4)} = ½ log(D − 1)), in the drawing plane (Im ρ, z) of the loop above. They arrive with one tangent: the two surfaces kiss, they do not cross at an angle. Near the touch r± − M ≈ ± c √(y* − y) with c = √(D(D − 2)/8) = ${c.toFixed(3)}, so they close in on each other like the two halves of a parabola on its side. The common tangent is at φ = ${G.phi.toFixed(2)}° from the axis (tan φ = (D − 2)/√(D² + 4D − 4)), and the joined loop bends there with radius ${(1 / G.kap).toFixed(3)} = ${(1 / (G.kap * M)).toFixed(2)} M. Right, against D: as D grows the gap at the pole r₊ − r₋ = (D − 2)/2 opens (r₋ stays at ½), the tangent turns from the axis toward 45°, and the join flattens, κM falling from 15 at D = 2.2 through 1.5 at D = 4 to 0.022 at D = 32. Computed here from the formulas of ergo_mirror and ergo_touch (intake); the curvature and the angle belong to this drawing plane, the kiss (one tangent) to the surfaces. A picture of the definitions and a quick test, not a receipt.`; }
// the torus as a schematic: across the tube is r (measured from r = M), up the tube is the angle travelled (real, then imaginary), round the axis is φ
const EGT = {yaw: 0.6, pitch: 0.8}; let EGK = 2, EGDRUN = 0;
function drawErgoTorus(E){ const M = E.k.M, {g, W} = setupCanvas('w-etor', 'c-etor', ergoCap()), c = W / 2, P = proj3(EGT), hz = 0.8, R0 = 2.2, top = Math.PI / 2 + E.ys;
  const pt = (p, w, sgn) => [(p[4] - M) / M, sgn * (p[5] ? Math.PI / 2 + (p[3] - 1) * E.ys : p[3] * Math.PI / 2), w], thin = C => C.filter((_, i) => i % 3 === 0 || i === C.length - 1), o = thin(E.out[0]), n = thin(E.out[1]);
  const loop = o.map(p => pt(p, 0, 1)).concat(n.slice().reverse().map(p => pt(p, 1, 1)), n.map(p => pt(p, 1, -1)), o.slice().reverse().map(p => pt(p, 0, -1)));   // outer north, inner north back, inner south, outer south back
  const S = (c - 16) / Math.max(R0 + 1.05, hz * top * 1.05), to = (q, ph) => { const rho = R0 + q[0], v = P(rho * Math.cos(ph), rho * Math.sin(ph), hz * q[1]); return [c + S * v[0], c - S * v[1]]; }, cols = [css('--c1'), css('--c2')];
  g.lineWidth = 1; g.globalAlpha = 0.5;
  for (let a = 0; a < 28; a++){ const ph = TAU * a / 28; for (let j = 0; j < loop.length; j++){ const A = loop[j], p = to(A, ph), q = to(loop[(j + 1) % loop.length], ph); g.strokeStyle = cols[A[2]]; g.beginPath(); g.moveTo(p[0], p[1]); g.lineTo(q[0], q[1]); g.stroke(); } }
  for (let j = 0; j < loop.length; j += 6){ g.strokeStyle = cols[loop[j][2]]; g.beginPath(); for (let a = 0; a <= 60; a++){ const p = to(loop[j], TAU * a / 60); a ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke(); }
  g.globalAlpha = 1; g.strokeStyle = css('--ink'); g.lineWidth = 2; for (const sgn of [1, -1]){ g.beginPath(); for (let a = 0; a <= 60; a++){ const p = to([0, sgn * top, 0], TAU * a / 60); a ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke(); }
  g.strokeStyle = css('--live'); g.lineWidth = 2.6; g.lineJoin = 'round'; g.beginPath(); const NT = loop.length * EGK; for (let j = 0; j <= NT; j++){ const p = to(loop[j % loop.length], TAU * j / NT); j ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]); } g.stroke();
  const lg = Math.log(E.k.rp / E.k.rm); $('egkv').textContent = EGK;
  $('etor-cap').textContent = `A schematic. Across the tube is r, with the outer ergosphere on the outside, the inner on the inside and r = M on the top and bottom circles; up the tube is the angle, real and then imaginary; round the axis is the Kerr angle φ. The flip turns the tube inside out about the two fixed circles. Raising D lengthens the imaginary part, so the torus grows taller. The cycle passes a pole ${2 * EGK} times. Each passage, out along one surface's bridge and back along the other's, covers the imaginary angle log(D − 1) = ${lg.toFixed(4)}, the full width of a window of level D − 1; over the whole cycle that is ${(2 * EGK * lg).toFixed(4)}.`; }
$('egk').addEventListener('input', e => { EGK = +e.target.value; renderErgo(); });
$('egwalk').addEventListener('click', () => { if (EGW.run){ cancelAnimationFrame(EGW.run); EGW.run = 0; $('egwalk').textContent = 'Walk'; return; } $('egwalk').textContent = 'Stop'; const t0 = performance.now(), T0 = EGW.T;
  const step = now => { EGW.T = T0 + (now - t0) / 1400; placeWalkers(); EGW.run = requestAnimationFrame(step); }; EGW.run = requestAnimationFrame(step); });
$('egdplay').addEventListener('click', () => { if (EGDRUN){ cancelAnimationFrame(EGDRUN); EGDRUN = 0; $('egdplay').textContent = 'Play the dimension'; return; } $('egdplay').textContent = 'Stop'; const t0 = performance.now();
  const step = now => { const s = ((now - t0) / 9000) % 2, e = 0.5 - 0.5 * Math.cos(Math.PI * s); EGD = Math.round((2.2 + 29.8 * e * e) * 10) / 10; $('egd').value = EGD; renderErgo(); EGDRUN = requestAnimationFrame(step); }; EGDRUN = requestAnimationFrame(step); });
{ const wrap = $('w-etor'); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: EGT.yaw, pitch: EGT.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; EGT.yaw = drag.yaw + (e.clientX - drag.x) * 0.01; EGT.pitch = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); renderErgo(); });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }
function renderErgoFacts(){ const im = n => `<span class="mono" style="font-size:11.5px">${n}</span> <span class="badge b-missing">intake</span>`;
  $('ergo-facts').innerHTML = `<div>In <span class="mono">intake/raw/plans_2026-11-07/kerr_complex_time</span> (not in the DAG): ${im('ergo_mirror')} the two ergosurfaces r = M ± √(M² − a²cos²θ) add to 2M, so the flip swaps them as it swaps the horizons, and at the poles they are the horizons.</div>
    <div>${im('ergo_touch')} at the imaginary angle θ = iy with y = ½ log(r₊/r₋), a cosh y = M and both surfaces sit at r = M, the fixed point of the flip.</div>
    <div>${im('foldKerr_touch')} for the fold rung D that angle is ½ log(D − 1), the half-width of a level-(D − 1) window.</div>`; }
$('egd').addEventListener('input', e => { EGD = +e.target.value; renderErgo(); });
$('egu').addEventListener('input', e => { EGU = +e.target.value; renderErgo(); });
$('egplay').addEventListener('click', () => { cancelAnimationFrame(EGRUN); const u0 = EGU, u1 = EGU > 0.5 ? 0 : 1, t0 = performance.now();
  const step = now => { const s = Math.min(1, (now - t0) / 2600), e = 0.5 - 0.5 * Math.cos(Math.PI * s); EGU = u0 + (u1 - u0) * e; $('egu').value = EGU; renderErgo(); if (s < 1) EGRUN = requestAnimationFrame(step); }; EGRUN = requestAnimationFrame(step); });
{ const wrap = $('w-ergo'); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: EGV.yaw, pitch: EGV.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; EGV.yaw = drag.yaw + (e.clientX - drag.x) * 0.01; EGV.pitch = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); renderErgo(); });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }

// ---------- the torus that doubles: ym_gap's TraceDoubling, computed on the 2D Ising torus as a stand-in ----------
// Kaufman's formula for the n × w torus at K below critical, with γ(φ) = acosh(cosh 2K coth 2K − cos φ):
//   log Z = n w f + n J(w) + log(1 + ε),  f = ½ log(2 sinh 2K) + (1/2π)∫₀^π γ,  J(w) = (1/π)∫₀^π log(1 + e^(−wγ)),
// ε the weight of everything above the top eigenvalue. The area term n w f cancels in p, q and Δ; it is used only in the check against
// the direct sum. Every other term is a sum of small terms of one sign, so nothing is lost to rounding.
const YTV = {yaw: 0.5, pitch: 0.95}, YTM = 1600; let YTK = 0.3, YTN = 12, YTD = 0, YTS = 0, YTRUN = 0, YTG = null, YTCHK = null;
function ytGrid(K){ if (YTG && YTG.K === K) return YTG; const c = Math.cosh(2 * K) / Math.tanh(2 * K), g = new Float64Array(YTM + 1); let I = 0;
  for (let i = 0; i <= YTM; i++){ g[i] = Math.acosh(Math.max(1, c - Math.cos(Math.PI * i / YTM))); I += (i === 0 || i === YTM ? 0.5 : 1) * g[i]; }
  return YTG = {K, c, g, f: 0.5 * Math.log(2 * Math.sinh(2 * K)) + 0.5 * I / YTM}; }
function isingTorus(K, n, w){ const G = ytGrid(K), ga = j => Math.acosh(Math.max(1, G.c - Math.cos(Math.PI * j / w)));
  let J = 0, A = 0; for (let i = 0; i <= YTM; i++){ const x = Math.exp(-w * G.g[i]), h = i === 0 || i === YTM ? 0.5 : 1; J += h * Math.log1p(x); A += h * Math.atanh(x); }
  J /= YTM; A *= 2 / YTM;   // J(w), and half the difference between the two sectors' ground energies
  let l1 = 0, l2 = 0, l3 = 0, l4 = 0;
  for (let k = 1; k <= w; k++){ const xo = Math.exp(-n * ga(2 * k - 1)), xe = Math.exp(-n * ga(2 * k - 2)); l1 += Math.log1p(xo); l2 += Math.log1p(-xo); l3 += Math.log1p(xe); l4 += Math.log1p(-xe); }
  const eps = 0.5 * (Math.expm1(l1) + Math.expm1(l2)) + Math.exp(-n * A) * 0.5 * (Math.expm1(l3) - Math.expm1(l4)), L = n * J + Math.log1p(eps);
  return {L, eps, m: G.g[0], full: n * w * G.f + L}; }
function ytCheck(){ if (YTCHK !== null) return YTCHK; let worst = 0;   // the formula against the sum over all spin configurations, on small tori
  for (const [n, w] of [[2, 2], [2, 3], [3, 2], [3, 3], [3, 4], [4, 3], [4, 4]]){ const N = n * w, cnt = new Float64Array(4 * N + 1), nb = [];
    for (let i = 0; i < n; i++) for (let j = 0; j < w; j++){ const a = i * w + j; nb.push(a, ((i + 1) % n) * w + j, a, i * w + (j + 1) % w); }
    for (let s = 0; s < 1 << N; s++){ let e = 0; for (let b = 0; b < nb.length; b += 2) e += ((s >> nb[b] ^ s >> nb[b + 1]) & 1) ? -1 : 1; cnt[e + 2 * N]++; }
    for (const K of [0.15, 0.3, 0.42]){ let Z = 0; for (let e = 0; e <= 4 * N; e++) Z += cnt[e] * Math.exp(K * (e - 2 * N)); worst = Math.max(worst, Math.abs(Math.log(Z) - isingTorus(K, n, w).full)); } }
  return YTCHK = worst; }
// The torus of side 2N with its lattice, cut by the seams into four patches of side N. While a doubling runs (YTS from 0 to 1) the whole
// torus shrinks into one patch of the next one.
function drawYT(){ const {g, W} = setupCanvas('w-yt', 'c-yt', 520), c = W / 2, P = proj3(YTV), N = YTN * 2 ** YTD, R = 1.5, r = 0.62, S = (c - 12) / (R + r), c1 = css('--c1'), c2 = css('--c2'), ink = css('--ink');
  const e = YTS * YTS * (3 - 2 * YTS), f = 1 + e, st = 2 ** Math.max(0, Math.ceil(Math.log2(N / 48) - 1e-9)), fade = 4 * N / st > 96, da = TAU * st / (2 * N * f), nl = Math.ceil(TAU / da - 1e-9);
  const B = new Map(), cut = [0, Math.PI / f, TAU / f, TAU].filter((v, i, A) => !i || v - A[i - 1] > 1e-9);
  const seg = (dir, u, v0, v1, col, al, lw) => { if (al < 0.02 || v1 - v0 < 1e-9) return; const key = col + al.toFixed(2) + lw; let b = B.get(key); if (!b) B.set(key, b = {col, al, lw, fr: new Path2D(), bk: new Path2D()});
    const n = Math.max(1, Math.ceil((v1 - v0) / TAU * (dir ? 72 : 32))); let p0 = null;
    for (let i = 0; i <= n; i++){ const v = v0 + (v1 - v0) * i / n, a = dir ? v : u, t = dir ? u : v, rho = R + r * Math.cos(t), q = P(rho * Math.cos(a), rho * Math.sin(a), r * Math.sin(t)), p = [c + S * q[0], c - S * q[1]];
      if (p0){ const vm = v - (v1 - v0) / (2 * n), am = dir ? vm : u, tm = dir ? u : vm, path = P(Math.cos(tm) * Math.cos(am), Math.cos(tm) * Math.sin(am), Math.sin(tm))[2] < 0 ? b.fr : b.bk; path.moveTo(p0[0], p0[1]); path.lineTo(p[0], p[1]); }
      p0 = p; } };
  const em = (a, t) => (1 - e) * (a < Math.PI / f && t < Math.PI / f) + e * (a < TAU / f && t < TAU / f);
  for (let i = 0; i < nl; i++){ const u = i * da, od = fade && i % 2 ? 1 - e : 1;
    for (let k = 0; k + 1 < cut.length; k++){ const mid = (cut[k] + cut[k + 1]) / 2; seg(0, u, cut[k], cut[k + 1], c1, od * (0.2 + 0.65 * em(u, mid)), 1); seg(1, u, cut[k], cut[k + 1], c2, od * (0.2 + 0.65 * em(mid, u)), 1); } }
  for (const dir of [0, 1]){ seg(dir, 0, 0, TAU / f, ink, 1, 2.2); seg(dir, 0, TAU / f, TAU, ink, e, 2.2); seg(dir, TAU / f, 0, TAU / f, ink, e > 0 ? 1 : 0, 2.2); seg(dir, TAU / f, TAU / f, TAU, ink, e, 2.2); seg(dir, Math.PI / f, 0, TAU / f, ink, 1 - e, 2.2); }
  g.lineCap = 'round'; for (const side of ['bk', 'fr']) for (const b of B.values()){ g.strokeStyle = b.col; g.lineWidth = b.lw; g.globalAlpha = b.al * (side === 'bk' ? 0.3 : 1); g.stroke(b[side]); }
  g.globalAlpha = 1; }
function renderYT(){ const K = YTK, kmax = 5, LO = -40, Ls = [], D = []; for (let k = 0; k <= kmax + 2; k++){ const n = YTN * 2 ** k; Ls.push(isingTorus(K, n, n).L); }
  for (let k = 0; k <= kmax + 1; k++) D.push(4 * Ls[k] - Ls[k + 1]);
  const k0 = D.slice(0, kmax + 1).findIndex(v => v <= 1 / 1024), N = YTN * 2 ** YTD, a = isingTorus(K, N, N), b = isingTorus(K, 2 * N, N), p = 2 * Math.log1p(a.eps) - Math.log1p(b.eps);
  const fe = v => v > 0 ? v.toExponential(2) : 'under 1e−300', st = 2 ** Math.max(0, Math.ceil(Math.log2(N / 48) - 1e-9)), holds = k0 >= 0 && D[k0 + 1] <= 64 * D[k0] ** 2, chk = ytCheck();
  $('ytkv').textContent = K.toFixed(3); $('ytnv').textContent = YTN; $('ytdbl').disabled = YTD >= kmax;
  $('yt-stats').innerHTML = [[fe(D[YTD]), `Δ at the box of side ${N}: four separate tori against the one of side ${2 * N}`], [fe(p), 'p at that box: what joining two copies in time costs, −log Σ tᵢ²'],
    [k0 < 0 ? 'none up to ' + YTN * 2 ** kmax : 'side ' + YTN * 2 ** k0, 'the first of these boxes with Δ ≤ 2⁻¹⁰'],
    [k0 < 0 ? '—' : holds ? 'holds' : 'fails', k0 < 0 ? 'Δ(2n, 2n) ≤ 64 Δ(n, n)², the step of the recursion' : `Δ(2n, 2n) ≤ 64 Δ(n, n)² from that box: ${fe(D[k0 + 1])} against ${fe(64 * D[k0] ** 2)}`],
    [a.m.toFixed(4), 'this model’s own gap per time step in infinite volume, 1 / correlation length'],
    [k0 < 0 ? '—' : (Math.LN2 / (YTN * 2 ** k0)).toFixed(4), 'the gap per time step the Lean statement would give from that box, log 2 / n']].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('yt-cap').textContent = `The torus of side ${2 * N}, cut by the bold seams into four patches of side ${N}; one patch is drawn stronger. Δ at the box of side ${N} compares four separate tori, each a patch closed up on itself, with this one. ${st > 1 ? `One lattice line in ${st} is drawn. ` : ''}Doubling shrinks this whole torus into one patch of the next. Drag to turn.`;
  drawYT();
  const bx = $('c-ytd'), W = Math.max(260, bx.clientWidth), H = 300, m = {l: 44, r: 12, t: 10, b: 30}, lg = v => v > 0 ? Math.max(LO, Math.log10(v)) : LO, th = Math.log10(1 / 1024);
  const fr = frame(W, H, m, [-0.3, kmax + 0.3], [LO - 2, 1], {xt: [0, 1, 2, 3, 4, 5], xfmt: v => (YTN * 2 ** v) + '', yt: [-40, -30, -20, -10, 0], xlab: 'box side n = w'});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + fr.s + `<line x1="${m.l}" x2="${W - m.r}" y1="${fr.sy(th)}" y2="${fr.sy(th)}" style="stroke:var(--div-neg);stroke-dasharray:5 4"/><text x="${W - m.r - 4}" y="${fr.sy(th) - 5}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--div-neg)">2⁻¹⁰</text>`;
  if (k0 >= 0){ let d = ''; for (let k = k0; k <= kmax; k++){ const v = Math.log10(1 / 64) - 2 ** (k - k0) * Math.log10(2); d += (d ? 'L' : 'M') + fr.sx(k).toFixed(1) + ' ' + fr.sy(v).toFixed(1);
      s += `<rect x="${fr.sx(k) - 5}" y="${fr.sy(v) - 5}" width="10" height="10" style="fill:none;stroke:var(--muted);stroke-width:1.5" data-tip="${esc('Lean bound at side ' + YTN * 2 ** k + ': ' + (10 ** v).toExponential(2))}"/>`; }
    s += `<path d="${d}" style="fill:none;stroke:var(--muted);stroke-dasharray:3 3"/>`; }
  s += `<path d="${D.slice(0, kmax + 1).map((v, k) => (k ? 'L' : 'M') + fr.sx(k).toFixed(1) + ' ' + fr.sy(lg(v)).toFixed(1)).join('')}" style="fill:none;stroke:var(--c1);stroke-opacity:.45"/>`;
  D.slice(0, kmax + 1).forEach((v, k) => { const off = !(v > 0) || Math.log10(v) < LO; s += `<circle cx="${fr.sx(k)}" cy="${fr.sy(lg(v))}" r="${k === YTD ? 7 : 4.5}" style="fill:${off ? 'none' : 'var(--c1)'};stroke:var(--c1);stroke-width:1.5" data-tip="${esc('side ' + YTN * 2 ** k + ': Δ ' + fe(v))}"/>`; });
  bx.innerHTML = s + '</svg>';
  $('yt-note').innerHTML = `The stand-in is exact: Kaufman's formula for the Ising torus, arranged so that its small terms are summed directly and nothing is lost to rounding. It was checked in this browser when the page loaded,
    against the direct sum over all spin configurations on the seven tori from 2 × 2 to 4 × 4, at three couplings: the largest difference in log Z was ${chk.toExponential(1)}. These numbers are computed here and are not receipts. Dots under 10⁻⁴⁰ sit hollow on the bottom edge.
    The Ising model is not Yang–Mills. It is here because its transfer matrix is finite with positive eigenvalues in both directions, the setting of <span class="mono">TraceConcentration.lean</span>, so every quantity of the recursion can be seen.
    For the Wilson lattice measure, the identification of the partition functions with such traces and the one number Δ ≤ 2⁻¹⁰ at a box of fixed physical size are open. The gap is not proved.`; }
function renderYTFacts(){ const im = n => `<span class="mono" style="font-size:11.5px">${n}</span>`;
  $('yt-facts').innerHTML = `<div>Two files copied from <span class="mono">new-physics/ym_gap</span> into <span class="mono">intake/raw/plans_2026-11-15/ym_krein_pencil/</span>: <span class="mono">TraceDoubling.lean</span> and <span class="mono">TraceConcentration.lean</span> <span class="badge b-missing">intake, not in the DAG</span>. The folder's notes record that both compile at this repository's pin on the standard axioms.</div>
    <div>${im('Spectrum.Z_sq_sub_Z_two_mul')}, ${im('Spectrum.exp_p_sub_one')}: Z(n)² is the trace on two copies and Z(2n) the trace with the swap of the copies inserted, since two sheets of period n joined crosswise are one sheet of period 2n; e<sup>p</sup> − 1 is the swap-odd trace over the swap-twisted trace.</div>
    <div>${im('Spectrum.p_nonneg')}, ${im('Spectrum.p_double_le')}, ${im('Spectrum.ratio_pow_le')}: for finitely many eigenvalues λᵢ ≥ 0 with a largest positive one, p ≥ 0; p(2n) ≤ 4 p(n)² once p(n) ≤ 1/4; and then every other eigenvalue has (λⱼ / λ₁)ⁿ ≤ 2 p(n).</div>
    <div>${im('delta_add_area')}: adding c · n · w to log Z does not change Δ. ${im('Positivity')}: the hypothesis that p and q are nonnegative and that each, once at most 1/4, at most squares (times 4) when its own direction is doubled.</div>
    <div>${im('delta_double')}: under it, Δ(n, w) ≤ 2⁻¹⁰ gives Δ(2n, 2w) ≤ 64 Δ(n, w)². ${im('delta_iterate')}: then Δ(2ᵏn, 2ᵏw) ≤ (1/64)(1/2)^(2ᵏ).</div>
    <div>${im('gap_of_delta')}: if also the ratio r of the second eigenvalue to the first satisfies rⁿ ≤ 2p whenever p ≤ 1/4, and Δ(n, n) ≤ 2⁻¹⁰, then r ≤ e<sup>−log 2 / n</sup> at every space period 2ᵏn.</div>`; }
$('ytk').addEventListener('input', e => { YTK = +e.target.value; renderYT(); });
$('ytn').addEventListener('input', e => { YTN = +e.target.value; YTRUN++; YTS = 0; renderYT(); });
$('ytdbl').addEventListener('click', () => { if (YTS > 0 || YTD >= 5) return; const id = ++YTRUN, t0 = performance.now();
  const tick = t => { if (id !== YTRUN) return; YTS = Math.min(1, Math.max(0, (t - t0) / 1500)); if (YTS < 1){ drawYT(); requestAnimationFrame(tick); } else { YTS = 0; YTD++; renderYT(); } }; requestAnimationFrame(tick); });
$('ytrst').addEventListener('click', () => { YTRUN++; YTS = 0; YTD = 0; renderYT(); });
{ const wrap = $('w-yt'); let drag = null;
  wrap.addEventListener('pointerdown', e => { drag = {x: e.clientX, y: e.clientY, yaw: YTV.yaw, pitch: YTV.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!drag) return; YTV.yaw = drag.yaw + (e.clientX - drag.x) * 0.01; YTV.pitch = Math.max(-1.5, Math.min(1.5, drag.pitch + (e.clientY - drag.y) * 0.01)); drawYT(); });
  wrap.addEventListener('pointerup', () => { drag = null; wrap.style.cursor = 'grab'; }); }

// ---------- our side of the doubling: the Hecke step at 2 on level 167 as a transfer operator ----------
// The eigenvalues and the exact traces of the powers come from the generator (the sealed matrix brandt167 and its weights); not receipts.
const YB = D.brandt, YBR = 2 * Math.SQRT2, YBMAX = 9; let YBK = 1, YBX = 2, YBRUN = 0;   // period n = 2^YBK; YBX is the exponent drawn
// The walk itself: the 15 curves joined by the steps of B (YB.B the sealed matrix, YB.mass its weights, YB.order a drawing order round the circle).
const YBN = 15, YBP = YB.B.map(r => r.map(x => x / 3)), YBM = YB.mass.reduce((a, b) => a + b, 0), YBPI = YB.mass.map(m => m / YBM), YBPOS = []; YB.order.forEach((v, k) => { YBPOS[v] = k; });
const ybMul = (X, Y) => X.map(r => Y[0].map((_, j) => r.reduce((s, x, k) => s + x * Y[k][j], 0)));
const YBPW = [YBP.map((r, i) => r.map((_, j) => +(i === j)))]; for (let r = 1; r <= 32; r++) YBPW.push(ybMul(YBPW[r - 1], YBP));   // (B/3)^r, r = 0..32: row h is the cloud after r steps from h
const YBP2 = [YBP]; for (let k = 1; k <= YBMAX; k++) YBP2.push(ybMul(YBP2[k - 1], YBP2[k - 1]));                                  // (B/3)^(2^k)
const ybBig = t => t.length <= 13 ? t : t[0] + '.' + t.slice(1, 4) + ' × 10^' + (t.length - 1), ybFe = v => v >= 1e-3 ? v.toFixed(4) : v.toExponential(2);
let YBH = 0, YBT = 0, YBF = 0, YBGRUN = 0, YBGPLAY = false;                                 // the cloud: its starting curve, the steps taken, the fraction of the step in flight
let YBH1 = YB.order[0], YBH2 = YB.order.find(v => v !== YB.order[0] && YBP[YB.order[0]][v] === 0 && YBPW[2][YB.order[0]][v] > 0) || YB.order[7], YBTURN = 0, YBWK = null, YBS = 1, YBHRUN = 0;   // the two walkers: their homes, whose home the next click moves, the sampled walks, the fraction of them drawn
function ybGeo(W){ const c = W / 2, R = W * 0.36, lr = W * 0.04, ang = v => -Math.PI / 2 + TAU * YBPOS[v] / YBN;
  return {c, R, lr, ang, xy: v => [c + R * Math.cos(ang(v)), c + R * Math.sin(ang(v))],
    at: (i, j, u, off) => { if (i === j){ const a = ang(i), b = a + Math.PI + TAU * u; return [c + (R + lr) * Math.cos(a) + lr * Math.cos(b), c + (R + lr) * Math.sin(a) + lr * Math.sin(b)]; }   // a step from a curve to itself runs round its ring
      const x = c + R * Math.cos(ang(i)), y = c + R * Math.sin(ang(i)), p = c + R * Math.cos(ang(j)), q = c + R * Math.sin(ang(j)), d = Math.hypot(p - x, q - y) || 1, o = off || 0; return [x + (p - x) * u - (q - y) / d * o, y + (q - y) * u + (p - x) / d * o]; }}; }
function ybBase(g, G, col, al){ g.lineCap = 'round'; g.strokeStyle = col; g.globalAlpha = al;
  for (let i = 0; i < YBN; i++){ const [x, y] = G.xy(i);
    if (YB.B[i][i] > 0){ g.beginPath(); g.arc(G.c + (G.R + G.lr) * Math.cos(G.ang(i)), G.c + (G.R + G.lr) * Math.sin(G.ang(i)), G.lr, 0, TAU); g.lineWidth = YB.B[i][i] > 1 ? 2.4 : 1; g.stroke(); }
    for (let j = 0; j < i; j++){ const m = Math.max(YB.B[i][j], YB.B[j][i]); if (!m) continue; const [p, q] = G.xy(j); g.beginPath(); g.moveTo(x, y); g.lineTo(p, q); g.lineWidth = m > 1 ? 2.4 : 1; g.stroke(); } }
  g.globalAlpha = 1; }
function ybLabels(g, G, col){ g.fillStyle = col; g.font = '10px system-ui, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; for (let v = 0; v < YBN; v++) g.fillText(v, G.c + (G.R + 2.6 * G.lr) * Math.cos(G.ang(v)), G.c + (G.R + 2.6 * G.lr) * Math.sin(G.ang(v))); }
function ybNode(ev, cvId){ const r = $(cvId).getBoundingClientRect(), G = ybGeo(r.width), x = ev.clientX - r.left, y = ev.clientY - r.top; let best = -1, bd = r.width * 0.08;
  for (let v = 0; v < YBN; v++){ const [p, q] = G.xy(v), d = Math.hypot(p - x, q - y); if (d < bd){ bd = d; best = v; } } return best; }
function drawYBG(){ const {g, W} = setupCanvas('w-ybg', 'c-ybg', 520), G = ybGeo(W), live = css('--live'), c1 = css('--c1'), mu = css('--muted'), ink = css('--ink'), q0 = YBPW[YBT][YBH], q1 = YBPW[Math.min(32, YBT + 1)][YBH], e = YBF * YBF * (3 - 2 * YBF), rad = m => W * 0.085 * Math.sqrt(m);
  ybBase(g, G, mu, 0.5);
  for (let v = 0; v < YBN; v++){ const [x, y] = G.xy(v), m = YBF > 0 ? q0[v] * Math.max(0, 1 - 3 * e) + q1[v] * Math.max(0, 3 * e - 2) : q0[v];   // in flight the mass leaves over the first third of the step and lands over the last
    if (m > 1e-6){ g.beginPath(); g.arc(x, y, rad(m), 0, TAU); g.fillStyle = live; g.globalAlpha = 0.9; g.fill(); g.globalAlpha = 1; }
    g.beginPath(); g.arc(x, y, rad(YBPI[v]), 0, TAU); g.strokeStyle = ink; g.lineWidth = 1.3; g.stroke();
    if (v === YBH){ g.beginPath(); g.arc(x, y, rad(YBPI[v]) + 5, 0, TAU); g.strokeStyle = c1; g.lineWidth = 2; g.stroke(); } }
  if (YBF > 0) for (let i = 0; i < YBN; i++) for (let j = 0; j < YBN; j++){ const f = q0[i] * YBP[i][j]; if (f < 1e-4) continue; const [x, y] = G.at(i, j, e, 0); g.beginPath(); g.arc(x, y, rad(f), 0, TAU); g.fillStyle = live; g.globalAlpha = 0.85; g.fill(); }
  g.globalAlpha = 1; ybLabels(g, G, mu); }
function renderYBG(){ const t = YBT, h = YBH, q = YBPW[t][h], d = Math.sqrt(q.reduce((s, x, j) => s + (x - YBPI[j]) ** 2 / YBPI[j], 0)), d0 = Math.sqrt(1 / YBPI[h] - 1), tr = YBPW[t].reduce((s, r, i) => s + r[i], 0) - 1;
  $('ybgt').textContent = t; $('ybgstep').disabled = t >= 32; $('ybgplay').textContent = YBGPLAY ? 'Pause' : 'Walk'; $('ybgplay').disabled = t >= 32;
  $('ybg-read').innerHTML = `After <b>${t}</b> step${t === 1 ? '' : 's'} from curve ${h}: back on it with chance <b>${ybFe(q[h])}</b>; its even share is ${YB.mass[h]}/${YBM} = ${YBPI[h].toFixed(4)}.<br>
    Distance from the even state, measured in the weights: <b>${ybFe(d)}</b>. The sealed bound λ² ≤ 8 allows at most (2√2/3)<sup>${t}</sup> of the starting ${d0.toFixed(3)}, which is ${ybFe(d0 * (YBR / 3) ** t)}.<br>
    Over all 15 starting curves the chances of being back add to Tr B<sup>${t}</sup>/3<sup>${t}</sup> = <b>${(1 + tr).toFixed(4)}</b>: 1 from the photon and ${(tr < 0 ? '−' : '') + ybFe(Math.abs(tr))} from the other 14 eigenvalues together.`;
  drawYBG(); }
function ybgStep(){ if (YBT >= 32 || YBF > 0) return; const id = ++YBGRUN; let t0 = null; YBF = 1e-6;
  const done = () => { YBF = 0; YBT++; renderYBG(); if (YBGPLAY) setTimeout(ybgPlay, 150); };
  const tick = t => { if (id !== YBGRUN) return; if (t0 === null) t0 = t; const u = Math.min(1, (t - t0) / 900); if (u < 1){ YBF = Math.max(1e-6, u); drawYBG(); requestAnimationFrame(tick); } else done(); };
  requestAnimationFrame(tick); setTimeout(() => { if (id === YBGRUN && t0 === null){ YBGRUN++; done(); } }, 500); }   // a page that is not being painted still takes the step
function ybgPlay(){ if (!YBGPLAY || YBF > 0) return; if (YBT >= 32){ YBGPLAY = false; renderYBG(); return; } ybgStep(); }
// Two walkers, n steps each. A walk is sampled uniformly among all walks of n steps from a to b, counted as B counts them: from x with r steps left,
// the next curve y is taken with weight B(x, y) · Bʳ⁻¹(y, b).
function ybWalk(a, b, n){ if (n > 32 || !(YBPW[n][a][b] > 0)) return null; const w = [a]; let x = a;
  for (let r = n; r >= 1; r--){ const wt = YBP[x].map((p, y) => p * YBPW[r - 1][y][b]); let u = Math.random() * wt.reduce((s, v) => s + v, 0), pick = -1; for (let y = 0; y < YBN; y++){ if (!(wt[y] > 0)) continue; pick = y; u -= wt[y]; if (u <= 0) break; } x = pick; w.push(x); }
  return w; }
function ybSample(){ const n = 2 ** YBK; YBWK = {n, home: [ybWalk(YBH1, YBH1, n), ybWalk(YBH2, YBH2, n)], swap: [ybWalk(YBH1, YBH2, n), ybWalk(YBH2, YBH1, n)]}; }
function drawYBH(){ const n = YBWK.n, live = css('--live'), c1 = css('--c1'), mu = css('--muted'), s = YBS * n;
  [['w-ybh1', 'c-ybh1', YBWK.home], ['w-ybh2', 'c-ybh2', YBWK.swap]].forEach(([wid, cid, ws]) => { const {g, W} = setupCanvas(wid, cid, 400), G = ybGeo(W); ybBase(g, G, mu, 0.4); g.lineJoin = 'round';
    ws.forEach((w, k) => { if (!w) return; g.strokeStyle = k ? c1 : live; g.lineWidth = 2; g.globalAlpha = n > 8 ? 0.5 : 0.85;   // each walker keeps to its own lane beside the line, so a step out and the step back show as two
      for (let i = 0; i < n && i < s; i++){ const u1 = Math.min(1, s - i), m = w[i] === w[i + 1] ? 24 : 1; g.beginPath(); for (let q = 0; q <= m; q++){ const [x, y] = G.at(w[i], w[i + 1], u1 * q / m, k ? 5.5 : 2.5); if (q) g.lineTo(x, y); else g.moveTo(x, y); } g.stroke(); } });
    g.globalAlpha = 1;
    for (let v = 0; v < YBN; v++){ const [x, y] = G.xy(v); g.beginPath(); g.arc(x, y, 4, 0, TAU); g.fillStyle = mu; g.fill(); }
    [[YBH1, live, 9], [YBH2, c1, 12.5]].forEach(([v, col, r]) => { const [x, y] = G.xy(v); g.beginPath(); g.arc(x, y, r, 0, TAU); g.strokeStyle = col; g.lineWidth = 2.5; g.stroke(); });
    ws.forEach((w, k) => { if (!w) return; const i = Math.min(n - 1, Math.floor(s)), [x, y] = G.at(w[i], w[i + 1], Math.min(1, s - i), k ? 5.5 : 2.5); g.beginPath(); g.arc(x, y, 5.5, 0, TAU); g.fillStyle = k ? c1 : live; g.fill(); });
    ybLabels(g, G, mu);
    if (!ws[0] || !ws[1]){ g.clearRect(G.c - 78, G.c - 22, 156, 40); g.fillStyle = mu; g.font = '12px system-ui, sans-serif'; (n > 32 ? [n + ' steps each:', 'too many to draw'] : ['no walk of ' + n + ' steps', 'joins these two homes']).forEach((t, i) => g.fillText(t, G.c, G.c - 10 + 17 * i)); } }); }
function renderYBH(){ const n = 2 ** YBK, Pn = YBP2[YBK], a = YBH1, b = YBH2, hm = Pn[a][a] * Pn[b][b], sw = Pn[a][b] * Pn[b][a], cur = YB.pw[YBK - 1], nxt = YB.pw[YBK], T = BigInt(cur.tr), rt = v => v >= 1000 ? v.toExponential(2) : v >= 10 ? v.toFixed(1) : v.toFixed(3);
  $('ybh-cap').innerHTML = `Walker 1 lives on curve ${a}, walker 2 on curve ${b}, and each takes ${n} steps. On the left each ends at its own home. On the right each ends at the other's, and gold followed by blue is one loop of ${2 * n} steps. The walks drawn are samples, picked at random among all the walks with these ends. The next click on a curve moves the home of walker ${YBTURN + 1}.`;
  $('ybh-read').innerHTML = `From these two homes: both come home with chance <b>${ybFe(hm)}</b>` + (sw > 0 ? `; they swap with chance <b>${ybFe(sw)}</b>, so coming home is <b>${rt(hm / sw)}</b> times as likely.` : `; they cannot swap, because no walk of ${n} steps joins these homes.`)
    + `<br>Over every pair of homes: <b>${ybBig((T * T).toString())}</b> ways for both to come home, (Tr Bⁿ)², against <b>${ybBig(nxt.tr)}</b> ways to swap, Tr B²ⁿ. Their ratio is e<sup>p(n)</sup> = <b>${cur.p >= 1e-3 ? Math.exp(cur.p).toFixed(4) : '1 + ' + cur.p.toExponential(2)}</b>.`;
  drawYBH(); }
function ybhGo(){ ybSample(); const id = ++YBHRUN, n = YBWK.n, dur = 900 + 100 * n; let t0 = null; YBS = YBWK.home[0] ? 0 : 1; renderYBH(); if (YBS) return;
  const tick = t => { if (id !== YBHRUN) return; if (t0 === null) t0 = t; YBS = Math.min(1, (t - t0) / dur); drawYBH(); if (YBS < 1) requestAnimationFrame(tick); };
  requestAnimationFrame(tick); setTimeout(() => { if (id === YBHRUN && t0 === null){ YBHRUN++; YBS = 1; drawYBH(); } }, 500); }   // a page that is not being painted shows the finished walks
function drawYBW(){ const bx = $('c-ybw'), W = Math.max(260, bx.clientWidth), H = 250, m = {l: 40, r: 10, t: 10, b: 26}, w = YB.ev.map(v => Math.exp(YBX * Math.log(Math.abs(v) / 3))), Z = w.reduce((a, b) => a + b, 0);
  const fr = frame(W, H, m, [-0.7, YB.ev.length - 0.3], [0, 1], {xt: [0], xfmt: () => 'photon', yt: [0, 0.25, 0.5, 0.75, 1]}), bw = (fr.sx(1) - fr.sx(0)) * 0.7;
  let s = `<svg viewBox="0 0 ${W} ${H}">` + fr.s;
  YB.ev.forEach((v, i) => { const t = w[i] / Z; s += `<rect x="${(fr.sx(i) - bw / 2).toFixed(1)}" y="${fr.sy(t).toFixed(1)}" width="${bw.toFixed(1)}" height="${Math.max(0.5, fr.sy(0) - fr.sy(t)).toFixed(1)}" style="fill:${i ? 'var(--c1)' : 'var(--live)'}" data-tip="${esc((i ? 'λ = ' + v.toFixed(4) : 'the photon, λ = 3') + ': share ' + (t < 1e-4 ? t.toExponential(2) : t.toFixed(4)))}"/>`; });
  bx.innerHTML = s + '</svg>'; }
function renderYB(){ const n = 2 ** YBK, cur = YB.pw[YBK - 1], nxt = YB.pw[YBK], ev = YB.ev, lam2 = Math.max(...ev.slice(1).map(Math.abs)), det = v => (8 - v * v) / 4;
  const fe = v => v >= 1e-3 ? v.toFixed(4) : v.toExponential(2), big = t => t.length <= 13 ? t : t[0] + '.' + t.slice(1, 4) + ' × 10^' + (t.length - 1);
  $('ybnv').textContent = n; $('ybdbl').disabled = $('ybdbl2').disabled = YBK >= YBMAX; YBX = n;
  if (!YBWK || YBWK.n !== n){ YBHRUN++; ybSample(); YBS = 1; } renderYBH(); renderYBG();
  const hold = cur.p <= 0.25 ? (nxt.p <= 4 * cur.p * cur.p ? 'holds' : 'fails') : '—';
  $('yb-stats').innerHTML = [[big(cur.tr), `Tr Bⁿ at n = ${n}: the closed walks of n steps, the partition function of time period n`],
    [fe(cur.s / (1 + cur.s)), 'the share of that trace off the photon'],
    [fe(cur.p), 'p(n) = 2 log Tr Bⁿ − log Tr B²ⁿ, from the exact traces'],
    [hold, cur.p <= 0.25 ? `p(2n) ≤ 4 p(n)²: ${fe(nxt.p)} against ${fe(4 * cur.p * cur.p)}` : 'p(2n) ≤ 4 p(n)² is stated once p(n) ≤ 1/4; not yet at this period'],
    [lam2.toFixed(4), `the largest |λ| off the photon; the sealed bound is 2√2 = ${YBR.toFixed(4)}`],
    [(3 - ev[1]).toFixed(4), 'the gap of H = 3 − B above the photon; the floor is (√2 − 1)² = 0.1716']].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('yb-cap').textContent = `The 15 eigenvalues' shares of Tr Bⁿ at period n = ${n}: the photon first, the rest in decreasing order of λ. Doubling the period squares every λⁿ, so the trace runs to the photon.`;
  drawYBW();
  const bb = $('c-ybband'), Wb = Math.max(260, bb.clientWidth), Hb = 250, mb = {l: 40, r: 10, t: 10, b: 30}, fb = frame(Wb, Hb, mb, [-3.3, 3.3], [-0.6, 2.2], {xt: [-3, -2, -1, 0, 1, 2, 3], yt: [0, 1, 2], xlab: 'eigenvalue λ of B₂(167)'});
  let sb = `<svg viewBox="0 0 ${Wb} ${Hb}">` + fb.s + `<rect x="${fb.sx(-YBR).toFixed(1)}" y="${mb.t}" width="${(fb.sx(YBR) - fb.sx(-YBR)).toFixed(1)}" height="${Hb - mb.t - mb.b}" style="fill:var(--c1);opacity:.07"/>`, d = '';
  for (let i = 0; i <= 120; i++){ const v = -3.3 + 6.6 * i / 120; d += (i ? 'L' : 'M') + fb.sx(v).toFixed(1) + ' ' + fb.sy(det(v)).toFixed(1); }
  sb += `<path d="${d}" style="fill:none;stroke:var(--muted);stroke-width:1.5"/><text x="${(fb.sx(YBR) - 5).toFixed(1)}" y="${mb.t + 12}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--c1)">the band λ² ≤ 8</text>`;
  ev.forEach((v, i) => { sb += `<circle cx="${fb.sx(v).toFixed(1)}" cy="${fb.sy(det(v)).toFixed(1)}" r="${i ? 4 : 6.5}" style="fill:${i ? 'var(--c1)' : 'var(--live)'}" data-tip="${esc((i ? 'λ = ' + v.toFixed(4) : 'the photon, λ = 3') + ': det M = ' + det(v).toFixed(4))}"/>`; });
  bb.innerHTML = sb + '</svg>';
  const bp = $('c-ybp'), Wp = Math.max(260, bp.clientWidth), Hp = 250, mp = {l: 44, r: 12, t: 10, b: 30}, pk = YB.pw.slice(0, YBMAX), lp = pk.map(o => Math.log10(o.p)), lo = Math.floor(Math.min(...lp)) - 1, k0 = pk.findIndex(o => o.p <= 0.25), q = Math.log10(0.25);
  const fp = frame(Wp, Hp, mp, [0.6, YBMAX + 0.4], [lo, 1], {xt: pk.map((_, i) => i + 1), xfmt: v => (2 ** v) + '', ny: 5, xlab: 'time period n'});
  let sp = `<svg viewBox="0 0 ${Wp} ${Hp}">` + fp.s + `<line x1="${mp.l}" x2="${Wp - mp.r}" y1="${fp.sy(q).toFixed(1)}" y2="${fp.sy(q).toFixed(1)}" style="stroke:var(--div-neg);stroke-dasharray:5 4"/><text x="${Wp - mp.r - 4}" y="${(fp.sy(q) - 5).toFixed(1)}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--div-neg)">¼</text>`;
  if (k0 >= 0){ let b = pk[k0].p, e = ''; for (let k = k0; k < YBMAX; k++){ const y = Math.log10(b); if (y < lo) break; e += (e ? 'L' : 'M') + fp.sx(k + 1).toFixed(1) + ' ' + fp.sy(y).toFixed(1);
      sp += `<rect x="${(fp.sx(k + 1) - 5).toFixed(1)}" y="${(fp.sy(y) - 5).toFixed(1)}" width="10" height="10" style="fill:none;stroke:var(--muted);stroke-width:1.5" data-tip="${esc('worst case at n = ' + pk[k].n + ': ' + fe(b))}"/>`; b = 4 * b * b; }
    sp += `<path d="${e}" style="fill:none;stroke:var(--muted);stroke-dasharray:3 3"/>`; }
  sp += `<path d="${lp.map((y, k) => (k ? 'L' : 'M') + fp.sx(k + 1).toFixed(1) + ' ' + fp.sy(y).toFixed(1)).join('')}" style="fill:none;stroke:var(--c1);stroke-opacity:.45"/>`;
  lp.forEach((y, k) => { sp += `<circle cx="${fp.sx(k + 1).toFixed(1)}" cy="${fp.sy(y).toFixed(1)}" r="${k + 1 === YBK ? 7 : 4.5}" style="fill:var(--c1)" data-tip="${esc('n = ' + pk[k].n + ': p = ' + fe(pk[k].p))}"/>`; });
  bp.innerHTML = sp + '</svg>';
  const bc = $('c-ybcirc'), Wc = Math.max(260, Math.min(bc.clientWidth, 460)), Hc = Math.round(Wc * 0.74), Sc = Hc / 2.5, ox = Wc / 2 - 0.2 * Sc, oy = Hc / 2, X = u => (ox + Sc * u).toFixed(1), Y = v => (oy - Sc * v).toFixed(1);
  let sc = `<svg viewBox="0 0 ${Wc} ${Hc}" style="max-width:${Wc}px;display:block;margin:0 auto"><line x1="${X(-0.95)}" x2="${X(1.3)}" y1="${oy}" y2="${oy}" style="stroke:var(--muted);opacity:.5"/><line x1="${ox}" x2="${ox}" y1="${Y(-0.95)}" y2="${Y(0.95)}" style="stroke:var(--muted);opacity:.5"/>`
    + `<circle cx="${ox}" cy="${oy}" r="${(Sc * Math.SQRT1_2).toFixed(1)}" style="fill:none;stroke:var(--c1);stroke-width:1.5"/><text x="${X(-0.55)}" y="${Y(0.66)}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--c1)">|u|² = ½: Re s = ½</text>`;
  ev.slice(1).forEach(v => { const re = v / 4, im = Math.sqrt(Math.max(0, 8 - v * v)) / 4; for (const sg of [1, -1]) sc += `<circle cx="${X(re)}" cy="${Y(sg * im)}" r="3.6" style="fill:var(--c1)" data-tip="${esc('λ = ' + v.toFixed(4) + ': u = ' + re.toFixed(3) + (sg > 0 ? ' + ' : ' − ') + im.toFixed(3) + ' i')}"/>`; });
  sc += `<circle cx="${X(0.5)}" cy="${oy}" r="5.5" style="fill:var(--live)" data-tip="the photon: u = ½, s = 1"/><circle cx="${X(1)}" cy="${oy}" r="5.5" style="fill:var(--live)" data-tip="the photon: u = 1, s = 0"/>`
    + `<text x="${X(0.5) + 6}" y="${oy + 19}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--live)">u = ½, s = 1</text><text x="${X(1)}" y="${oy - 11}" text-anchor="middle" class="lbl" style="font-size:10.5px;fill:var(--live)">u = 1, s = 0</text>`;
  bc.innerHTML = sc + '</svg>';
  $('yb-note').innerHTML = `Computed by this page's generator from the sealed matrix <span class="mono">brandt167</span> and its weights <span class="mono">mass167</span>: the traces are exact integers, and the eigenvalues, found by Jacobi rotations, agree with them to ${YB.chk.toExponential(1)}. These numbers are not receipts.
    The weights are 6 on thirteen curves, 3 on one and 2 on one (classically 12 over the number of automorphisms of the curve; the page uses only the sealed numbers).
    The three statements the drawings use are proved in Lean in intake (<span class="mono">intake/raw/plans_2026-11-15/hecke_walk/HeckeWalk.lean</span>, from the sealed statements above; Lean printed the axioms propext, Classical.choice, Quot.sound; not in the DAG). The cloud's bound, <span class="mono">cloud_forgets167</span>: the square of its distance from the even state, measured in the weights, shrinks by 8/9 a step at worst, which is the 2√2/3 of the readout; it comes from the sealed form <span class="mono">ramanujan167_form_nonneg</span> and needs no spectral theorem.
    Home against swap, <span class="mono">home_count167</span> and <span class="mono">swap_count167</span>: (Tr Bⁿ)² is the sum over pairs of homes of Bⁿ(A, A) · Bⁿ(B, B), and Tr B²ⁿ the sum of Bⁿ(A, B) · Bⁿ(B, A).
    And <span class="mono">home_ge_swap167</span>: at an even number of steps a swap is at most as likely as both coming home, for every pair of homes, because Bⁿ is then nonnegative in the weights: positivity, read off two walkers.
    What carries over: the trace picture of the Yang–Mills folder, on an object of the Riemann work that has a transfer operator, with its vacuum (the photon) and its gap (Ramanujan at 2) sealed.
    What does not: there is one direction here, the Hecke step at 2, so there is p and no q or Δ; the record has no Brandt matrices at odd primes with which to double a second direction (<span class="mono">dag/STATE.md</span>, row Yang–Mills positivity).
    And this is one level. ζ's own form, the Weil form on windows, has no transfer operator and is not an instance of the Yang–Mills folder's one-scale inequality, so the open statement on either side does not map to the other (the intake notes of <span class="mono">ym_krein_pencil</span>).
    The open input on our side stays the one that row names: realisations whose Gram kernels converge to the Weil kernel above level 7/2.`; }
function renderYBFacts(){ const pl = n => `<span class="mono" style="font-size:11.5px">${n}</span>`;
  $('yb-facts').innerHTML = `<div>${ref('RH.Thesis.Ramanujan167.brandt167_row_sum')} B₂(167) sends the constant vector to 3 times itself: the photon, eigenvalue 3.</div>
    <div>${ref('RH.Thesis.Ramanujan167.brandt167_selfAdjoint')} the matrix mass · B₂(167) is symmetric: a step from i to j, weighted by the mass of i, is a step from j to i weighted by the mass of j. With the row sums, a step carries the weights to 3 times themselves: the even state. ${ref('RH.Thesis.Ramanujan167.mass167_sum')} the weights add to 83.</div>
    <div>${ref('RH.Thesis.Ramanujan167.brandt167_ramanujan')} a real eigenvector of B₂(167) that is mass-orthogonal to the photon has λ² ≤ 8.</div>
    <div>${ref('RH.Paths.SpecZ.Examples.ramanujan167_form_nonneg')} for every real v mass-orthogonal to the photon, v · Q v ≥ 0, where Q = 83 · M (8 − B²) and M is the diagonal matrix of the weights: the same bound as a form, on every vector and not only on eigenvectors.</div>
    <div>${ref('RH.Thesis.Ramanujan167.brandt167_ihara_rh')} for such a λ, every root u of 2u² − λu + 1 has |u|² = ½.</div>
    <div>${ref('RH.WilsonPencil.transfer_metric')} T<sub>λ</sub>ᵀ M<sub>λ</sub> T<sub>λ</sub> = 2 M<sub>λ</sub>, for T<sub>λ</sub> = [[λ, −2], [1, 0]] and M<sub>λ</sub> = [[1, −λ/2], [−λ/2, 2]].</div>
    <div>${ref('RH.WilsonPencil.photon_metric_indefinite')} det M₃ = −¼ &lt; 0. ${ref('RH.WilsonPencil.ramanujan_of_metric')} if det M<sub>λ</sub> ≥ 0 then 1 − λ · 2⁻ˢ + 2 · 2⁻²ˢ has no zero with Re s &gt; ½.</div>
    <div>${ref('RH.WilsonPencil.pencil_eq_heckePoly')} at u = 2⁻ˢ the pencil 1 − λu + 2u² is that site polynomial; ${ref('RH.WilsonPencil.pencil_massless_photonPoly')} at λ = 3 it is the photon's.</div>
    <div>${ref('RH.IharaKM.trace_W_pow')} Tr Wⁿ⁺¹ is the sum, over the closed reduced paths of length n + 1, of the traces of their Wilson loops (the ordered product of a matrix on every edge, its inverse when the edge is run backward). Those paths never turn straight back; Tr Bⁿ on this page counts all closed walks.</div>
    <div>${iref('RH.YMDictionary.finite_massGap')} on a Brandt level, at a Hecke prime ℓ away from the level, H = (ℓ + 1) − T<sub>ℓ</sub> is self-adjoint and nonnegative, its kernel is the photon line, and every other eigenvalue is real in [(√ℓ − 1)², (√ℓ + 1)²].</div>
    <div>${pl('RH.YMDictionary.Walk.cloud_forgets167')} <span class="badge b-missing">intake, not in the DAG</span> starting on curve s, after t steps the chances Bᵗ(s, j)/3ᵗ are within (8/9)ᵗ · (83/m(s) − 1) of the even state m(j)/83, in the squared distance Σ (q − π)²/π. ${pl('home_ge_swap167')} B²ᵏ(a, b) · B²ᵏ(b, a) ≤ B²ᵏ(a, a) · B²ᵏ(b, b) for every pair of curves. ${pl('home_count167')}, ${pl('swap_count167')} (Tr Bᵏ)² and Tr B²ᵏ as the sums over pairs of those two products.</div>
    <div>${pl('YangMills.WilsonPencil.metric_nonneg_iff_contract')} <span class="badge b-missing">intake, not in the DAG</span> for the step normalised to fix the vacuum, an eigenvalue μ has det M ≥ 0 exactly when |μ| ≤ 2√q/(q + 1); at q = 2 that is 2√2/3. ${pl('Spectrum.p_double_le')} and ${pl('Spectrum.ratio_pow_le')}, in the section above, ask for eigenvalues ≥ 0, so they are read here on B², the even periods.</div>`; }
function ybDouble(){ if (YBK >= YBMAX) return; const id = ++YBRUN, n = 2 ** YBK; let t0 = null; YBK++; renderYB(); YBX = n; drawYBW(); ybhGo();   // the walkers answer at once; the bars run from period n to 2n
  const tick = t => { if (id !== YBRUN) return; if (t0 === null) t0 = t; const u = Math.min(1, (t - t0) / 1300), e = u * u * (3 - 2 * u); YBX = n * (1 + e); drawYBW(); if (u < 1) requestAnimationFrame(tick); };
  requestAnimationFrame(tick); setTimeout(() => { if (id === YBRUN && t0 === null){ YBX = 2 * n; drawYBW(); } }, 500); }
function ybReset(){ YBRUN++; YBK = 1; renderYB(); ybhGo(); }
['ybdbl', 'ybdbl2'].forEach(id => $(id).addEventListener('click', ybDouble)); ['ybrst', 'ybrst2'].forEach(id => $(id).addEventListener('click', ybReset));
$('ybhnew').addEventListener('click', ybhGo);
['c-ybh1', 'c-ybh2'].forEach(id => $(id).addEventListener('click', ev => { const v = ybNode(ev, id); if (v < 0) return; if (YBTURN) YBH2 = v; else YBH1 = v; YBTURN = 1 - YBTURN; ybhGo(); }));
$('c-ybg').addEventListener('click', ev => { const v = ybNode(ev, 'c-ybg'); if (v < 0) return; YBGRUN++; YBF = 0; YBGPLAY = false; YBH = v; YBT = 0; renderYBG(); });
$('ybgstep').addEventListener('click', () => { YBGPLAY = false; $('ybgplay').textContent = 'Walk'; ybgStep(); });
$('ybgplay').addEventListener('click', () => { YBGPLAY = !YBGPLAY; $('ybgplay').textContent = YBGPLAY ? 'Pause' : 'Walk'; ybgPlay(); });
$('ybgrst').addEventListener('click', () => { YBGRUN++; YBF = 0; YBGPLAY = false; YBT = 0; renderYBG(); });

// ---- the step from level 3 to 4 (RH.Bootstrap.StepThree; RH.Bootstrap.Kerr): computed here in float64 from the definitions ----
const lref = (n, quiet) => { if (NODE(n)) return ref(n); const i = (D.loc || {})[n]; if (!i) return `<span class="mono" style="font-size:11.5px">${esc(short(n))}</span> <span class="badge b-missing">not found</span>`;
  const nm = `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> `;
  return nm + (i.kind === 'whole' ? `<span class="badge b-missing" title="${esc(i.f)}: a whole-file module, not yet in routes.jsonl">${quiet ? 'whole file' : 'whole-file module, not yet in routes.jsonl'}</span>` : `<span class="badge b-intake" title="${esc(i.f)}">intake</span>` + (i.ax ? `<span class="ax">${esc(i.ax)}</span>` : quiet ? '' : `<span class="ax">no recorded output</span>`)); };
const WL_L2 = Math.log(2), WL_L3 = Math.log(3), WL_LPI = Math.log(Math.PI), WL_L2PI = Math.log(2 * Math.PI);
const poissonK = (r, th) => (1 - r * r) / (1 - 2 * r * Math.cos(th) + r * r);                       // Def_RH_Lattice_WeilCohnElkies.poissonK
const archK = t => digammaRe(0.25, t / 2) - WL_LPI;                                                    // k(τ) = Re ψ(¼ + iτ/2) − log π
const eulerT = (p, t) => Math.log(p) * (1 - poissonK(1 / Math.sqrt(p), t * Math.log(p)));           // the summand of Ex
const photonK4 = t => (0.75 * Math.cos(2 * t * WL_L2) + 2.5 * t * Math.sin(2 * t * WL_L2)) / (0.25 + t * t);   // ∫_{−log 4}^{log 4} cosh(t/2) cos(τt) dt, closed form: sinh(log 2) = ¾, cosh(log 2) = 5/4
let WLG = null;
function wlGrid(){ if (WLG) return WLG; const h = 0.01, T = 120, n = Math.round(T / h) + 1, A = () => new Float64Array(n);
  const G = {h, T, n, tau: A(), arch: A(), e2: A(), e3: A(), ex: A(), ph: A(), c8: A(), c16: A(), c9: A(), c27: A()};
  for (let i = 0; i < n; i++){ const t = i * h; G.tau[i] = t; G.arch[i] = archK(t); G.e2[i] = eulerT(2, t); G.e3[i] = eulerT(3, t); G.ex[i] = G.arch[i] + G.e2[i] + G.e3[i];
    G.ph[i] = photonK4(t); G.c8[i] = Math.cos(3 * t * WL_L2); G.c16[i] = Math.cos(4 * t * WL_L2); G.c9[i] = Math.cos(2 * t * WL_L3); G.c27[i] = Math.cos(3 * t * WL_L3); }
  // Ex_low_wick checked here: E₃ = (Re ψ(½ + iτ) − log 2π) − (π/2)/cosh(πτ) − 2 Σ_{k ≤ 80} Σ_{p ≤ 3} log p · p^{−k/2} cos(kτ log p)
  let dev = 0; for (let i = 0; i <= 3000; i += 5){ const t = G.tau[i]; let lp = 0; for (let k = 1; k <= 80; k++) lp += WL_L2 * Math.pow(2, -k / 2) * Math.cos(k * t * WL_L2) + WL_L3 * Math.pow(3, -k / 2) * Math.cos(k * t * WL_L3);
    dev = Math.max(dev, Math.abs(G.ex[i] - (digammaRe(0.5, t) - WL_L2PI - (Math.PI / 2) / Math.cosh(Math.PI * t) - 2 * lp))); }
  G.dev = dev; WLG = G; return G; }
const winBars = (p, T) => { if (p <= 1) return [[0, T]]; const lp = Math.log(p), w = Math.acos(1 / Math.sqrt(p)) / lp, out = []; for (let k = 0; 2 * Math.PI * k / lp - w < T; k++) out.push([Math.max(0, 2 * Math.PI * k / lp - w), Math.min(T, 2 * Math.PI * k / lp + w)]); return out; };
function renderWL(){ const G = wlGrid(), b = $('c-wl'), W = Math.max(300, b.clientWidth), H = 310, m = {l: 44, r: 12, t: 12, b: 56}, T = 30, Y = [-12, 3];
  const f = frame(W, H, m, [0, T], Y, {xlab: 'τ'}), cl = v => Math.max(Y[0], Math.min(Y[1], v)), stop = Math.round(T / G.h);
  const line = (key, st, w) => { const pts = []; for (let i = 0; i <= stop; i += 2) pts.push([G.tau[i], cl(G[key][i])]); return `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:${st};stroke-width:${w}"/>`; };
  let neg = '', run = []; for (let i = 0; i <= stop; i++){ if (G.ex[i] < 0) run.push([G.tau[i], cl(G.ex[i])]); if ((G.ex[i] >= 0 || i === stop) && run.length){ neg += `<path d="${path([[run[0][0], 0]].concat(run, [[run[run.length - 1][0], 0]]), f.sx, f.sy)}Z" style="fill:var(--div-neg);fill-opacity:.2;stroke:none"/>`; run = []; } }
  const bars = [[2, 'var(--c1)', H - m.b + 25], [3, 'var(--c2)', H - m.b + 33]].map(([p, col, y]) => winBars(p, T).map(([a, c]) => `<line x1="${f.sx(a)}" x2="${f.sx(c)}" y1="${y}" y2="${y}" style="stroke:${col};stroke-width:5"/>`).join('')
    + `<text x="${m.l - 6}" y="${y + 4}" text-anchor="end" class="lbl muted" style="font-size:10px">p = ${p}</text>`).join('');
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${f.s}${neg}${line('arch', 'var(--muted)', 1.4)}${line('e2', 'var(--c1)', 1.6)}${line('e3', 'var(--c2)', 1.6)}${line('ex', 'var(--ink)', 2.4)}${bars}</svg>`;
  crosshair(b, W, m, [0, T], xv => { const i = Math.max(0, Math.min(stop, Math.round(xv / G.h))); return `τ = ${G.tau[i].toFixed(2)}<br>k(τ) = ${G.arch[i].toFixed(3)}<br>Euler term of 2: ${G.e2[i].toFixed(3)}<br>Euler term of 3: ${G.e3[i].toFixed(3)}<br><b>E₃ = ${G.ex[i].toFixed(3)}</b>`; });
  $('wl-cap').innerHTML = `E₃(τ) = k(τ) + log 2 · (1 − P<sub>2<sup>−1/2</sup></sub>(τ log 2)) + log 3 · (1 − P<sub>3<sup>−1/2</sup></sub>(τ log 3)), the same at every level 3 ≤ y &lt; 5; values below −12 are cut. The bars under the axis are the τ with cos(τ log p) &gt; 1/√p, inside the inner horizon of the rung-(p + 1) hole: wherever k(τ) ≥ 0, the kernel can be negative only over a bar. Checked here in float64: the split into continuous kernel, flip and Wilson loops (80 turns) agrees with E₃ to ${G.dev.toExponential(1)} on [0, 30].`;
  renderWT(); renderWC(); }
let WTD = 12, WTU = 0;
// the windows of a rung under the flip u: where log p · (1 − (1 − 2u) P(τ log p)) < 0, i.e. cos(τ log p) > r + u(1 − r²)/r, r = 1/√p
const winBarsU = (p, T, u) => { if (p <= 1) return u < 0.5 ? [[0, T]] : []; const lp = Math.log(p), r = 1 / Math.sqrt(p), c = r + u * (1 - r * r) / r; if (c >= 1) return [];
  const w = Math.acos(c) / lp, out = []; for (let k = 0; 2 * Math.PI * k / lp - w < T; k++) out.push([Math.max(0, 2 * Math.PI * k / lp - w), Math.min(T, 2 * Math.PI * k / lp + w)]); return out; };
function renderWT(){ const b = $('c-wt'), W = Math.max(300, b.clientWidth), H = 250, m = {l: 54, r: 14, t: 16, b: 34}, T = 30, Y = [-0.22, 0.68];
  const f = frame(W, H, m, [0, T], Y, {yt: [0, 0.5], xlab: 'Re τ'}), rungs = [[2, 'var(--c1)', -0.06, 'rung 3 (p = 2)'], [3, 'var(--c2)', -0.11, 'rung 4 (p = 3)'], [WTD - 1, 'var(--ink)', -0.16, `rung ${WTD.toFixed(2)}`]];
  let s = `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(0.5)}" y2="${f.sy(0.5)}" style="stroke:var(--muted);stroke-dasharray:4 3"/>`
    + `<text x="${W - m.r}" y="${f.sy(0.5) - 6}" text-anchor="end" class="lbl muted halo" style="font-size:10.5px">${WTU < 0.495 ? 'Im τ = ½: Re s = 0, the poles of every local factor, where every rung’s ergospheres touch' : WTU > 0.505 ? 'Im τ = ½: Re s = 0, now the zeros of every flipped factor p^s − 1 (hollow)' : 'Im τ = ½: at the middle of the flip the loops cancel and no throat is left'}</text>`
    + `<text x="${W - m.r}" y="${f.sy(0) - 6}" text-anchor="end" class="lbl muted halo" style="font-size:10.5px">Im τ = 0: the critical line Re s = ½</text>`;
  for (const [p, col, yb] of rungs){ const lp = Math.log(p);
    for (const [a, c] of winBarsU(p, T, WTU)) s += `<line x1="${f.sx(a)}" x2="${f.sx(c)}" y1="${f.sy(yb)}" y2="${f.sy(yb)}" style="stroke:${col};stroke-width:4"/>`;
    const fr = 1 - 2 * WTU, ar = Math.abs(fr);
    for (let k = 0; k === 0 || (p > 1 && 2 * Math.PI * k / lp <= T); k++){ const X = f.sx(p > 1 ? 2 * Math.PI * k / lp : 0); if (ar < 0.02) continue;
      s += `<line x1="${X}" x2="${X}" y1="${f.sy(yb)}" y2="${f.sy(0.5)}" style="stroke:${col};stroke-width:1.2;stroke-dasharray:2 3;opacity:${(0.7 * ar).toFixed(2)}"/>`
        + (fr > 0 ? `<circle cx="${X}" cy="${f.sy(0.5)}" r="${(4.5 * ar).toFixed(2)}" style="fill:${col}"/>` : `<circle cx="${X}" cy="${f.sy(0.5)}" r="${(4.5 * ar).toFixed(2)}" style="fill:var(--panel);stroke:${col};stroke-width:1.8"/>`); } }
  s += rungs.map(([, col, yb, lab]) => `<text x="${m.l - 6}" y="${f.sy(yb) + 3.5}" text-anchor="end" class="lbl" style="font-size:10px;fill:${col}">${lab.split(' (')[0]}</text>`).join('');
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${f.s}${s}</svg>`; $('wtdv').textContent = WTD.toFixed(2); $('wtuv').textContent = Math.round(100 * WTU) + '%';
  const p = WTD - 1, lp = Math.log(p);
  $('wt-cap').innerHTML = `By hand, from ${lref('RH.Bootstrap.Kerr.euler_term_kerr')}, ${lref('RH.KerrComplexTime.ergo_touch')} and ${lref('RH.Bootstrap.Kerr.rung_horizons')} (no Lean statement says it in one line): the Euler term of p is (r₋ − a cos θ)/(M − a cos θ), and its denominator vanishes where a cosh y = M, which is where the two ergospheres touch, at θ = i · ½ log p. With θ = τ log p that is τ = i/2 for every prime: s = ½ + iτ = 0, the pole of the local factor (1 − p<sup>−s</sup>)<sup>−1</sup>, repeated every 2π/log p along Im τ = ½ (dots). Measured in τ, every rung's throat has the same depth ½; the rung sets how far apart the throats are and how large the hole is. Below each throat, on the real axis, the window where the kernel can go negative (bars). For a third rung D, the same formulas with p = D − 1 (euler_term_kerr is stated for every real p &gt; 1); unless D − 1 is a prime at most the level, no Euler term of the kernel is that rung. At D = 2 the limit is drawn: one throat, and the window is the whole line. The flip slider moves every hole's inner horizon toward its outer one, as in the ergosphere section: the dots shrink to nothing at the middle and come back hollow, a zero of the flipped factor where there was a pole, and the windows close well before the middle.`;
  const lim = p <= 1;
  $('wt-stats').innerHTML = [[(WTD / 4).toFixed(3), 'M = D/4: the size of the hole'], [(Math.sqrt(Math.max(0, p)) / 2).toFixed(3), 'a = √(D − 1)/2 (a = M: extremal)'], [lim ? '∞' : (2 * Math.PI / lp).toFixed(2), 'throats every 2π/log(D − 1) along Im τ = ½'], ['½', 'the depth of every throat in τ'], [(() => { if (lim) return WTU < 0.5 ? 'the whole line' : 'none'; const r = 1 / Math.sqrt(p), cc = r + WTU * (1 - r * r) / r; return cc >= 1 ? 'none' : (Math.acos(cc) / lp).toFixed(3); })(), 'half-width of each window, arccos(r + u(1 − r²)/r)/log p, r = 1/√p'], [(1 - 2 * WTU).toFixed(2), '1 − 2u: the loops’ weight and the throat’s residue'], [lim ? '0' : (0.5 * lp).toFixed(4), 'the touch angle ½ log(D − 1) in the Kerr angle']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  renderWP(); }
// the rung's loops by length (stems at k log p of height p^(−k/2) = e^(−t/2), weight log p · p^(−k/2)) and its Euler term against −1/(τ² + ¼)
const eulerLim = t => -1 / (t * t + 0.25);
function renderWP(){ const p = WTD - 1, lim = p <= 1, lp = lim ? 0 : Math.log(p), FU = 1 - 2 * WTU;
  const b = $('c-wp'), W = Math.max(280, b.clientWidth), H = 250, m = {l: 40, r: 12, t: 12, b: 30}, TT = 12, f = frame(W, H, m, [0, TT], [-1.08, 1.08], {xlab: 'length t'});
  const curve = []; for (let j = 0; j <= 240; j++){ const t = TT * j / 240; curve.push([t, FU * Math.exp(-t / 2)]); }
  let stems = '', nl = 0;
  if (lim) stems = `<path d="${path([[0, 0]].concat(curve, [[TT, 0]]), f.sx, f.sy)}Z" style="fill:var(--accent);fill-opacity:.28;stroke:none"/>`;
  else { const op = Math.max(0.25, Math.min(1, 40 / Math.max(1, TT / lp))), sw = Math.max(0.6, Math.min(2.2, (f.sx(lp) - f.sx(0)) * 0.6));
    for (let k = 1; k * lp <= TT; k++){ const t = k * lp, X = f.sx(t); stems += `<line x1="${X}" x2="${X}" y1="${f.sy(0)}" y2="${f.sy(FU * Math.pow(p, -k / 2))}" style="stroke:var(--ink);stroke-width:${sw.toFixed(2)};opacity:${op.toFixed(2)}"/>`; nl++; } }
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${f.s}${stems}<path d="${path(curve, f.sx, f.sy)}" style="fill:none;stroke:var(--accent);stroke-width:1.6;stroke-dasharray:4 3"/></svg>`;
  $('wp-cap').innerHTML = lim ? `At D = 2 there is no spacing left: the loops of the rung have become the continuous density e<sup>−t/2</sup> dt (shaded). By hand, as the limit of the stems; no Lean statement.`
    : `A loop of p = ${p.toFixed(2)} wound k times has length k log p and weight log p · p<sup>−k/2</sup>. Each stem stands at its length with height p<sup>−k/2</sup> = e<sup>−t/2</sup>, so the stems trace e<sup>−t/2</sup> (dashed), log p = ${lp.toFixed(4)} apart, each carrying the area of its strip: ${nl} loops shorter than ${TT}. As D → 2 the spacing goes to 0. Under the flip every weight is multiplied by 1 − 2u = ${FU.toFixed(2)}: the loops shrink to nothing at the middle and come back with the opposite sign.`;
  const c = $('c-we'), W2 = Math.max(280, c.clientWidth), H2 = 250, m2 = {l: 40, r: 12, t: 12, b: 30}, T2 = 10, raw = [], lmr = []; let dev = 0, lo = -0.5, hi = 1.3;
  for (let j = 0; j <= 600; j++){ const t = T2 * j / 600, L = FU * eulerLim(t), v = lim ? L : lp * (1 - FU * poissonK(1 / Math.sqrt(p), t * lp)); raw.push([t, v]); lmr.push([t, L]); dev = Math.max(dev, Math.abs(v - L)); lo = Math.min(lo, v, L); hi = Math.max(hi, v, L); }
  const Y2 = [Math.max(-8, lo - 0.3), Math.min(8, hi + 0.3)], f2 = frame(W2, H2, m2, [0, T2], Y2, {xlab: 'τ'}), cl = v => Math.max(Y2[0], Math.min(Y2[1], v)), tr = raw.map(q => [q[0], cl(q[1])]), lm = lmr.map(q => [q[0], cl(q[1])]);
  const bars = winBarsU(lim ? 1 : p, T2, WTU).map(([a, z]) => `<line x1="${f2.sx(a)}" x2="${f2.sx(z)}" y1="${H2 - m2.b + 22}" y2="${H2 - m2.b + 22}" style="stroke:var(--ink);stroke-width:4"/>`).join('');
  c.innerHTML = `<svg viewBox="0 0 ${W2} ${H2 + 10}">${f2.s}<path d="${path(lm, f2.sx, f2.sy)}" style="fill:none;stroke:var(--accent);stroke-width:1.6;stroke-dasharray:4 3"/><path d="${path(tr, f2.sx, f2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2.2"/>${bars}</svg>`;
  $('we-cap').innerHTML = `Solid: log p · (1 − P<sub>p<sup>−1/2</sup></sub>(τ log p)) at p = D − 1, the rung's Euler term in the form ${lref('RH.Bootstrap.Kerr.euler_term_kerr')} states for every real p &gt; 1; bar under the axis where it is negative. Dashed: −(1 − 2u)/(τ² + ¼), its limit at rung 2. Since 1 − P<sub>r</sub>(θ) = −2 Σ r<sup>k</sup> cos kθ, the term is −2 Σ log p · p<sup>−k/2</sup> cos(kτ log p), a Riemann sum, with step log p, of −2 ∫₀<sup>∞</sup> e<sup>−t/2</sup> cos(τt) dt = −1/(τ² + ¼) (by hand). Largest gap between the two on [0, 10], computed here: <b>${lim ? '0 (the limit itself)' : dev.toExponential(2)}</b>. Under the flip (by hand, from ${lref('RH.Bootstrap.Kerr.euler_term_kerr')} and ${lref('RH.Bootstrap.Kerr.kerr_poisson')}): the inner horizon moves to (1 − u)r₋ + u r₊, and since (r₊ − a cos θ)/(M − a cos θ) = 1 + P the term becomes log p · (1 − (1 − 2u)P) = 2 Re (d/ds) log[p<sup>us</sup> (1 − p<sup>−s</sup>)<sup>2u − 1</sup>] at s = ½ + iτ. The local factor's exponent runs from −1 (u = 0, the Euler factor, a pole at each throat) through 0 (u = ½: the constant log p, no throat) to +1 (u = 1: log p · (1 + P), positive everywhere, a zero of p<sup>s</sup> − 1 at each throat). Now u = ${WTU.toFixed(2)}.`;
  $('wp-note').innerHTML = `What happens at rung 2. The hole becomes extremal: M = a = ½, so r₊ = r₋ = ½, and the touch angle ½ log(D − 1) goes to 0, so the two ergospheres meet at the pole at a real angle. In τ the throats keep their depth ½ but move apart (2π/log(D − 1) → ∞) until one is left, at τ = i/2. The loops crowd together into the density e<sup>−t/2</sup>, and the Euler term becomes −1/(τ² + ¼): negative at every τ, so the window is the whole line, −4 at τ = 0, with its poles at τ = ±i/2, which are s = 0 and s = 1, where π<sup>−s/2</sup>Γ(s/2)ζ(s) has its poles. The limit is a computation by hand checked numerically here; no Lean statement takes p → 1 (${lref('RH.Bootstrap.Kerr.rung_horizons')} asks p &gt; 1), and the record's photon rung is D = 4, not 2.`; }
const WC = {c: 0, a0: 0, a1: 0, b0: 0, b1: 0};
function renderWC(){ const G = wlGrid(), b = $('c-wc'), W = Math.max(300, b.clientWidth), H = 290, m = {l: 44, r: 12, t: 12, b: 30}, T = 40, Y = [-12, 12];
  const F = new Float64Array(G.n); let mn = Infinity, at = 0, negc = 0;
  for (let i = 1; i < G.n; i++){ F[i] = G.ex[i] + WC.a0 * G.c8[i] + WC.a1 * G.c16[i] + WC.b0 * G.c9[i] + WC.b1 * G.c27[i] + WC.c * G.ph[i]; if (F[i] < mn){ mn = F[i]; at = G.tau[i]; } if (F[i] < 0) negc++; }
  F[0] = G.ex[0] + WC.a0 + WC.a1 + WC.b0 + WC.b1 + 3 * WC.c;
  const f = frame(W, H, m, [0, T], Y, {xlab: 'τ'}), cl = v => Math.max(Y[0], Math.min(Y[1], v)), stop = Math.round(T / G.h), pts = [], pe = [];
  for (let i = 1; i <= stop; i += 2){ pts.push([G.tau[i], cl(F[i])]); pe.push([G.tau[i], cl(G.ex[i])]); }
  let neg = '', run = []; for (let i = 1; i <= stop; i++){ if (F[i] < 0) run.push([G.tau[i], cl(F[i])]); if ((F[i] >= 0 || i === stop) && run.length){ neg += `<path d="${path([[run[0][0], 0]].concat(run, [[run[run.length - 1][0], 0]]), f.sx, f.sy)}Z" style="fill:var(--div-neg);fill-opacity:.22;stroke:none"/>`; run = []; } }
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${f.s}${neg}<path d="${path(pe, f.sx, f.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.2;stroke-dasharray:3 3"/><path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--accent);stroke-width:2.2"/>`
    + (at <= T ? `<circle cx="${f.sx(at)}" cy="${f.sy(cl(mn))}" r="4.5" style="fill:var(--div-neg)"/>` : '') + `</svg>`;
  for (const k of ['c', 'a0', 'a1', 'b0', 'b1']) $('w' + (k === 'c' ? 'cc' : k) + 'v').textContent = WC[k].toFixed(2);
  $('wc-cap').innerHTML = `The function of ${lref('RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops')}: F(τ) = E₃(τ) + Σ a<sub>k</sub> cos((k + 3) τ log 2) + Σ b<sub>k</sub> cos((k + 2) τ log 3) + c · photonK(log 4, τ) (blue; E₃ dashed). Lean asks F(τ) ≥ 0 at every τ &gt; 0, for some finite set of weights. Here are two loops of each prime, on a float64 grid on [0, 120] at step 0.01: a grid is not a certificate, and no weights are known.`;
  $('wc-stats').innerHTML = [[mn.toFixed(3), 'least F on the grid'], [at.toFixed(2), 'where (τ)'], [(100 * negc / (G.n - 1)).toFixed(1) + '%', 'of the grid has F < 0'], [F[0].toFixed(3), 'F(0) = E₃(0) + Σa + Σb + 3c']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join(''); }
function renderWLFacts(){
  $('wl-facts').innerHTML = `<div>${lref('RH.Bootstrap.StepThree.Ex_low')} for 3 ≤ y &lt; 5, Ex y τ = k(τ) + log 2 · (2 − e₂)/(3 − e₂) + log 3 · (2 − e₃)/(4 − e₃), e<sub>p</sub> = 2√p cos(τ log p); ${lref('RH.Bootstrap.StepThree.Ex_eq_three')} so it is Ex 3 τ throughout.</div>
    <div>${lref('RH.Bootstrap.StepThree.Ex_low_wick')} there, Ex y τ = contKernel τ − flipKernel τ − 2 · loopKernel 3 τ: the continuous kernel Re ψ(½ + iτ) − log 2π, minus the flip (π/2)/cosh(πτ), minus the loops of the primes up to 3.</div>
    <div>${lref('RH.Bootstrap.StepThree.flip_decouple_four')} on photon-free windows of level 4 the flip's pairing is at most (2 log 4/20)‖g‖², about 0.139‖g‖²; the record's level gap at 3 is 9.45·10⁻⁴ (receipt 2026-11-01_widen_budget), so the flip cannot be dropped by this bound and stays in the kernel.</div>
    <div>${lref('RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops')} weights on the loops of 2 of length (k + 3) log 2 and of 3 of length (k + 2) log 3, and a photon multiple c, with F ≥ 0 on τ &gt; 0, give PFLevel 4; ${lref('RH.Bootstrap.StepThree.widen_three_of_wilson_loops')} the same gives 0 ≤ weilForm 3 g on every photon-free window of level 4.</div>
    <div>${lref('RH.Bootstrap.Kerr.rung_horizons')} for M = (p + 1)/4, a = √p/2: r₊ = p/2, r₋ = ½. ${lref('RH.Bootstrap.Kerr.euler_term_kerr')} 1 − P<sub>1/√p</sub>(θ) = (r₋ − a cos θ)/(M − a cos θ); ${lref('RH.Bootstrap.Kerr.euler_term_eigen')} = (2 − 2√p cos θ)/(p + 1 − 2√p cos θ).</div>
    <div>${lref('RH.Bootstrap.Kerr.Ex_neg_inside_horizon')} where k(τ) ≥ 0, Ex x τ &lt; 0 forces a prime p ≤ x with 1/√p &lt; cos(τ log p). ${lref('RH.KerrComplexTime.ergo_touch')} a cosh(½ log(r₊/r₋)) = M: the ergospheres touch at the imaginary angle ½ log(r₊/r₋).</div>`;
  $('wl-note').innerHTML = `Pictures of the definitions (archKernel, poissonK, photonK, loopKernel) evaluated in the browser, not receipts. The open input of the step is finitely many weights making F nonnegative at every τ &gt; 0; the throat picture is a reading by hand of three Lean statements, and no Lean statement uses it.`; }
// ---- the ground state and the letter's prolate function ----
let PRI = 50, PRRUN = 0, PRYM = 0;
function legEven(v, u){ let p0 = 1, p1 = u, s = v[0]; for (let n = 1; n + 1 <= 2 * (v.length - 1); n++){ const p2 = ((2 * n + 1) * u * p1 - n * p0) / (n + 1); p0 = p1; p1 = p2; if ((n + 1) % 2 === 0) s += v[(n + 1) / 2] * p2; } return s; }
function prCurve(L){ const n2 = L.v.reduce((acc, c, i) => acc + c * c * 2 * L.a / (4 * i + 1), 0), sc = 1 / Math.sqrt(n2), sg = legEven(L.v, 0) < 0 ? -1 : 1, out = [];
  for (let j = 0; j <= 200; j++){ const w = -L.a + 2 * L.a * j / 200; out.push([w, sg * sc * legEven(L.v, w / L.a)]); } return out; }
function renderPR(){ const P = D.pro, L = P.gs[PRI], lv = P.lv, near = lv.reduce((b, r) => Math.abs(r.x - L.x) < Math.abs(b.x - L.x) ? r : b, lv[0]);
  if (!PRYM) PRYM = Math.max(...P.gs.map(g => Math.max(...prCurve(g).map(q => Math.abs(q[1])))));
  const b = $('c-prg'), W = Math.max(280, b.clientWidth), H = 280, m = {l: 44, r: 12, t: 12, b: 30}, A = P.gs[P.gs.length - 1].a * 1.04, f = frame(W, H, m, [-A, A], [-0.15 * PRYM, PRYM * 1.08], {xlab: 'w'});
  const refs = [2, 3, 4].map(x => P.gs.reduce((bi, g, i) => Math.abs(g.x - x) < Math.abs(P.gs[bi].x - x) ? i : bi, 0));
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${f.s}` + refs.map((i, k) => `<path d="${path(prCurve(P.gs[i]), f.sx, f.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1;opacity:${0.35 + 0.15 * k}"/>`).join('')
    + `<path d="${path(prCurve(L), f.sx, f.sy)}" style="fill:none;stroke:var(--accent);stroke-width:2.4"/>` + `<line x1="${f.sx(-L.a)}" x2="${f.sx(-L.a)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--muted);stroke-dasharray:3 3"/><line x1="${f.sx(L.a)}" x2="${f.sx(L.a)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--muted);stroke-dasharray:3 3"/></svg>`;
  $('prg-cap').innerHTML = `The stored ground state at level x (blue): g(w) = Σ v<sub>i</sub> P<sub>2i</sub>(w/a) on [−a, a], a = ½ log x, 64 even Legendre coefficients from receipt 2026-11-12_door_ground_states, normalised to ‖g‖₂ = 1 with g(0) &gt; 0; grey, the levels 2, 3 and 4. Every fourth stored level is drawn.`;
  $('prg-legend').innerHTML = `<span><span class="sw" style="background:var(--accent)"></span>level ${L.x.toFixed(3)}</span><span><span class="sw" style="background:var(--muted)"></span>levels 2, 3, 4</span><span><span class="sw" style="background:var(--muted);height:1px"></span>the window edges ±a</span>`;
  const d2 = $('c-prd'), W2 = Math.max(280, d2.clientWidth), H2 = 280, m2 = {l: 44, r: 12, t: 12, b: 30}, f2 = frame(W2, H2, m2, [1.5, 4], [-4, 0], {yt: [-4, -3, -2, -1, 0], xlab: 'x'}), lg = v => Math.max(-4, Math.log10(v));
  const ser = [['R', 'var(--live)'], ['D', 'var(--c2)'], ['E', 'var(--muted)'], ['d', 'var(--accent)']];
  d2.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">${f2.s}` + ser.map(([k, col]) => `<path d="${path(lv.map(r => [r.x, lg(r[k])]), f2.sx, f2.sy)}" style="fill:none;stroke:${col};stroke-width:${k === 'd' ? 2.2 : 1.5}"/>`).join('')
    + `<line x1="${f2.sx(near.x)}" x2="${f2.sx(near.x)}" y1="${m2.t}" y2="${H2 - m2.b}" style="stroke:var(--ink);stroke-width:1"/></svg>`;
  crosshair(d2, W2, m2, [1.5, 4], xv => { const r = lv.reduce((bb, q) => Math.abs(q.x - xv) < Math.abs(bb.x - xv) ? q : bb, lv[0]); return `x = ${r.x.toFixed(4)}<br>d = ${r.d.toExponential(2)}<br>D = ${r.D.toExponential(2)}<br>E = ${r.E.toExponential(2)}<br>R = ${r.R.toFixed(3)}`; });
  $('prd-cap').innerHTML = `log<sub>10</sub>, from receipt 2026-11-16_letter_trial_distance (verdict ${esc(P.sum.verdict)}, ${P.sum.levels} levels): d, the L² distance from the normalised trial function K<sub>x</sub> = ℰ(h<sub>λ</sub>), λ = √x, to the ground state's line; D = d · √(√x log x), the door's M̄ · d; E, the gap between the two centred transforms on 93 points of the half strip; R, the trial transform's distance from ξ on those points (Fact 6.4).`;
  $('prd-legend').innerHTML = ser.slice().reverse().map(([k, col]) => `<span><span class="sw" style="background:${col}"></span>${k}</span>`).join('');
  $('prxv').textContent = L.x.toFixed(3);
  $('pr-stats').innerHTML = [[near.d.toExponential(2), 'd: distance to the trial function'], [near.D.toExponential(2), 'D = M̄ · d, what the door needs → 0'], [near.E.toExponential(2), 'E: the transforms, off the line'], [near.R.toFixed(3), 'R: Fact 6.4 at this λ'], [near.mu1.toExponential(3), 'μ₁: the bottom of the even sector'], [near.mu2.toExponential(3), 'μ₂: the next value up'], [near.eta_min_over_mu1.toExponential(2), 'η_min/μ₁: the least excess the distance allows (η_min = δ d²), against the bottom']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  const at = x => lv.reduce((bb, q) => Math.abs(q.x - x) < Math.abs(bb.x - x) ? q : bb, lv[0]);
  $('pr-note').innerHTML = `From the receipt: d = ${at(2).d.toExponential(1)}, ${at(3).d.toExponential(1)}, ${at(4).d.toExponential(1)} at x = 2, 3, 4, and R = ${at(2).R.toFixed(2)}, ${at(3).R.toFixed(2)}, ${at(4).R.toFixed(2)}; fitted slopes of log d, log D, log R: ${P.sum.slope_log_d.toFixed(2)}, ${P.sum.slope_log_D.toFixed(2)}, ${P.sum.slope_log_R.toFixed(2)}. Almost all of the fall of d is before level 3; on [3, 4] it does not show d still falling, and the stored levels stop at 4. On this range the half with the primes in it (the closeness) is the close one and Fact 6.4, the half without primes, is the slow one. The ground state drawn here is the receipt's stored vector, not a new computation.`; }
function renderPRFacts(){
  $('pr-facts').innerHTML = `<div>${lref('RH.Letter.Fact62')} stated, not proved: Ξ(t) = 4 · ∫₀^∞ k(u) u<sup>it</sup> du/u for k = ℰ(h), h(u) = (π/2) u²(2πu² − 3) e<sup>−πu²</sup>; the factor 4 was found by the run's control C6.</div>
    <div>${lref('RH.Letter.riemannHypothesis_of_fact64')} a family G converging to Ξ on closed substrips of |Im z| &lt; ½ (Fact 6.4), and functions F<sub>k</sub> differentiable and without zeros on ½ &lt; Re s &lt; 1 with F<sub>k</sub> − G(λ<sub>k</sub>) → 0 locally uniformly there, give RH.</div>
    <div>${lref('RH.Letter.trial_close')} for a symmetric form with unit ground state θ, bottom ε and gap δ, a vector v with B(v, v) ≤ (ε + η)‖v‖² has ‖v − ⟨θ, v⟩θ‖ ≤ √(η/δ) ‖v‖.</div>
    <div>${lref('RH.Letter.riemannHypothesis_of_gap_and_trial')} the door: at each level a gap δ, a trial vector whose transform is the letter's approximant, a transform bounded by M̄ times the norm, the ground state's transform without zeros on the half strip, Fact 6.4, and M̄ · √(η/δ) · ‖v‖ → 0, give RH. The sign of the bottom is not used.</div>
    <div>${lref('RH.Letter.riemannHypothesis_of_temple')} the same data used for positivity directly, through Temple's inequality; it asks the trial vector's residual to be of the size of the bottom itself, which falls faster than exponentially in the level.</div>`; }
$('wtd').addEventListener('input', e => { cancelAnimationFrame(WTRUN); WTD = +e.target.value; $('wtpush').textContent = WTD <= 2 ? 'Back up to rung 12' : 'Push the loops down to rung 2'; renderWT(); });
let WTRUN = 0, WTFRUN = 0;
$('wtu').addEventListener('input', e => { cancelAnimationFrame(WTFRUN); WTU = +e.target.value; renderWT(); });
$('wtflip').addEventListener('click', () => { cancelAnimationFrame(WTFRUN); const u0 = WTU, u1 = WTU > 0.5 ? 0 : 1, t0 = performance.now();
  const step = now => { const q = Math.min(1, (now - t0) / 2600), e = 0.5 - 0.5 * Math.cos(Math.PI * q); WTU = u0 + (u1 - u0) * e; $('wtu').value = WTU; renderWT(); if (q < 1) WTFRUN = requestAnimationFrame(step); }; WTFRUN = requestAnimationFrame(step); });
$('wtpush').addEventListener('click', () => { cancelAnimationFrame(WTRUN); const down = WTD > 2, q0 = Math.max(WTD - 2, 0.002), q1 = down ? 0.002 : 10, t0 = performance.now();
  $('wtpush').textContent = down ? 'Back up to rung 12' : 'Push the loops down to rung 2';
  const step = now => { const u = Math.min(1, (now - t0) / 4500), e = 0.5 - 0.5 * Math.cos(Math.PI * u); WTD = 2 + q0 * Math.pow(q1 / q0, e); if (u >= 1) WTD = down ? 2 : 12;
    $('wtd').value = WTD; renderWT(); if (u < 1) WTRUN = requestAnimationFrame(step); }; WTRUN = requestAnimationFrame(step); });
for (const k of ['c', 'a0', 'a1', 'b0', 'b1']) $('w' + (k === 'c' ? 'cc' : k)).addEventListener('input', e => { WC[k] = +e.target.value; renderWC(); });
$('wcz').addEventListener('click', () => { for (const k of ['c', 'a0', 'a1', 'b0', 'b1']){ WC[k] = 0; $('w' + (k === 'c' ? 'cc' : k)).value = 0; } renderWC(); });
$('prx').addEventListener('input', e => { PRI = +e.target.value; renderPR(); });
$('prplay').addEventListener('click', () => { if (PRRUN){ clearInterval(PRRUN); PRRUN = 0; $('prplay').textContent = 'Climb the levels'; return; } $('prplay').textContent = 'Stop'; if (PRI >= D.pro.gs.length - 1) PRI = 0;
  PRRUN = setInterval(() => { PRI++; $('prx').value = PRI; renderPR(); if (PRI >= D.pro.gs.length - 1){ clearInterval(PRRUN); PRRUN = 0; $('prplay').textContent = 'Climb the levels'; } }, 160); });

// ---- the touch angle (RH.TouchStep), the rungs as phases (RH.HawkingPage), the twist (RH.Bootstrap.Midpoint): float64 pictures ----
const tsVM = n => { for (let p = 2; p <= n; p++) if (n % p === 0){ let m = n; while (m % p === 0) m /= p; return m === 1 ? Math.log(p) : 0; } return 0; };
const tsSig3 = n => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += d ** 3; return s; };
const tsPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
// ---------- the Hurwitz half-steps on SU(2): their letters by spin ----------
// A Hurwitz quaternion doubled is (x₀, x₁, x₂, x₃), all even or all odd (HurwitzOrder.Hur.double), of norm Σx²/4 and trace x₀; the half-steps of norm p
// (Hur.halfSteps) are enumerated here. On spin n/2 the character of α/√p is p^(−n/2)·symTr n (tr α) p (HalfStepLetters.symTr_scale), and the letter is
// heckeTr n p / ((n + 1) · #steps · p^(n/2)) (HalfStepLetters.letter). Exact integers below 2^53 throughout (n ≤ 16, p ≤ 3).
const HS = {p: 3, n: 6, view: {yaw: 0.6, pitch: 0.35}, drag: null, cache: {}};
function hsSteps(p){ if (HS.cache[p]) return HS.cache[p]; const out = [], r = Math.ceil(2 * Math.sqrt(p)), par = x => ((x % 2) + 2) % 2;
  for (let a = -r; a <= r; a++) for (let b = -r; b <= r; b++) for (let c = -r; c <= r; c++) for (let d = -r; d <= r; d++)
    if (par(b) === par(a) && par(c) === par(a) && par(d) === par(a) && a * a + b * b + c * c + d * d === 4 * p) out.push([a, b, c, d]);
  return HS.cache[p] = out; }
const hsSym = (n, T, p) => { if (n === 0) return 1; let s0 = 1, s1 = T; for (let k = 2; k <= n; k++){ const s2 = T * s1 - p * s0; s0 = s1; s1 = s2; } return s1; };
const hsHecke = (n, p) => hsSteps(p).reduce((acc, x) => acc + hsSym(n, x[0], p), 0);
const hsGcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b){ [a, b] = [b, a % b]; } return a || 1; };
function hsLetter(n, p){ if (n % 2) return {num: hsHecke(n, p), den: 1, v: 0}; const num = hsHecke(n, p), den = (n + 1) * hsSteps(p).length * p ** (n / 2), g = hsGcd(num, den);
  return {num: num / g, den: den / g, v: num / den}; }
const hsFrac = L => L.num === 0 ? '0' : L.den === 1 ? String(L.num) : `${L.num}/${L.den}`;
const HSCOL = ['--c1', '--live', '--sealed', '--c2', '--equiv', '--open', '--ink'];
function renderHS(){ const p = HS.p, n = HS.n, St = hsSteps(p), N = St.length, sq = Math.sqrt(p);
  ['1', '2', '3'].forEach(k => { $('hsp' + k).style.fontWeight = +k === p ? '700' : '400'; }); $('hsn').value = n; $('hsnv').textContent = n + (n % 2 ? ` (spin ${n}/2)` : ` (spin ${n / 2})`);
  const traces = [...new Set(St.map(x => x[0]))].sort((a, b) => b - a), cnt = t => St.filter(x => x[0] === t).length, col = t => css(HSCOL[traces.indexOf(t) % HSCOL.length]);
  // in SU(2): u = α/√p = cos ψ + sin ψ · axis, drawn at ψ/π along its axis inside the unit ball (ψ = 0 the identity at the centre; ψ = π, −1, the whole boundary sphere)
  { const {g, W} = setupCanvas('w-hs3', 'c-hs3', 440), c = W / 2, S = c - 22, P = proj3(HS.view), to = (x, y, z) => { const q = P(x, y, z); return [c + S * q[0], c - S * q[1], q[2]]; };
    g.lineWidth = 1; g.strokeStyle = css('--muted'); g.globalAlpha = 0.35;
    for (const [ax, ay] of [[0, 1], [0, 2], [1, 2]]){ g.beginPath(); for (let j = 0; j <= 72; j++){ const f = TAU * j / 72, v = [0, 0, 0]; v[ax] = Math.cos(f); v[ay] = Math.sin(f); const q = to(...v); j ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); } g.stroke(); }
    g.globalAlpha = 1; g.beginPath(); g.arc(c, c, S, 0, TAU); g.strokeStyle = css('--muted'); g.setLineDash([4, 4]); g.stroke(); g.setLineDash([]);
    const pts = St.map(x => { const u = x.map(t => t / (2 * sq)), psi = Math.acos(Math.max(-1, Math.min(1, u[0]))), s3 = Math.hypot(u[1], u[2], u[3]);
      const v = s3 < 1e-12 ? [0, 0, 0] : [u[1] / s3, u[2] / s3, u[3] / s3].map(t => t * psi / Math.PI); return {x, q: to(...v), minus: s3 < 1e-12 && u[0] < 0}; });
    pts.sort((A, B) => A.q[2] - B.q[2]).forEach(({x, q, minus}) => { if (minus) return; g.beginPath(); g.arc(q[0], q[1], 5, 0, TAU); g.fillStyle = col(x[0]); g.fill(); g.lineWidth = 1.2; g.strokeStyle = css('--panel'); g.stroke(); });
    $('hs3-leg').innerHTML = traces.map(t => `<span><span class="chip" style="background:${col(t)}"></span>tr α = ${t}: ${cnt(t)}${t === -2 && p === 1 ? ' (−1, the boundary sphere)' : ''}</span>`).join('');
    $('hs3-cap').textContent = `The ${N} half-steps of norm ${p}, each α/√${p} = cos ψ + sin ψ·(axis) drawn at the point ψ/π along its axis: the identity would sit at the centre and −1 is the whole dashed sphere. Coloured by the trace tr α, which fixes ψ (cos ψ = tr α/(2√${p})) and so the value of every character. Drag to turn.`; }
  // the character of spin n/2 against φ, with the half-steps' angles on it: their weighted mean is the letter
  { const b = $('c-hsc'), W2 = Math.max(260, b.clientWidth), H2 = 300, m = {l: 44, r: 14, t: 14, b: 32}, chi = f => Math.abs(Math.sin(f)) < 1e-9 ? (Math.cos(f) > 0 ? 1 : (n % 2 ? -1 : 1)) : Math.sin((n + 1) * f) / ((n + 1) * Math.sin(f));
    const f = frame(W2, H2, m, [0, Math.PI], [-1.05, 1.05], {xt: [0, Math.PI / 3, Math.PI / 2, 2 * Math.PI / 3, Math.PI], xfmt: v => ['0', 'π/3', 'π/2', '2π/3', 'π'][[0, Math.PI / 3, Math.PI / 2, 2 * Math.PI / 3, Math.PI].findIndex(w => Math.abs(w - v) < 1e-9)], yt: [-1, -0.5, 0, 0.5, 1]});
    const curve = []; for (let i = 0; i <= 400; i++){ const x = Math.PI * i / 400; curve.push([x, chi(x)]); }
    const L = hsLetter(n, p), mx = Math.max(...traces.map(cnt));
    let sv = `<path d="${path(curve, f.sx, f.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.6"/>`;
    for (const t of traces){ const ph = Math.acos(Math.max(-1, Math.min(1, t / (2 * sq)))), y = chi(ph);
      sv += `<line x1="${f.sx(ph)}" x2="${f.sx(ph)}" y1="${f.sy(0)}" y2="${f.sy(y)}" style="stroke:${col(t)};stroke-width:2"/><circle cx="${f.sx(ph)}" cy="${f.sy(y)}" r="${(3 + 6 * Math.sqrt(cnt(t) / mx)).toFixed(1)}" style="fill:${col(t)};fill-opacity:.85"/>`
        + `<text x="${f.sx(ph) + 8}" y="${f.sy(y) + (y >= 0 ? -6 : 14)}" class="lbl" style="font-size:10.5px">${cnt(t)}</text>`; }
    sv += `<line x1="${m.l}" x2="${W2 - m.r}" y1="${f.sy(L.v)}" y2="${f.sy(L.v)}" style="stroke:var(--live);stroke-width:2;stroke-dasharray:6 4"/><text x="${W2 - m.r - 4}" y="${f.sy(L.v) - 6}" text-anchor="end" class="lbl" style="font-size:11px;font-weight:700;fill:var(--live)">the letter: ${hsFrac(L)}</text>`;
    b.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + sv + `</svg>`;
    $('hsc-cap').textContent = `The normalised character of spin ${n}/2 = ${(n / 2).toString()}, sin((n + 1)φ)/((n + 1) sin φ), against the angle φ of an element of SU(2) (2cos φ = tr α/√p). Each class of half-steps of norm ${p} sits at its angle, with its count; the letter is their weighted mean, ${hsFrac(L)}, computed here exactly from the half-steps.${n >= 1 && n <= 5 ? ' Up to spin 5/2 the counts balance the character exactly and the mean is 0.' : ''}`; }
  // the letters by spin at norms 2 and 3, against ± d(n) · 2√p/((p + 1)(n + 1)), the bound Deligne's theorem puts on them (d(n) = heckeTr n 1 / 24, the rank of the units' projection)
  { const b = $('c-hsl'), W2 = Math.max(300, b.clientWidth), H2 = 260, m = {l: 48, r: 14, t: 14, b: 34}, NS = 16, f = frame(W2, H2, m, [-0.7, NS + 0.7], [-0.2, 0.2], {xt: [...Array(NS + 1).keys()], yt: [-0.2, -0.1, 0, 0.1, 0.2]});
    const bw = Math.max(3, (f.sx(1) - f.sx(0)) * 0.32), clip = v => Math.max(-0.2, Math.min(0.2, v)); let sv = '';
    for (let k = 0; k <= NS; k++){ const d = hsHecke(k, 1) / 24;
      [2, 3].forEach((q, j) => { const L = hsLetter(k, q), x = f.sx(k) + (j ? 0.55 : -1.55) * bw, y0 = f.sy(0), y1 = f.sy(clip(L.v));
        sv += `<rect x="${x.toFixed(1)}" y="${Math.min(y0, y1).toFixed(1)}" width="${bw.toFixed(1)}" height="${Math.max(0.6, Math.abs(y1 - y0)).toFixed(1)}" style="fill:var(${j ? '--c1' : '--c2'})${k === n ? ';stroke:var(--ink);stroke-width:1.5' : ''}"><title>n = ${k}, norm ${q}: letter ${hsFrac(L)}</title></rect>`;
        if (k && k % 2 === 0 && d > 0){ const B = d * 2 * Math.sqrt(q) / ((q + 1) * (k + 1)); for (const sg of [1, -1]) sv += `<line x1="${x - 1}" x2="${x + bw + 1}" y1="${f.sy(clip(sg * B))}" y2="${f.sy(clip(sg * B))}" style="stroke:var(--ink);stroke-width:1.2;stroke-opacity:.6"/>`; } }); }
    sv += `<text x="${f.sx(0) + 2 * bw + 6}" y="${m.t + 10}" class="lbl muted" style="font-size:10.5px">n = 0: 1 at every norm (off the scale)</text>`;
    b.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + sv + `</svg>`;
    $('hsl-cap').innerHTML = `The letter at every spin n/2 up to 8, at norm 2 (<span style="color:var(--c2)">left bar</span>) and norm 3 (<span style="color:var(--c1)">right bar</span>), computed here exactly; the ticks are ± d(n)·2√p/((p + 1)(n + 1)), where d(n) = heckeTr n 1/24 is the rank of the projection the units fix. Inside the ticks is what Deligne's bound |a<sub>p</sub>| ≤ 2p<sup>(n+1)/2</sup> on each of the d(n) eigenvalues allows; the Lean checks it at three values only (ramanujan_checked). Odd n and n = 2, 4, 10 are zero.`;
    const rows = []; for (let k = 0; k <= NS; k += 2){ const d = hsHecke(k, 1) / 24, a2 = hsHecke(k, 2) / 24, a3 = hsHecke(k, 3) / 24; rows.push(`<tr${k === n ? ' style="font-weight:700"' : ''}><td>${k}</td><td>${k / 2}</td><td>${k + 2}</td><td>${d}</td><td>${a2}</td><td>${a3}</td><td>${hsFrac(hsLetter(k, 2))}</td><td>${hsFrac(hsLetter(k, 3))}</td></tr>`); }
    $('hs-tab').innerHTML = `<table class="tab" style="font-size:12px;border-collapse:collapse;width:100%"><thead><tr><th>n</th><th>spin</th><th>weight n + 2</th><th>d(n)</th><th>heckeTr n 2 / 24</th><th>heckeTr n 3 / 24</th><th>letter at 2</th><th>letter at 3</th></tr></thead><tbody>${rows.join('')}</tbody></table>`; }
  $('hs-note').innerHTML = `Everything drawn is computed in the browser from the half-steps, enumerated from the definition of Hur.halfSteps (all-even or all-odd doubled quaternions of norm p), and agrees with the Lean where the Lean states a value: the counts 24, 24, 96, zero up to spin 5/2 and at spin 5, 24·(1, −8, 12) at spin 3, 24·(1, 16, −156) at spin 4, 24·(2, 0, −600) at spin 6, 24·(1, −128, 6252) at spin 7, the letters 1/63, −1/7, −13/243, 1/9. Spin 8 (n = 16) is beyond what the Lean states. The three files are intake in intake/raw/plans_2026-11-17/ym_gap_newer and are not committed yet; HalfStepOperators has no recorded lake env lean output beside it (its .out is empty).`; }
function renderHSFacts(){ const L = n => lref('YangMills.' + n, 1);
  $('hs-facts').innerHTML = `<div>${L('HurwitzOrder.Hur.halfSteps')} the Hurwitz quaternions of norm p; ${L('HurwitzOrder.Hur.length_two')}, ${L('HurwitzOrder.Hur.length_three')} 24 and 96 of them; ${L('HurwitzOrder.Hur.halfSteps_three_oneClass')} the 96 of norm 3 are 24 times the q + 1 of the one class.</div>
    <div>${L('HalfStepLetters.symTr_scale')} the trace on the n-th symmetric power is homogeneous of degree n, so p^(−n/2)·symTr is the character at α/√p; ${L('HalfStepLetters.counts')} 24, 24, 96; ${L('HalfStepLetters.low_spins')} and ${L('HalfStepLetters.odd_spins')} the sums vanish up to spin 5/2 and at the half-integer spins to 13/2; ${L('HalfStepLetters.spin_three')}, ${L('HalfStepLetters.spin_four')}, ${L('HalfStepLetters.spin_five')}, ${L('HalfStepLetters.spin_six')}, ${L('HalfStepLetters.spin_seven')} the sums at spins 3 to 7; ${L('HalfStepLetters.sum_zero')} the half-steps of each norm add to zero; ${L('HalfStepLetters.letter_values')} 1/63, −1/7, −13/243, 1/9; ${L('HalfStepLetters.ramanujan_checked')} three values satisfy a<sub>p</sub>² ≤ 4p<sup>n+1</sup>.</div>
    <div>${L('HalfStepOperators.design')} and ${L('HalfStepOperators.spin_five_zero')} the summed operator is zero on spins 1/2 … 5/2 and 5; ${L('HalfStepOperators.units_projection')} and ${L('HalfStepOperators.units_trace')} the units sum to 2ⁿ·24 times a projection of rank 1, 1, 2, 1 at n = 6, 8, 12, 14; ${L('HalfStepOperators.hecke_spin_three')}, ${L('HalfStepOperators.hecke_spin_four')}, ${L('HalfStepOperators.hecke_spin_seven')} norm 2 and 3 act as −8, 12; 16, −156; −128, 6252 times it; ${L('HalfStepOperators.hecke_spin_six')} at spin 6, eigenvalues ±64 and −1836, 1236; ${L('HalfStepOperators.trace_link')} the operators' traces are 2ⁿ times the sums.</div>`; }
$('hsn').addEventListener('input', e => { HS.n = +e.target.value; renderHS(); });
['1', '2', '3'].forEach(k => $('hsp' + k).addEventListener('click', () => { HS.p = +k; renderHS(); }));
{ const wrap = $('w-hs3');
  wrap.addEventListener('pointerdown', e => { HS.drag = {x: e.clientX, y: e.clientY, yaw: HS.view.yaw, pitch: HS.view.pitch}; wrap.setPointerCapture(e.pointerId); wrap.style.cursor = 'grabbing'; });
  wrap.addEventListener('pointermove', e => { if (!HS.drag) return; HS.view.yaw = HS.drag.yaw + (e.clientX - HS.drag.x) * 0.01; HS.view.pitch = Math.max(-1.5, Math.min(1.5, HS.drag.pitch + (e.clientY - HS.drag.y) * 0.01)); renderHS(); });
  wrap.addEventListener('pointerup', () => { HS.drag = null; wrap.style.cursor = 'grab'; }); }
// ---------- the shells tree: the two-step walk from the origin onto the shells, counted from the lattice ----------
// fcc = D3, D4, E8 in standard coordinates, doubled so E8's half-integers stay integers (norm = Σ X²/4); every vector of norm ≤ 8 is enumerated,
// the roots are those of norm 2, and every two-step path origin → v → v + w (v, w roots) is counted by where it lands.
const STREE = {lat: 'E8', cache: {}};
function streeData(lat){ if (STREE.cache[lat]) return STREE.cache[lat];
  const n = lat === 'fcc' ? 3 : lat === 'D4' ? 4 : 8, vecs = [], X = new Array(n);
  const walk = (i, sq, vals, half) => { if (sq > 32) return; if (i === n){ const sum = X.reduce((a, b) => a + b, 0); if (half ? sum % 4 === 0 : (sum / 2) % 2 === 0) vecs.push(X.slice()); return; }
    for (const v of vals){ X[i] = v; walk(i + 1, sq + v * v, vals, half); } };
  walk(0, 0, [-4, -2, 0, 2, 4], false); if (lat === 'E8') walk(0, 0, [-5, -3, -1, 1, 3, 5], true);   // half-integers up to ±5/2: (±5/2, ±1/2, …) has norm 8
  const nrm = x => x.reduce((a, b) => a + b * b, 0) / 4, ip = (x, y) => x.reduce((a, b, i) => a + b * y[i], 0) / 4;
  const size = [0, 0, 0, 0, 0]; for (const x of vecs){ const m = nrm(x); if (m <= 8 && m % 2 === 0) size[m / 2]++; }
  const R = vecs.filter(x => nrm(x) === 2), N = R.length, v = R[0], c = [0, 0, 0, 0, 0]; for (const w of R) c[ip(v, w) + 2]++;
  const hits = [new Map(), new Map(), new Map(), new Map(), new Map()];
  for (const a of R) for (const b of R){ const s = ip(a, b) + 2, key = a.map((t, i) => t + b[i]).join(','); hits[s].set(key, (hits[s].get(key) || 0) + 1); }
  const reached = hits.map(h => h.size), ways = hits.map(h => { const k = [...h.values()]; return [Math.min(...k), Math.max(...k)]; });
  return STREE.cache[lat] = {lat, n, N, size, c, paths: c.map(x => N * x), reached, ways}; }
function renderStree(){ const S = streeData(STREE.lat), ANG = [180, 120, 90, 60, 0], ORD = ['2', '3', '4', '6', '∞'], small = 'class="lbl muted" style="font-size:10.5px"';
  ['fcc', 'D4', 'E8'].forEach(l => { $('strl-' + l).style.fontWeight = l === STREE.lat ? '700' : '400'; });
  { const b = $('c-strp'), W = Math.max(260, b.clientWidth), rho = Math.max(40, Math.min((W - 150) / 4, 120)), H = Math.round(2.25 * rho + 46), ox = W / 2, oy = H - 30;
    let sv = `<line x1="${ox - 2.1 * rho}" x2="${ox + 2.1 * rho}" y1="${oy}" y2="${oy}" style="stroke:var(--muted);stroke-opacity:.5"/>`;
    for (let k = 1; k <= 4; k++){ const r = rho * Math.sqrt(k); sv += `<path d="M${ox - r},${oy}A${r},${r} 0 0 1 ${ox + r},${oy}" style="fill:none;stroke:var(--muted);stroke-opacity:.45;stroke-dasharray:${k === 4 ? '2 4' : '5 4'}"/><text x="${ox - r - 3}" y="${oy + 14}" text-anchor="middle" ${small}>${k === 1 ? '√2' : k === 2 ? '2' : k === 3 ? '√6' : '√8'}</text>`; }
    const vx = ox + rho, mx = Math.max(...S.c);
    for (let s = 0; s <= 4; s++){ const th = ANG[s] * Math.PI / 180, tx = vx + rho * Math.cos(th), ty = oy - rho * Math.sin(th), wdt = 1.2 + 6 * Math.sqrt(S.c[s] / mx);
      sv += `<line x1="${vx}" y1="${oy}" x2="${tx}" y2="${ty}" style="stroke:var(--c${s % 2 ? 1 : 2});stroke-width:${wdt.toFixed(1)};stroke-linecap:round;stroke-opacity:.85"/><circle cx="${tx}" cy="${ty}" r="4" style="fill:var(--ink)"/>`
        + (() => { const dx = s === 1 ? -9 : s === 3 ? 9 : s === 4 ? 6 : s === 0 ? -6 : 0, an = s === 1 || s === 0 ? 'end' : s === 3 || s === 4 ? 'start' : 'middle', y1 = s === 2 ? ty - 22 : s === 0 || s === 4 ? ty - 9 : ty + 4, y2 = s === 2 ? ty - 9 : s === 0 || s === 4 ? ty + 16 : ty + 17;
          return `<text x="${tx + dx}" y="${y1}" text-anchor="${an}" class="lbl" style="font-size:11px;font-weight:600">${S.c[s]} at ${ANG[s]}°</text><text x="${tx + dx}" y="${y2}" text-anchor="${an}" ${small}>n = ${ORD[s]}, rung ${s}</text>`; })(); }
    sv += `<line x1="${ox}" y1="${oy}" x2="${vx}" y2="${oy}" style="stroke:var(--live);stroke-width:3"/><circle cx="${ox}" cy="${oy}" r="5" style="fill:var(--live)"/><circle cx="${vx}" cy="${oy}" r="5" style="fill:var(--live)"/><text x="${(ox + vx) / 2}" y="${oy - 6}" text-anchor="middle" class="lbl" style="font-size:11px;fill:var(--live);font-weight:700">v</text>`;
    b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${sv}</svg>`; }
  { const b = $('c-strt'), W = Math.max(260, b.clientWidth), H = 300, x0 = 26, x1 = W * 0.3, x2 = W * 0.52, yO = H / 2, ys = s => 24 + (4 - s) * (H - 48) / 4, mp = Math.max(...S.paths);
    const node = (x, y, cnt, lab, anchor) => `<circle cx="${x}" cy="${y}" r="${(3 + 2.2 * Math.log10(cnt + 1)).toFixed(1)}" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.6"/>` + (lab ? `<text x="${x + (anchor === 'end' ? -10 : 10)}" y="${y + 4}" text-anchor="${anchor || 'start'}" class="lbl" style="font-size:11px">${lab}</text>` : '');
    let sv = `<line x1="${x0}" y1="${yO}" x2="${x1}" y2="${yO}" style="stroke:var(--live);stroke-width:${(1.2 + 6 * Math.sqrt(S.N / mp)).toFixed(1)}"/><text x="${(x0 + x1) / 2}" y="${yO - 8}" text-anchor="middle" ${small}>${S.N} steps</text>`;
    for (let s = 0; s <= 4; s++) sv += `<path d="M${x1},${yO} C${(x1 + x2) / 2},${yO} ${(x1 + x2) / 2},${ys(s)} ${x2},${ys(s)}" style="fill:none;stroke:var(--c${s % 2 ? 1 : 2});stroke-width:${(1.2 + 6 * Math.sqrt(S.paths[s] / mp)).toFixed(1)};stroke-opacity:.8"/>`;
    sv += node(x0, yO, 1, '') + `<text x="${x0}" y="${yO + 22}" text-anchor="middle" ${small}>origin</text>` + node(x1, yO, S.N, '') + `<text x="${x1}" y="${yO + 24}" text-anchor="middle" ${small}>shell 1: ${S.N}</text>`;
    for (let s = 0; s <= 4; s++){ const w = S.ways[s], k = w[0] === w[1] ? String(w[0]) : w[0] + '–' + w[1], name = s ? `shell ${s} (${S.size[s].toLocaleString('en-US')})` : 'origin';
      sv += node(x2, ys(s), S.reached[s], `${name}: ${S.reached[s].toLocaleString('en-US')} reached, ${k} way${k === '1' ? '' : 's'} each`); }
    b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${sv}</svg>`; }
  const k = s => S.ways[s][0] === S.ways[s][1] ? S.ways[s][0] : S.ways[s].join('–');
  $('str-cap').textContent = `From the origin the first step reaches the ${S.N} roots, shell 1. From a root v the second step w lands on the shell fixed by the angle between them: neighbours at angle 2x sum to 4cos²x times the squared length, so at 180°, 120°, 90°, 60° and 0°, the orders n = 2, 3, 4, 6 and v itself, the sum lands at 0, 1, 2, 3, 4 times |v|²: the origin and the shells at radius √2, 2, √6, √8, the rungs of the torsion ladder. That geometry is the same for every lattice of norm-2 roots. Only the counts change, and for ${S.lat} they are ${S.c.join(', ')} from one root. Counted here over all ${S.N}² = ${(S.N * S.N).toLocaleString('en-US')} two-step paths: the origin is reached ${k(0)} ways, each root ${k(1)} ways, each of the ${S.size[2].toLocaleString('en-US')} vectors of shell 2 in ${k(2)} ways (${S.reached[2] === S.size[2] ? 'all of them' : S.reached[2] + ' of them'}), each of the ${S.size[3].toLocaleString('en-US')} of shell 3 in ${k(3)} (${S.reached[3] === S.size[3] ? 'all of them' : S.reached[3] + ' of them'}), and of shell 4's ${S.size[4].toLocaleString('en-US')} only the ${S.reached[4]} vectors 2v, once each.${S.lat === 'E8' ? ' For E8 that is roots_to_shells: 240 · 126 = 2160 · 14 and 240 · 56 = 6720 · 2, so the divisors 14 and 2 are the number of ways a vector of shell 2 or 3 splits into two roots at 90° or 60°.' : ''} The counts are a computation in the browser over the lattice vectors, not a Lean statement.`;
  $('str-facts').innerHTML = `<div>${lref('RH.ShellLadder.sum_of_neighbours_ladder', 1)} two vectors of one length at angle 2π/n sum to ladderS n times the squared length; ${lref('RH.ShellLadder.shells_are_rungs', 1)} at 120°, 90°, 60° that is 1, 2, 3 times; ${lref('RH.ShellLadder.fcc_shell_of_neighbours', 1)} in fcc the sum of two roots has norm 2, 4, 6, 8 as their inner product is −1, 0, 1, 2.</div>
    <div>${lref('RH.TouchStep.root_interactions', 1)} an E8 root meets 126 roots at 90° and 56 at 60°; ${lref('RH.TouchStep.roots_to_shells', 1)} r(1) = 240, r(2) · 14 = 240 · 126, r(3) · 2 = 240 · 56; ${lref('RH.TouchStep.chain_two_three', 1)} 126/14 and 56/2 are the touch cubic at p = 2 and 3.</div>`; }
['fcc', 'D4', 'E8'].forEach(l => $('strl-' + l).addEventListener('click', () => { STREE.lat = l; renderStree(); }));
let TSN = 7, TSRUN = 0;
function renderTouchFacts(){
  $('touch-facts').innerHTML = `<div>${lref('RH.TouchStep.touch_eq', 1)} touch D = ½ log(D − 1); ${lref('RH.TouchStep.ergospheres_touch', 1)} √(D − 1)/2 · cosh(touch D) = D/4: the two ergosurfaces meet there, at the radius M the flip fixes.</div>
    <div>${lref('RH.TouchStep.isWindow_succ_iff_touch', 1)} a window of level n + 1 is a smooth even function vanishing beyond touch(n + 2); ${lref('RH.TouchStep.frequency_eq_touch', 1)} log n = 2 · touch(n + 1); ${lref('RH.TouchStep.prime_enters_at_touch', 1)} on a window of level n + 1 the autocorrelation is 0 at 2 · touch(n + 2), the point where n + 2 enters.</div>
    <div>${lref('RH.TouchStep.touch_ratio', 1)} touch(n + 2)/touch(n + 1) = log(n + 1)/log n; ${lref('RH.TouchStep.top_point_at_edge', 1)} log(n + 1)/λ = 2 · touch(n + 1); ${lref('RH.TouchStep.weilForm_eq_stretch_residual', 1)} on a pole-free window of level n + 1, weilForm n g = λ · stepResidual λ n g.</div>
    <div>Doors that say RH again: ${lref('RH.TouchStep.rh_iff_touch_step', 1)} (the step from each rung to the next) and ${lref('RH.TouchStep.rh_iff_stretch_residual', 1)} (the residual is non-negative at every stretch). Open input: that step, which is <span class="mono">widen_core_ge_three</span>.</div>
    <div>${lref('RH.TouchStep.touch_equation', 1)} (√p/2) cosh(touch(p + 1)) = (p + 1)/4; ${lref('RH.TouchStep.e8_hecke_frequency', 1)} σ₃(p) = e<sup>3τ</sup> · 2cosh 3τ; ${lref('RH.TouchStep.e8_hecke_cubic', 1)} = e<sup>3τ</sup>(x³ − 3x), x = 2cosh τ; ${lref('RH.TouchStep.e8_shell_touch', 1)} r<sub>E8</sub>(p) = 240 · e<sup>3τ</sup> · 2cosh 3τ, p prime; ${lref('RH.TouchStep.rung8_gap', 1)} the horizons of rung 8 are 7/2 and ½, three apart.</div>
    <div>${lref('RH.TouchStep.root_interactions', 1)} a root meets 126 roots at 90° and 56 at 60°; ${lref('RH.TouchStep.roots_to_shells', 1)} r(1) = 240, r(2) · 14 = 240 · 126, r(3) · 2 = 240 · 56; ${lref('RH.TouchStep.chain_two_three', 1)} 126/14 and 56/2 are the cubic at p = 2 and 3. No Lean statement derives the divisors 14 and 2 from the roots; the shells tree below counts them in the browser, as the number of ways a vector of shell 2 or 3 splits into two roots at 90° or 60°.</div>`;
  $('touch-note').innerHTML = `Pictures of the definitions evaluated in the browser. The root counts are computed by the page's generator from Mathlib's E8 Cartan matrix (each of the 240 roots sees the same counts); the shells r(n) = 240σ₃(n) are the sealed <span class="mono">rE8_eq</span>. TouchStep is intake with no recorded <span class="mono">lake env lean</span> output beside it; its commits record exit 0 and the standard axioms.`; }
function renderTouch(){ const n = TSN, lam = Math.log(n + 1) / Math.log(n), tau = Math.log(n) / 2, x = 2 * Math.cosh(tau);
  $('tsn').value = n; $('tsnv').textContent = n;
  const b = $('c-tsd'), W = Math.max(320, b.clientWidth), H = 230, m = {l: 100, r: 14, t: 16, b: 30}, U = Math.log(41) * 1.02;
  const f = frame(W, H, m, [0, U], [0, 1], {yt: [], xlab: 'u, the frequency', xt: [0, 1, 2, 3]});
  const yA = 0.6, yB = 0.08, h = 0.34, pts = [];
  for (let k = 2; k <= n + 1; k++){ const v = tsVM(k); if (v > 0) pts.push([k, v / Math.sqrt(k)]); }
  const hmax = Math.max(...pts.map(q => q[1]), 0.5);
  let s = f.s + `<rect x="${f.sx(0)}" y="${m.t}" width="${f.sx(Math.log(n)) - f.sx(0)}" height="${H - m.t - m.b}" style="fill:var(--accent);opacity:.12"/>`
    + `<line x1="${f.sx(Math.log(n))}" x2="${f.sx(Math.log(n))}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--accent);stroke-dasharray:4 3"/>`
    + `<text x="${f.sx(Math.log(n)) + 4}" y="${m.t + 4}" class="lbl" style="font-size:10.5px;fill:var(--accent)">log ${n} = 2τ<tspan font-size="8" dy="3">${n + 1}</tspan></text>`;
  [[yA, `level ${n + 1}`, 1, 'var(--c1)'], [yB, 'compressed by λ', lam, 'var(--c2)']].forEach(([y0, lab, d, col]) => {
    s += `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(y0)}" y2="${f.sy(y0)}" style="stroke:var(--line)"/><text x="${m.l - 6}" y="${f.sy(y0) + 3}" text-anchor="end" class="lbl" style="font-size:10.5px">${lab}</text>`;
    pts.forEach(([k, w]) => { const u = Math.log(k) / d, top = k === n + 1, X = f.sx(u), Y0 = f.sy(y0), Y1 = f.sy(y0 + h * w / hmax);
      s += `<line x1="${X}" x2="${X}" y1="${Y0}" y2="${Y1}" style="stroke:${col};stroke-width:${top ? 3.2 : 2};opacity:${top ? 1 : 0.75}"/>`;
      if (top || k <= 5) s += `<text x="${X}" y="${Y1 - 4}" text-anchor="middle" class="lbl" style="font-size:${top ? 11 : 9.5}px;${top ? 'font-weight:650' : ''}">${k}</text>`; }); });
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${s}</svg>`;
  const nxt = tsVM(n + 1) > 0;
  $('tsd-cap').innerHTML = `Top row: the points log m, m ≤ ${n + 1}, where the prime powers sit in the prime sum of level ${n + 1}. Bottom row: the same points divided by λ = log ${n + 1}/log ${n} = ${lam.toFixed(4)}, the ratio of the touch angles of rungs ${n + 2} and ${n + 1}. The top point lands on log ${n}, the edge of a level-${n} window's reach, where the autocorrelation vanishes. ${nxt ? `${n + 1} is a prime power, so this step adds a term.` : `${n + 1} is not a prime power, so the prime sum does not change at this step (<span class="mono">weilForm_succ_of_not_primePow</span>).`}`;
  const prime = tsPrime(n), sig = tsSig3(n), e3 = Math.exp(3 * tau), c3 = 2 * Math.cosh(3 * tau), cub = x ** 3 - 3 * x;
  $('ts-stats').innerHTML = [
    [tau.toFixed(4), `τ = touch(${n + 1}) = ½ log ${n}`],
    [lam.toFixed(4), `λ = log ${n + 1}/log ${n}, the stretch`],
    [x.toFixed(4), `x = 2cosh τ = √${n} + 1/√${n}`],
    [(Math.sqrt(n) / 2 * Math.cosh(tau)).toFixed(4), `(√${n}/2) cosh τ, equal to (${n} + 1)/4 = ${((n + 1) / 4).toFixed(4)}`],
    [(e3 * c3).toFixed(1), `e<sup>3τ</sup> · 2cosh 3τ = ${n}³ + 1; the cubic e<sup>3τ</sup>(x³ − 3x) = ${(e3 * cub).toFixed(1)}`],
    [String(sig), `σ₃(${n})${prime ? ` = ${n}³ + 1: ${n} is prime` : `, not ${n}³ + 1: ${n} is not prime`}`],
    [String(240 * sig), `the E8 shell r(${n}) = 240σ₃(${n})`],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  const r = $('c-tsr'), W2 = Math.max(280, r.clientWidth), H2 = 250, cx = W2 / 2, cy = H2 - 44, R0 = Math.min(W2 / 2 - 44, H2 - 84);
  let t = `<path d="M${cx - R0},${cy} A${R0},${R0} 0 0 1 ${cx + R0},${cy}" style="fill:none;stroke:var(--line)"/><line x1="${cx - R0 - 12}" x2="${cx + R0 + 12}" y1="${cy}" y2="${cy}" style="stroke:var(--line)"/>`;
  const cmax = Math.max(...D.rootpair.map(q => q[1]));
  D.rootpair.forEach(([ip, c]) => { const ang = Math.acos(ip / 2), L = R0 * (0.2 + 0.8 * Math.sqrt(c / cmax)), co = Math.cos(ang), si = Math.sin(ang);
    const col = ip === 1 ? 'var(--c2)' : ip === 0 ? 'var(--c1)' : 'var(--muted)';
    t += `<line x1="${cx}" y1="${cy}" x2="${cx + L * co}" y2="${cy - L * si}" style="stroke:${col};stroke-width:${ip === 1 || ip === 0 ? 4 : 2};stroke-linecap:round"/>`
      + `<text x="${cx + L * co + (si < 0.1 ? 0 : 9 * si)}" y="${cy - L * si + (si < 0.1 ? -8 : 9 * co + 4)}" text-anchor="${si < 0.1 ? 'middle' : co < -0.1 ? 'end' : 'start'}" class="lbl" style="font-size:12px;font-weight:600">${c}</text>`
      + `<text x="${cx + (R0 + 4) * co}" y="${si < 0.1 ? cy + 18 : cy - (R0 + 24) * si + 4}" text-anchor="middle" class="lbl muted" style="font-size:10px">${Math.round(ang * 180 / Math.PI)}°</text>`; });
  t += `<circle cx="${cx}" cy="${cy}" r="3.5" style="fill:var(--ink)"/>`;
  r.innerHTML = `<svg viewBox="0 0 ${W2} ${H2}">${t}</svg>`;
  $('tsr-cap').innerHTML = `The 240 roots seen from one of them, by angle (inner products ${D.rootpair.map(q => q[0]).join(', ')}): ${D.rootpair.map(q => q[1]).join(', ')}. The rays at 0° and 180° are the root itself and its negative. Ray length grows with the count. 126/14 = 9 = σ₃(2) and 56/2 = 28 = σ₃(3), the shells of 2 and 3 over the first shell.`;
  const q = $('c-tss'), W3 = Math.max(280, q.clientWidth), H3 = 250, m3 = {l: 40, r: 12, t: 12, b: 30}, M = 40;
  const f3 = frame(W3, H3, m3, [1.5, M + 0.5], [0.95, 1.22], {xlab: 'm', yt: [1, 1.05, 1.1, 1.15, 1.2]});
  let u = f3.s; const bw = Math.max(2, (W3 - m3.l - m3.r) / (M + 1) * 0.7);
  for (let k = 2; k <= M; k++){ const v = tsSig3(k) / (k ** 3 + 1), pr = tsPrime(k), X = f3.sx(k), vt = Math.min(v, 1.22);
    if (k === n) u += `<rect x="${X - bw / 2 - 3}" y="${m3.t}" width="${bw + 6}" height="${H3 - m3.t - m3.b}" style="fill:var(--accent);opacity:.13"/><text x="${X}" y="${m3.t + 10}" text-anchor="middle" class="lbl" style="font-size:10px;fill:var(--accent)">${k}</text>`;
    u += `<rect x="${X - bw / 2}" y="${f3.sy(vt)}" width="${bw}" height="${Math.max(1.5, f3.sy(0.95) - f3.sy(vt))}" style="fill:${pr ? 'var(--c1)' : 'var(--muted)'};opacity:${k === n ? 1 : 0.55}"/>`;
  }
  u += `<line x1="${m3.l}" x2="${W3 - m3.r}" y1="${f3.sy(1)}" y2="${f3.sy(1)}" style="stroke:var(--ink);stroke-dasharray:4 3"/>`;
  q.innerHTML = `<svg viewBox="0 0 ${W3} ${H3}">${u}</svg>`;
  $('tss-cap').innerHTML = `σ₃(m) over e<sup>3τ</sup> · 2cosh 3τ = m³ + 1, with τ = touch(m + 1), for m = 2 … ${M}: exactly 1 at every prime (coloured) and above 1 at every other m, where σ₃ counts more divisors. The touch formula is the shell of a prime, not of every m.`;
}
$('tsn').addEventListener('input', () => { TSRUN++; $('tsplay').textContent = 'Climb'; TSN = +$('tsn').value; renderTouch(); });
$('tsplay').addEventListener('click', () => { if ($('tsplay').textContent === 'Stop'){ TSRUN++; $('tsplay').textContent = 'Climb'; return; }
  const tok = ++TSRUN; $('tsplay').textContent = 'Stop'; if (TSN >= 40) TSN = 2;
  const go = () => { if (tok !== TSRUN) return; if (TSN >= 40){ $('tsplay').textContent = 'Climb'; return; } TSN++; renderTouch(); setTimeout(go, 650); }; renderTouch(); setTimeout(go, 650); });

const hpZ = y => 2 * y * y * (3 - y) / (1 - y) ** 3, hpY = d => (Math.sqrt(d - 1) - 1) / (Math.sqrt(d - 1) + 1), HP_YH = 2 - Math.sqrt(3);
let HPD = 3, HPRUN = 0;
function renderHPFacts(){
  $('hp-facts').innerHTML = `<div>${lref('RH.HawkingPage.z', 1)} z(y) = 2y²(3 − y)/(1 − y)³; ${lref('RH.HawkingPage.z_yH', 1)} z(2 − √3) = 1, the Hagedorn point.</div>
    <div>${lref('RH.HawkingPage.yRung_eq_tanh_touch', 1)} y<sub>D</sub> = tanh(½ · ½ log(r₊/r₋)), half the rung's touch angle; ${lref('RH.HawkingPage.yRung_four', 1)} y₄ = y<sub>H</sub>; ${lref('RH.HawkingPage.hagedorn_iff_photon_rung', 1)} z(y<sub>D</sub>) = 1 iff D = 4; ${lref('RH.HawkingPage.hagedorn_eq_rung_ratio', 1)} ((1 + y<sub>H</sub>)/(1 − y<sub>H</sub>))² = κ₋/κ₊ of the photon rung, which is 3.</div>
    <div>${lref('RH.HawkingPage.polyakovMass_rung', 1)} 1 − z(y<sub>D</sub>) = √(D − 1)(4 − D)/2; ${lref('RH.HawkingPage.confined_iff', 1)} z(y<sub>D</sub>) ≤ 1 iff D ≤ 4; ${lref('RH.HawkingPage.confined_iff_temp', 1)} the same as the inner horizon's temperature κ₋/2π being at most the photon rung's; ${lref('RH.HawkingPage.hagedorn_rung_definite', 1)} the Hagedorn rung itself is definite.</div>
    <div>Doors: ${lref('RH.HawkingPage.rh_iff_confined_rungs', 1)} RH iff every confined rung is definite; ${lref('RH.HawkingPage.riemannHypothesis_of_confined_rungs', 1)}; both on the sealed <span class="mono">RH.KerrComplexTime.rh_iff_corner</span>. Open input: <span class="mono">RungDefinite D</span> for 2 &lt; D &lt; 4.</div>`;
  $('hp-note').innerHTML = ((D.loc || {})['RH.HawkingPage.rh_iff_confined_rungs'] ? `HawkingPage is a whole-file module (<span class="mono">Vendor/Whole/Nov16/HawkingPage.lean</span>, in statements.lock), sealed after dag/routes.jsonl was last generated, so its statements carry no status from it yet. ` : '') + `Pictures of the definitions z and y<sub>D</sub> evaluated in the browser. y<sub>H</sub> = 2 − √3 is also 1/(2 + √3), the unit <span class="mono">ladderS 12</span> of the intake file TwelveFold (the mode count of the square and hexagonal lattices together). It is the same number; no Lean statement joins the two readings.`; }
function renderHP(){ const d = HPD, y = hpY(d), z = hpZ(y), m2 = Math.sqrt(d - 1) * (4 - d) / 2, hag = Math.abs(d - 4) < 0.005, conf = d < 4 && !hag;
  const col = conf ? 'var(--c1)' : hag ? 'var(--accent)' : 'var(--c2)';
  $('hpd').value = d; $('hpdv').textContent = d.toFixed(2);
  const b = $('c-hpz'), W = Math.max(280, b.clientWidth), H = 260, m = {l: 40, r: 12, t: 12, b: 30}, Y1 = 0.5, f = frame(W, H, m, [0, Y1], [0, 3], {xlab: 'y', yt: [0, 1, 2, 3]});
  const pts = []; for (let i = 0; i <= 400; i++){ const v = Y1 * i / 400; if (hpZ(v) > 3.05) break; pts.push([v, hpZ(v)]); }
  let s = f.s + `<rect x="${f.sx(0)}" y="${f.sy(1)}" width="${f.sx(HP_YH) - f.sx(0)}" height="${f.sy(0) - f.sy(1)}" style="fill:var(--c1);opacity:.12"/>`
    + `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(1)}" y2="${f.sy(1)}" style="stroke:var(--ink);stroke-dasharray:4 3"/>`
    + `<line x1="${f.sx(HP_YH)}" x2="${f.sx(HP_YH)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--accent);stroke-dasharray:4 3"/>`
    + `<text x="${f.sx(HP_YH) + 4}" y="${m.t + 10}" class="lbl" style="font-size:10.5px;fill:var(--accent)">y<tspan font-size="8" dy="3">H</tspan><tspan dy="-3"> = 2 − √3: rung 4</tspan></text>`
    + `<text x="${f.sx(0.02)}" y="${f.sy(1) - 6}" class="lbl muted" style="font-size:10.5px">confined, z &lt; 1</text>`
    + `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  [2.5, 3, 3.5, 4, 5, 6, 8, 10].forEach(D_ => { const yy = hpY(D_), zz = hpZ(yy); if (yy <= Y1 && zz <= 3) s += `<circle cx="${f.sx(yy)}" cy="${f.sy(zz)}" r="2.6" style="fill:var(--muted)"/><text x="${f.sx(yy) - 5}" y="${f.sy(zz) - 5}" text-anchor="end" class="lbl muted" style="font-size:9.5px">${D_}</text>`; });
  if (y <= Y1 && z <= 3) s += `<circle cx="${f.sx(y)}" cy="${f.sy(z)}" r="6" style="fill:${col};stroke:var(--panel);stroke-width:2"/>`;
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${s}</svg>`;
  $('hpz-cap').innerHTML = `The free theory's letter count against y = e<sup>−β/2</sup>. Grey dots: the rungs 2.5 … 10 at y<sub>D</sub>; large dot: rung ${d.toFixed(2)}${y > Y1 || z > 3 ? ' (off the drawn range)' : ''}.`;
  const c = $('c-hpm'), W2 = Math.max(280, c.clientWidth), f2 = frame(W2, H, m, [2, 12], [-15, 2.5], {xlab: 'D', yt: [-15, -10, -5, 0]});
  const q = []; for (let i = 0; i <= 200; i++){ const D_ = 2 + 10 * i / 200; q.push([D_, Math.sqrt(D_ - 1) * (4 - D_) / 2]); }
  const t = f2.s + `<rect x="${f2.sx(2)}" y="${m.t}" width="${f2.sx(4) - f2.sx(2)}" height="${H - m.t - m.b}" style="fill:var(--c1);opacity:.12"/>`
    + `<text x="${f2.sx(2.1)}" y="${m.t + 12}" class="lbl" style="font-size:10.5px">2 &lt; D &lt; 4: the open input</text>`
    + `<line x1="${f2.sx(4)}" x2="${f2.sx(4)}" y1="${m.t}" y2="${H - m.b}" style="stroke:var(--accent);stroke-dasharray:4 3"/>`
    + `<text x="${f2.sx(4) + 4}" y="${H - m.b - 8}" class="lbl" style="font-size:10.5px;fill:var(--accent)">the photon rung</text>`
    + `<path d="${path(q, f2.sx, f2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`
    + `<circle cx="${f2.sx(d)}" cy="${f2.sy(m2)}" r="6" style="fill:${col};stroke:var(--panel);stroke-width:2"/>`;
  c.innerHTML = `<svg viewBox="0 0 ${W2} ${H}">${t}</svg>`;
  $('hpm-cap').innerHTML = `m₁² = 1 − z(y<sub>D</sub>) = √(D − 1)(4 − D)/2 against the rung: positive (confined) for D &lt; 4, zero at the photon rung, negative (deconfined) above.`;
  $('hp-stats').innerHTML = [
    [(Math.log(d - 1) / 2).toFixed(4), `τ<sub>D</sub> = ½ log(D − 1), the touch angle`],
    [y.toFixed(5), `y<sub>D</sub> = tanh(τ<sub>D</sub>/2)`],
    [z.toFixed(5), `z(y<sub>D</sub>)`],
    [m2.toFixed(5), `m₁² = 1 − z = √(D − 1)(4 − D)/2`],
    [hag ? 'Hagedorn' : conf ? 'confined' : 'deconfined', hag ? 'D = 4, the photon rung' : conf ? 'D &lt; 4: RH asks this rung to be definite' : 'D &gt; 4: not in the door’s hypothesis'],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
}
$('hpd').addEventListener('input', () => { HPRUN++; $('hpplay').textContent = 'Heat through the rungs'; HPD = +$('hpd').value; renderHP(); });
$('hpplay').addEventListener('click', () => { if ($('hpplay').textContent === 'Stop'){ HPRUN++; $('hpplay').textContent = 'Heat through the rungs'; return; }
  const tok = ++HPRUN; $('hpplay').textContent = 'Stop'; if (HPD >= 11.99) HPD = 2.02;
  const go = () => { if (tok !== HPRUN) return; HPD = Math.min(12, HPD + 0.03); renderHP(); if (HPD >= 12){ $('hpplay').textContent = 'Heat through the rungs'; return; } requestAnimationFrame(go); }; go(); });

let TWP = 3, TWT = 1;
function renderTWFacts(){
  $('tw-facts').innerHTML = `<div>${lref('RH.Bootstrap.Midpoint.poissonK_twist')} P<sub>−r</sub>(θ) = P<sub>r</sub>(θ + π); ${lref('RH.Bootstrap.Midpoint.prograde_retrograde')} P<sub>r</sub>(θ) + P<sub>−r</sub>(θ) = 2P<sub>r²</sub>(2θ) for 0 ≤ r &lt; 1; ${lref('RH.Bootstrap.Midpoint.euler_pair')} (1 − P<sub>r</sub>) + (1 − P<sub>−r</sub>) = 2(1 − P<sub>r²</sub>(2θ)).</div>
    <div>${lref('RH.Bootstrap.Midpoint.term_lower')} 1 − P<sub>q</sub>(φ) ≥ −2q/(1 − q) for 0 ≤ q &lt; 1. No door applies these; the golden field's door needs GoldenRH, which is RH and the same statement for L(·, χ₅) together.</div>`;
  $('tw-note').innerHTML = `Pictures of poissonK evaluated in the browser. Not tested, and said so in the intake notes: the Ward factor under the twist.`; }
function renderTW(){ const p = TWP, tw = TWT, r = 1 / Math.sqrt(p), P = (rr, th) => (1 - rr * rr) / (1 - 2 * rr * Math.cos(th) + rr * rr);
  $('twp').value = p; $('twpv').textContent = p.toFixed(2); $('twt').value = tw; $('twtv').textContent = tw.toFixed(2);
  const fl1 = -2 * r / (1 - r), fl2 = -2 * r * r / (1 - r * r);
  const b = $('c-tw'), W = Math.max(300, b.clientWidth), H = 280, m = {l: 44, r: 12, t: 12, b: 30}, ylo = Math.min(-0.5, fl1 * 1.08);
  const f = frame(W, H, m, [0, 2 * Math.PI], [ylo, 1.6], {xlab: 'θ = τ log p', xt: [0, Math.PI / 2, Math.PI, 1.5 * Math.PI, 2 * Math.PI], xfmt: v => ['0', 'π/2', 'π', '3π/2', '2π'][Math.round(v / (Math.PI / 2))]});
  const A = [], B = [], Mn = [], Q = [];
  for (let i = 0; i <= 720; i++){ const th = 2 * Math.PI * i / 720, a = 1 - P(r, th), c = 1 - P(r, th + tw * Math.PI);
    A.push([th, a]); B.push([th, c]); Mn.push([th, (a + c) / 2]); Q.push([th, 1 - P(r * r, 2 * th)]); }
  let s = f.s;
  [[fl1, 'one term ≥ −2/(√p − 1)', 'var(--c1)'], [fl2, 'the pair ≥ −2/(p − 1)', 'var(--accent)']].forEach(([v, l, cl]) => {
    s += `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(v)}" y2="${f.sy(v)}" style="stroke:${cl};stroke-dasharray:2 3;opacity:.8"/><text x="${W - m.r - 4}" y="${f.sy(v) + 12}" text-anchor="end" class="lbl" style="font-size:10px;fill:${cl}">${l}</text>`; });
  s += `<path d="${path(A, f.sx, f.sy)}" style="fill:none;stroke:var(--c1);stroke-width:2"/><path d="${path(B, f.sx, f.sy)}" style="fill:none;stroke:var(--c2);stroke-width:2"/>`
    + `<path d="${path(Mn, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.6"/>`
    + `<path d="${path(Q, f.sx, f.sy)}" style="fill:none;stroke:var(--accent);stroke-width:2.5;stroke-dasharray:6 4;opacity:${tw > 0.995 ? 1 : 0.35}"/>`;
  b.innerHTML = `<svg viewBox="0 0 ${W} ${H}">${s}</svg>`;
  const gap = Math.max(...Mn.map((q, i) => Math.abs(q[1] - Q[i][1])));
  $('tw-cap').innerHTML = `r = 1/√p = ${r.toFixed(4)}. At t = 1 the mean of the prograde and retrograde terms is the term of p² at the doubled angle (dashed); at t = ${tw.toFixed(2)} the largest gap between the mean and that term is ${gap.toExponential(2)}.`;
  const mA = Math.min(...A.map(q => q[1])), mM = Math.min(...Mn.map(q => q[1]));
  $('tw-stats').innerHTML = [
    [mA.toFixed(4), 'the lowest value of one term, 1 − P<sub>r</sub>'],
    [fl1.toFixed(4), '−2r/(1 − r) = −2/(√p − 1), its floor'],
    [mM.toFixed(4), `the lowest value of the mean at t = ${tw.toFixed(2)}`],
    [fl2.toFixed(4), '−2r²/(1 − r²) = −2/(p − 1), the floor of the term of p²'],
    [(r * r).toFixed(4), 'r² = 1/p, the radius of the term of p²'],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
}
$('twp').addEventListener('input', () => { TWP = +$('twp').value; renderTW(); });
$('twt').addEventListener('input', () => { TWT = +$('twt').value; renderTW(); });

function renderAll(){ renderHome(); renderSpin(); renderErgo(); renderWL(); renderPR(); renderTouch(); renderStree(); renderHP(); renderTW(); renderHS(); renderYT(); renderYB(); renderZ2(); rootPlot($('c-d4'), D.d4xy, D.d4r, D.D4, true, 6); renderE8(); drawChain(); renderChainSide(); renderStrips(); renderE8Trace(); renderBShell(); renderShells(); renderW8(); renderFan(); renderFanStrip(); renderK3(); drawK3B(); renderHodge(); renderGold(); renderWick(); renderWalk(); }
requestAnimationFrame(es3Loop); renderGoldFacts(); renderHomeFacts(); renderSpinFacts(); renderErgoFacts(); renderYTFacts(); renderYBFacts(); renderChain(); renderE8Facts(); $('e8flip-cap').textContent = e8CapText(); $('chflip-cap').textContent = chFlipCap(); renderW8Facts(); renderFanFacts(); renderK3Facts(); renderAll(); W8RAF = requestAnimationFrame(w8Loop); requestAnimationFrame(k3Loop);

renderWLFacts(); renderPRFacts(); renderTouchFacts(); renderHPFacts(); renderTWFacts(); renderHSFacts();
const setHdr = () => document.documentElement.style.setProperty('--hdr', document.querySelector('header').offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
document.addEventListener('click', e => { const d = document.querySelector('header details'); if (d.open && !d.contains(e.target)) d.open = false; });
document.querySelectorAll('header details nav a').forEach(a => a.addEventListener('click', () => { a.closest('details').open = false; }));
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(renderAll, 150); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
