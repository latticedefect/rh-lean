#!/usr/bin/env python3
"""scripts/resultsview.py — write dag/viewer/results.html: the intake of 2026-11-11 and 11-12, then the intake of 2026-11-08,
read against the pictures of the other pages.

2026-11-11 and 11-12, first: the level ladder of three fields (ζ, ℚ(i), ℚ(√−3)) with the levels proved in Lean and the prime
powers each field switches on; the flow of the photon-free ground state's transform zeros onto the zeros of the field's ζ; the
Satake angles of Brandt Hecke eigenvalues at p ≤ 13 against Sato–Tate and Serre's p-adic Plancherel measure, with the photon's
imaginary angle; the modular group's two elliptic points and their lattices ℤ[i], ℤ[ω]; and where each new Lean module and receipt
sits on the routes. Lean data from dag/routes.jsonl (sealed) and dag/intake_graph.jsonl (intake, axioms read off Lean by
scripts/intake_graph.py); numbers from the receipts named; lattice points and prime types computed in the browser from their
definitions.

2026-11-08, below: level 3 on the ladder of levels (with the steps of its kernel proof and its margin), the strip of
rung D drawn as a Kerr hole with a movable test zero (the mode map, the photon, helicity), and a level slider on which the prime
orbits switch on as the window widens (the Weil form as a Hodge index). Statuses of DAG statements come from dag/routes.jsonl.
Intake results are named with the axiom line of their recorded `lake env lean` output (the .out beside each file); the level-3
theorem is read from routes.jsonl when it is there and from its intake file otherwise. Numbers come from the receipts named.
ζ's zeros, the Hecke values and the orbit weights are computed in the browser (float64): pictures of the definitions, not
receipts and not statuses. No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3."""
import cmath, json, math, os, re
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

I = 'intake/raw/plans_2026-11-08'
L3 = 'RH.LevelThree.KernelBlock.pfLevel_three_kernel'
L3_FILE = f'{I}/level_three/kernel_block/KernelBlock/LevelThree.lean'
NAMED = [
    'RH.Stitch.riemannHypothesis_of_widen_core', 'RH.Stitch.TransferStep.widen_core', 'RH.Stitch.TransferStep.widen_core_iff',
    'RH.Stitch.B2.photonFree_le_two', 'RH.Thesis.Transfer.pfLevel_mono', 'RH.Thesis.PhotonFree.photonFree_iff_rh',
    'RH.Hodge.weil_hodgeHyp_iff_index_le_one', 'RH.E8Hodge.lattice_hodge_index', 'RH.E8Hodge.lattice_signature_1_9',
    'RH.DLadder.ZE8_eq_zeta', 'RH.DimensionCollapse.rh_iff_e8Lines', 'RH.FoldOrbits.re_rungRefl', L3,
    'RH.Stitch.TransferStep.widen_core_ge_three', 'RH.Stitch.TransferStep.widen_core_two',
    'RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves', 'RH.FillM8.BrandtCert.ramanujan_sq',
    'RH.FoldOrbits.rungRefl_fixed_iff', 'RH.FoldOrbits.eis_dirichlet',
    'RH.Thesis.PackingMass.eichler41', 'RH.Thesis.PackingMass.eichler83', 'RH.Thesis.PackingMass.eichler167',
    'RH.DLadder.thetaE8MF_eq_E4', 'RH.DLadder.ZE8_eq_zeta',
    'RH.LadderRing.leech_values', 'RH.LadderRing.leechForm_apply', 'RH.LadderRing.tau_values', 'Thermo47.leech_shells',
    'Thermo47.e8_shells', 'RH.CascadeBridge.D16Rung.rPair_eq', 'RH.CascadeBridge.D16Rung.ZPair_eq_zeta',
    'RH.Doubling.sigma7_convolution', 'RH.Doubling.E4_pow_four_decomp', 'RH.Doubling.E16_coeff_one',
    'RH.Doubling.qExpansion_E8_eq',
]
INTAKE = {
    'RH.KerrModeMap.omega_real_iff': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrModeMap.hecke_eq_cos': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrModeMap.omega_photon': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrSuperradiance.omegaH_rung': f'{I}/kerr_superradiance/Superradiance',
    'RH.KerrSuperradiance.not_superradiant_anti': f'{I}/kerr_superradiance/Superradiance',
    'RH.WardSpectral.spectral_iff_rh': f'{I}/kerr_superradiance/WardSpectral',
    'RH.PhotonRow.zetaZero_heckeEig_ne_photon': f'{I}/connes_quadratic/PhotonRow',
    'RH.Helicity.rh_iff_no_antiAligned': f'{I}/connes_quadratic/Helicity',
    'RH.KnotsPrimes.primeComb_eq_orbits': f'{I}/knots_primes/KnotsPrimes',
    'RH.KnotsPrimes.orbit_weight': f'{I}/knots_primes/KnotsPrimes',
}
WB = 'compute/receipts/2026-11-01_widen_budget'
KB = 'compute/receipts/2026-11-08_kernel_block_entries'

# ---- 2026-11-11 and 11-12 ----
I11, I12 = 'intake/raw/plans_2026-11-11', 'intake/raw/plans_2026-11-12'
RC = 'compute/receipts'
BL2, RM3 = f'{RC}/2026-11-12_breathing_ladder_2', f'{RC}/2026-11-12_rung_minus3'
L72 = 'RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves'
QI_MODS = {'QiChain', 'LevelFour', 'Lift', 'CheckComp', 'CheckSound', 'CoverCore', 'Cover', 'LevelFive', 'Lift5', 'CheckComp5',
           'CheckSound5', 'CoverCore5', 'Cover5'}
ROUTES12 = [  # doors None: every door and equivalence of the modules
    {'t': 'ℚ(i), the Dedekind ζ', 'm': QI_MODS,
     'doors': ['RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six', 'RH.QiCheck.riemannHypothesis_of_pfLevelK_ge_five',
               'RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four', 'RH.QiChain.riemannHypothesis_of_pfLevelK'],
     'proved': ['RH.QiChain.pfLevelK_three', 'RH.QiCheck.pfLevelK_four', 'RH.QiCheck5.pfLevelK_five', 'RH.QiChain.pfLevelK_mono'],
     'open': 'WeilCriterionK (classical: the explicit formula of L(·, χ₋₄)) and PFLevelK n for every n ≥ 6'},
    {'t': 'Brandt sites and couplings', 'm': {'BrandtSites'},
     'doors': ['RH.BrandtSites.rh_of_brandtCert_sites', 'RH.BrandtSites.rh_of_brandtCert_ferromagnets'],
     'proved': ['RH.BrandtSites.brandtCert_site_sq_le_four', 'RH.BrandtSites.certJ_nonneg', 'RH.BrandtSites.certJ_symm'],
     'open': 'the Brandt products converge to Ξ (hconv; in the Vitali forms, local bounds hbd and convergence on a segment hseg)'},
    {'t': 'Lee–Yang, in Vitali form', 'm': {'VitaliLeeYang'}, 'doors': None, 'proved': [],
     'open': 'local bounds (hbd) and convergence on a segment (hseg), in place of locally uniform convergence'},
    {'t': 'Connes–van Suijlekom ground states', 'm': {'GroundStateDoor'}, 'doors': None, 'proved': [],
     'open': 'at every level H2 (a gap δ above lamStar on the vectors orthogonal to the ground state) and H3 (even trial vectors '
             'near it), and hconv: the scaled ground-state transforms converge on Re s > ½ to E·ξ with E analytic and E(2) ≠ 0 '
             '(envelope form), or to a limit vanishing at ζ’s zeros'},
    {'t': 'Yang–Mills positivity', 'm': {'WeilKernel'},
     'doors': ['RH.YMPositivity.rh_iff_weilKernel', 'RH.YMPositivity.rh_of_brandt_realisations'],
     'proved': ['RH.YMPositivity.weilKernel_nnKernel_le_seven_halves'],
     'open': 'realisations whose Gram kernels converge to the Weil kernel above level 7/2'},
]
NODOOR = {
    'BornPhoton': "the Born witness with the photon at its exact Satake parameter: frequency i/2, its term the pole moment squared, 0 on pole-free windows",
    'BornFloor': "the thesis's Born witness with the photon clamped to angle 0, and the floor that gives it",
    'FiniteMassGap': "a finite mass gap on any BrandtTower",
    'IharaKM': "the Ihara determinant as the Kazakov–Migdal integrand; the Gaussian and Haar integrals not built",
    'FourD': "E8 → 4D against the Yang–Mills lattice",
    'HurwitzWilson': "a Wilson action on the Hurwitz lattice",
}
BORN = ['RH.BornPhoton.satakeU_photon', 'RH.BornPhoton.imFreq_photon', 'RH.BornPhoton.old_photon_angle',
        'RH.BornPhoton.termExact_photon', 'RH.BornPhoton.weilForm_pole_split', 'RH.BornPhoton.bornWitnessExact_photon_poleFree',
        'RHIntake.EichlerRam.satake_add_conj', 'RHIntake.EichlerRam.satake_mul_conj', 'RHIntake.EichlerRam.norm_satake',
        'RH.Plans.DedekindGaussian.chi4_two', 'RH.Plans.DedekindGaussian.chi4_three']
BE = 'compute/receipts/2026-11-12_born_exact'


def brandt_dim(p):
    """Eichler's class number of the definite quaternion algebra ramified at the prime p > 3 (standard)."""
    c4 = 1 if p % 4 == 1 else -1
    c3 = 1 if p % 3 == 1 else -1
    return Fraction(p - 1, 12) + Fraction(1, 4) * (1 - c4) + Fraction(1, 3) * (1 - c3)
RECEIPTS12 = [
    ('2026-11-11_qi_four_magic', 'ℚ(i) level 4', "LP certificates (far cosines and the photon kernel): not enough for a proof"),
    ('2026-11-11_qi_four_magicW', 'ℚ(i) level 4', "a weighted certificate; the Lean proof pfLevelK_four is built on it"),
    ('2026-11-12_qi_five_magicW', 'ℚ(i) level 5', "a sparse weighted certificate; the Lean proof pfLevelK_five is built on it"),
    ('2026-11-12_breathing_ladder', 'the ζ and ℚ(i) ladders', "the low spectrum along a continuous ladder; one convergence control missed at its top"),
    ('2026-11-12_breathing_ladder_2', 'the ℚ(i) ladder; Brandt angles', "Part A: no exchange of zeros at avoided crossings, no jump at the split prime 13; Part B: the Brandt angles follow Serre's Plancherel measure (known)"),
    ('2026-11-12_door_ground_states', 'Connes–van Suijlekom', "the margin law is inconclusive; the door's H2 and H3 hold at every computed level (numerical, not proved)"),
    ('2026-11-12_prolate_harmonics', 'Connes–van Suijlekom', "the door's states are prolate-shaped, but their band rises with the level instead of sitting at γ₁"),
    ('2026-11-12_rung_minus3', 'ℚ(√−3), a route not yet in Lean', "the photon-free ground state takes the first eight zeros of ζ_ℚ(√−3) in order and keeps them; margins far below ℚ(i)'s"),
    ('2026-11-12_born_exact', 'Born–height, Brandt', "with the photon at its exact angle the floor is gone, but the witness grows with the Brandt dimension and does not converge to the Weil form"),
]


# ---- 2026-11-13 to 11-17: where the proof stands ----
# Statements named in the section: the first source file (in order) that declares the name. A Vendor/Whole file counts only
# once statements.lock lists it; an intake file brings the axiom line of its recorded `lake env lean` output when one is stored
# next to it. A name already in dag/routes.jsonl takes its status from there (NOW_SEALED).
I16, I17 = 'intake/raw/plans_2026-11-16', 'intake/raw/plans_2026-11-17'
NOW_FILES = {
    'RH.Bootstrap.GoldenChain': [f'{I16}/modular_bootstrap/GoldenChain.lean'],
    'RH.Bootstrap.CriticalDuality': [f'{I17}/critical_duality/CriticalDuality.lean'],
    'RH.WidenCoreAttempt': [f'{I17}/widen_core_attempt/WidenCoreAttempt.lean'],
    'RH.Flips': [f'{I17}/door_repairs/GalerkinRepair.lean'],
    'RH.ConnesVSQuad.GroundLimit': [f'{I17}/door_repairs/GroundStateRepair.lean'],
    'RH.ConnesVSQuad.ScaleNoGo': [f'{I17}/door_repairs/ScaleNoGo.lean'],
    'RH.TouchStep': [f'{I16}/shell_ladder/TouchStep.lean'],
    'RH.TwelveFold': [f'{I16}/shell_ladder/TwelveFold.lean'],
    'RH.Bootstrap.Midpoint': [f'{I16}/modular_bootstrap/Midpoint.lean'],
    'RH.HawkingPage': ['Vendor/Whole/Nov16/HawkingPage.lean'],
    'RH.Bootstrap.StepThree': ['Vendor/Whole/Nov16/StepThree.lean'],
    'RH.Bootstrap.Winding': ['Vendor/Whole/Nov16/Winding.lean'],
    'RH.RicciHorth': ['Vendor/Whole/Nov16/RicciHorth.lean'],
}
NOW_NAMES = [
    'RH.Bootstrap.GoldenChain.pfLevelG_of_le_two', 'RH.Bootstrap.GoldenChain.pfLevelG_mono', 'RH.Bootstrap.GoldenChain.weilCriterionG',
    'RH.Bootstrap.GoldenChain.LFunction_chi5_ne_zero_of_real', 'RH.Bootstrap.GoldenChain.pfLevelG_lt_four_iff',
    'RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels', 'RH.Bootstrap.GoldenChain.pfLevelG_four_of_magicW',
    'RH.Bootstrap.GoldenChain.riemannHypothesis_of_magicW_ge_five', 'RH.Bootstrap.GoldenChain.weilFormG_four',
    'RH.Bootstrap.CriticalDuality.TailDom', 'RH.Bootstrap.CriticalDuality.critical_obstruction',
    'RH.Bootstrap.CriticalDuality.step_iff_no_critical_below', 'RH.Bootstrap.CriticalDuality.step_iff_critical_tailDom',
    'RH.Bootstrap.CriticalDuality.step_iff_critical_approxFar', 'RH.Bootstrap.CriticalDuality.no_null_of_tailDom',
    'RH.Bootstrap.CriticalDuality.riemannHypothesis_of_steps_or_tail', 'RH.Bootstrap.CriticalDuality.farkas_of_approxFar',
    'RH.WidenCoreAttempt.PFCofinal', 'RH.WidenCoreAttempt.cofinal_iff_riemannHypothesis', 'RH.WidenCoreAttempt.cofinal_of_target',
    'RH.Flips.not_nondegAlong_zero', 'RH.Flips.riemannHypothesis_of_dilation_galerkin',
    'RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun', 'RH.ConnesVSQuad.ScaleNoGo.sigma_tendsto_zero',
    'RH.TouchStep.rh_iff_stretch_residual', 'RH.TouchStep.touch_ratio', 'RH.TouchStep.e8_shell_touch',
    'RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero', 'RH.TwelveFold.Z12_ne_zero_iff_interaction', 'RH.TwelveFold.modes12_eq_sq_twist',
    'RH.TwelveFold.ladderS_twelve',
    'RH.Bootstrap.Midpoint.euler_pair', 'RH.Bootstrap.Midpoint.poissonK_twist',
    'RH.HawkingPage.rh_iff_confined_rungs', 'RH.HawkingPage.polyakovMass_rung',
    'RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops', 'RH.Bootstrap.StepThree.widen_three_of_wilson_loops',
    'RH.Bootstrap.Winding.rh_iff_winding_bound', 'RH.Bootstrap.Winding.loop_boltzmann',
    'RH.RicciHorth.rh_of_brandt_banach_clip',
]
NOW_SEALED = ['RH.riemann_hypothesis', 'RH.Stitch.TransferStep.widen_core_iff', 'RH.QiCriterion.weilCriterionK',
              'RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four', 'RH.EisCriterion.weilCriterionE',
              'RH.EisCriterion.riemannHypothesis_of_pfLevelE_ge_three', 'RH.ConnectLeeYang.widen_core_iff_riemannHypothesis',
              'RH.KerrComplexTime.rh_iff_corner', 'RH.Golden.goldenRH']
GLL, GLD, G4 = f'{RC}/2026-11-16_golden_low_levels', f'{RC}/2026-11-17_golden_ladder', f'{RC}/2026-11-17_golden_four_magicW'
QI6, NOW_REC = f'{RC}/2026-11-16_qi_six_budget', ['2026-11-16_golden_low_levels', '2026-11-17_golden_ladder',
                                                   '2026-11-17_golden_four_magicW', '2026-11-16_qi_six_budget', '2026-11-12_rung_minus3']


def locate_now(R):
    with open(P('statements.lock'), encoding='utf-8') as f:
        locked = {l.split()[-1] for l in f if l.strip()}
    loc = {}
    for n in NOW_NAMES:
        if n in R:
            continue
        ns, short = n.rsplit('.', 1)
        files = next(v for k, v in sorted(NOW_FILES.items(), key=lambda kv: -len(kv[0])) if ns == k or ns.startswith(k + '.'))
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
                ent['ax'] = ' '.join(m_.group(1).split()) if m_ else None
            loc[n] = ent
            break
        assert n in loc, ('not declared in', n, files)
    return loc


def digamma_c(z):
    """ψ(z) for Re z > 0: recurrence up to Re z ≥ 12, then the asymptotic series (float64)."""
    acc = 0
    while z.real < 12:
        acc -= 1 / z
        z += 1
    iz2 = 1 / (z * z)
    return acc + cmath.log(z) - 0.5 / z - iz2 * (1 / 12 - iz2 * (1 / 120 - iz2 * (1 / 252 - iz2 * (1 / 240 - iz2 / 132))))


def golden_now():
    """The golden form's lowest value on pole-free windows, levels 2 … 12 on the 0.05 grid (golden_low_levels' margin
    m = 2μ + log 5 below 4, golden_ladder's μ_G from 4), and the sparse level-4 certificate rechecked against its receipt."""
    rows, low4 = [], None
    for r in jl(f'{GLL}/data/ladder.jsonl'):
        x = float(r['x'])
        if x >= 4:   # the receipt's extra level 4, reported with no verdict: kept only to check the join
            low4 = float(r['m']) if x == 4 else low4
        elif abs(x * 20 - round(x * 20)) < 1e-9:
            rows.append([round(x, 4), float(r['m'])])
    for r in jl(f'{GLD}/data/ladder.jsonl'):
        x = float(r['x'])
        if r.get('field') == 'golden' and abs(x * 20 - round(x * 20)) < 1e-9:
            rows.append([round(x, 4), float(r['mu'][0])])
    rows.sort()
    assert len({r[0] for r in rows}) == len(rows) and rows[0][0] == 2 and rows[-1][0] == 12 and all(r[1] > 0 for r in rows), rows[:2]
    j = next(i for i, r in enumerate(rows) if r[0] == 4)
    assert low4 is not None and abs(rows[j][1] - low4) < 1e-6, (rows[j], low4)   # the two receipts agree at level 4
    with open(P(G4, 'data', 'certificate_0.json'), encoding='utf-8') as f:
        C = json.load(f)
    L, c, s_, d_ = math.log(4), C['c'], C['s'], C['d']
    def F(t):   # (K_G + c Π_{log 4} + Σ d_j cos(τ s_j)/(τ² + ¼)²), the receipt's normalised margin
        K = 2 * (digamma_c(complex(0.25, t / 2)).real - math.log(math.pi)) + math.log(5)
        Pi = (math.sinh(L / 2) * math.cos(t * L) + 2 * t * math.cosh(L / 2) * math.sin(t * L)) / (t * t + 0.25)
        return K + c * Pi + sum(dj * math.cos(t * sj) for sj, dj in zip(s_, d_)) / (t * t + 0.25) ** 2
    lo = min((F(i * 0.0005), i * 0.0005) for i in range(int(round(5 / 0.0005)) + 1))   # the minimum sits at τ < 5
    assert abs(lo[0] - C['fine_min']) < 1e-6 and abs(lo[1] - C['fine_argmin']) < 1e-9, (lo, C['fine_min'], C['fine_argmin'])
    cert = {'c': c, 's': s_, 'd': d_, 'sl4': C['s_minus_log4'], 'sumd': C['sum_abs_d'], 'min': C['fine_min'], 'arg': C['fine_argmin'],
            'tail': C['tail'], 'F0': C['F0'], 'recheck': [lo[0], lo[1]]}
    return rows, cert


def verdict1(rec):
    with open(P(rec, 'RESULTS.md'), encoding='utf-8') as f:
        m = re.search(r'VERDICT:\**\s*([A-Za-z]+)', f.read())
    return m.group(1).lower() if m else None


def vline(rec):
    with open(P(rec, 'RESULTS.md'), encoding='utf-8') as f:
        m = re.search(r'VERDICT:\s*(.+)', f.read())
    return m.group(1).strip() if m else None


def jl(path):
    with open(P(path), encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def ladder(rec, sel):
    """[x, λ₁, λ₂, ground-state transform zeros ≤ 40] at every level of the 0.05 grid; sel gives a row's (λ list, zeros)."""
    out, seen = [], set()
    for r in jl(f'{rec}/data/ladder.jsonl'):
        g, x = sel(r), float(r['x'])
        if g is None or x in seen or abs(x * 20 - round(x * 20)) > 1e-9:
            continue
        seen.add(x)
        out.append([round(x, 4), float(g[0][0]), float(g[0][1]), [round(z, 3) for z in g[1] if z <= 40]])
    assert out and all(r[1] > 0 for r in out), rec
    return sorted(out)


def nov12(R):
    G = {r['name']: r for r in jl('dag/intake_graph.jsonl')}
    mods = []
    with open(P('scripts', 'intake_modules.tsv'), encoding='utf-8') as f:
        for l in f:
            c = l.rstrip('\n').split('\t')
            if not l.startswith('#') and len(c) >= 2 and (I11 in c[1] or I12 in c[1]):
                mods.append(c[0])
    thm = {m: [r for r in G.values() if r['module'] == m] for m in mods}
    live = [r['name'] for m in mods for r in thm[m] if 'Transfer.PFLevel' in r['concl'] or 'widen_core' in r['concl']]
    ix, sealed, cards = {}, set(), []

    def put(n):
        assert n in G, n
        r = G[n]
        ix[n] = {'f': r['source'], 'c': r['concl'][:400], 'd': r['door'], 'e': r['equiv'], 'ax': '[' + ', '.join(r['axioms']) + ']',
                 'h': [m.group(1) for m in (re.match(r'\((h\w*)\s*:', h) for h in r['hyps']) if m]}
    for rc in ROUTES12:
        doors = rc['doors'] or [r['name'] for m in sorted(rc['m']) for r in thm.get(m, []) if r['door'] or r['equiv']]
        for n in doors + rc['proved']:
            put(n)
        lands = sorted({d for n in doors for d in G[n]['deps'] if d in R and (R[d]['door'] or R[d]['equiv'])})
        sealed |= set(lands)
        cards.append({'t': rc['t'], 'doors': doors, 'proved': rc['proved'], 'open': rc['open'], 'lands': lands})
    onroute = set().union(*(rc['m'] for rc in ROUTES12))
    nodoor, auto = [], []
    for m in mods:
        if m in onroute or not thm[m]:
            continue
        doors = [r['name'] for r in thm[m] if r['door'] or r['equiv']]
        if doors:  # a door module with no written card: shown from its Lean alone
            for n in doors:
                put(n)
            lands = sorted({d for n in doors for d in G[n]['deps'] if d in R and (R[d]['door'] or R[d]['equiv'])})
            sealed |= set(lands)
            hy = sorted({h for n in doors for h in ix[n]['h']})
            cards.append({'t': f'{m} (filed since; not described here)', 'doors': doors, 'proved': [], 'lands': lands,
                          'open': 'read off Lean: the hypotheses ' + ', '.join(hy) + f' of its doors ({thm[m][0]["source"]})'})
            auto.append(m)
            continue
        nodoor.append({'m': m, 'n': len(thm[m]), 'f': thm[m][0]['source'], 'w': NODOOR.get(m, ''),
                       'ax': '[' + ', '.join(sorted({a for r in thm[m] for a in r['axioms']})) + ']'})
    for n in BORN:
        put(n)
    assert 'y ≤ 7 / 2' in ' '.join(R[L72]['hyps']), L72
    assert G['RH.QiCheck5.pfLevelK_five']['concl'].endswith('PFLevelK 5')
    zt = ladder(BL2, lambda r: (r['lam'], r['zeros'][0]) if r['rung'] == 1 else None)
    qi = ladder(BL2, lambda r: (r['lam'], r['zeros'][0]) if r['rung'] == 2 else None)
    w3 = ladder(RM3, lambda r: (r['pf']['lam'], r['pf']['zeros'][0]))
    with open(P(BL2, 'data', 'zeros.json'), encoding='utf-8') as f:
        Z4 = json.load(f)
    with open(P(RM3, 'data', 'zeros.json'), encoding='utf-8') as f:
        Z3 = json.load(f)
    low = lambda zs: [round(z, 4) for z in zs if z <= 40]
    name = lambda rec: rec.split('/')[-1]
    flow = {'z': {'rows': zt, 'tz': low(Z4['zeta']), 'tl': [], 'rec': name(BL2), 'v': vline(BL2)},
            'i': {'rows': qi, 'tz': low(Z4['zeta']), 'tl': low(Z4['L_chi4']), 'rec': name(BL2), 'v': vline(BL2)},
            'w': {'rows': w3, 'tz': low(Z3['zeta']), 'tl': low(Z3['L_chi3']), 'rec': name(RM3), 'v': vline(RM3)}}
    lams = [r[1] for s in (zt, qi, w3) for r in s]
    with open(P(BL2, 'data', 'brandt.json'), encoding='utf-8') as f:
        B = json.load(f)
    with open(P(BL2, 'data', 'analysis.json'), encoding='utf-8') as f:
        PB = json.load(f)['partB']['rows']
    sat, nb = [], 30
    for row in PB:
        p, ang, mx = row['p'], [], 0.0
        for r in B:
            t = r['p'][str(p)]['re']
            iph = min(range(len(t)), key=lambda i: abs(t[i] - (p + 1)))
            cusp = [v for i, v in enumerate(t) if i != iph]
            mx = max(mx, max(abs(v) for v in cusp) / (2 * math.sqrt(p)))
            ang += [math.acos(max(-1.0, min(1.0, v / (2 * math.sqrt(p))))) for v in cusp]
        assert len(ang) == row['n'] and mx <= 1 + 1e-9, (p, len(ang), row['n'], mx)
        h = [0] * nb
        for a in ang:
            h[min(nb - 1, int(a / math.pi * nb))] += 1
        sat.append({'p': p, 'n': len(ang), 'h': h, 'dst': row['D_ST'], 'dpl': row['D_PL'], 'mx': mx,
                    'a': [round(a, 3) for a in sorted(ang)]})
    with open(P(BE, 'data', 'eigs.json'), encoding='utf-8') as f:
        dims = {int(r['p']): int(r['dim']) for r in json.load(f)['eigs']}
    for r in B:
        dims.setdefault(int(r['N']), int(r['dim']))
    bad = [p for p, d in dims.items() if brandt_dim(p) != d]
    assert not bad, f'measured Brandt dimensions off the formula: {bad}'
    rec = [{'r': d, 'v': vline(f'{RC}/{d}'), 'b': b, 'w': w} for d, b, w in RECEIPTS12]
    return ({'mods': mods, 'live': live, 'ix': ix, 'cards': cards, 'auto': auto, 'nodoor': nodoor, 'rec': rec, 'flow': flow,
             'zt': zt, 'qi': qi, 'w3': w3, 'ylo': math.floor(math.log10(min(lams))), 'yhi': math.ceil(math.log10(max(lams))),
             'sat': sat, 'levels': [[int(r['N']), int(r['dim'])] for r in B], 'satrec': name(BL2),
             'dims': sorted([p, d] for p, d in dims.items()), 'dimrec': [name(BE), name(BL2)]}, sealed)


def verdict(rec):
    with open(P(rec, 'RESULTS.md'), encoding='utf-8') as f:
        m = re.search(r'VERDICT:\s*([A-Za-z]+)', f.read())
    return m.group(1) if m else None


def lam(path, n, J, comb):
    with open(P(path), encoding='utf-8') as f:
        rows = [json.loads(l) for l in f if l.strip()]
    hit = [r for r in rows if r['n'] == n and r['J'] == J and r['comb'] == comb]
    assert hit, (path, n, J, comb)
    return float(hit[0]['lam_n'])


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    n12, sealed12 = nov12(R)
    nodes = {n: {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open'],
                 'c': R[n]['concl']} for n in list(NAMED) + sorted(sealed12) if n in R}
    missing = [n for n in NAMED if n not in R and n != L3]
    intake = {}
    for n, stem in INTAKE.items():
        with open(P(stem + '.out'), encoding='utf-8') as f:
            m = re.search(r"'" + re.escape(n) + r"' depends on axioms: (\[[^\]]*\])", f.read())
        intake[n] = {'f': stem + '.lean', 'ax': m.group(1) if m else None}
    with open(P(L3_FILE), encoding='utf-8') as f:
        assert re.search(r'theorem pfLevel_three_kernel\s*:\s*RH\.Thesis\.Transfer\.PFLevel 3', f.read()), L3_FILE
    with open(P(KB, 'data', 'entries.json'), encoding='utf-8') as f:
        E = json.load(f)
    kb = {'J': E['params']['J'], 'T': E['params']['T'], 'lam': float(Fraction(E['params']['LAM'])),
          'lmin': E['lambda_min_Bhat'], 'slack': E['gershgorin_slack_min'], 'dmin': E['defect_min'], 'dmax': E['defect_max'],
          'closes': E['certificate_closes'], 'rec': KB, 'verdict': verdict(KB)}
    wb = {'l2': lam(f'{WB}/data/widen_budget.jsonl', 2, 80, '1'), 'l3': lam(f'{WB}/data/widen_budget.jsonl', 3, 80, '1'),
          'l3c': lam(f'{WB}/data/control_comb101.jsonl', 3, 80, '101/100'), 'rec': WB, 'verdict': verdict(WB)}
    lst = lambda n: [int(x) for x in re.search(r'=\s*\[([-0-9,\s]+)\]', R[n]['concl']).group(1).split(',')]
    n12['leechL'], n12['tauL'] = lst('RH.LadderRing.leech_values'), lst('RH.LadderRing.tau_values')
    assert n12['leechL'][:3] == [1, 0, 196560] and n12['tauL'][:4] == [0, 1, -24, 252], (n12['leechL'][:3], n12['tauL'][:4])
    for n in NOW_SEALED:
        assert n in R, ('not in dag/routes.jsonl', n)
        nodes[n] = {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open'], 'c': R[n]['concl']}
    for n in NOW_NAMES:
        if n in R:
            nodes[n] = {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open'], 'c': R[n]['concl']}
    grows, cert = golden_now()
    n12['gd'] = grows
    n12['ylo'] = min(n12['ylo'], math.floor(math.log10(min(r[1] for r in grows))))
    n12['yhi'] = max(n12['yhi'], math.ceil(math.log10(max(r[1] for r in grows))))
    now = {'loc': locate_now(R), 'cert': cert, 'rec': {r: verdict1(f'{RC}/{r}') for r in NOW_REC}}
    assert all(now['rec'].values()), now['rec']
    blob = json.dumps({'nodes': nodes, 'intake': intake, 'L3': L3, 'L3file': L3_FILE, 'kb': kb, 'wb': wb, 'n12': n12, 'now': now},
                      ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'results.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    na = sum(1 for v in intake.values() if v['ax'])
    print(f'resultsview: {len(nodes)} DAG statements found, missing: {missing or "none"}; level 3 '
          f'{"in routes.jsonl" if L3 in R else "from intake"}; {na}/{len(intake)} intake axiom lines; '
          f'receipts {KB.split("/")[-1]} {kb["verdict"]}, {WB.split("/")[-1]} {wb["verdict"]}; '
          f'2026-11-11/12: {len(n12["mods"])} modules, {len(n12["cards"])} routes '
          f'({len(n12["auto"])} from Lean alone: {", ".join(n12["auto"]) or "none"}), {len(n12["nodoor"])} with no door, '
          f'{len(n12["ix"])} intake statements named, {len(n12["live"])} concluding PFLevel or widen_core, '
          f'{len(n12["rec"])} receipts; '
          f'2026-11-13/17: {len(now["loc"])} statements located off routes.jsonl '
          f'({sum(1 for v in now["loc"].values() if v["kind"] == "whole")} whole-file, {sum(1 for v in now["loc"].values() if v["ax"])} with an axiom line), '
          f'golden ladder {len(grows)} levels {grows[0][0]}..{grows[-1][0]}, level-4 certificate rechecked: min {cert["recheck"][0]:.7f} at '
          f'{cert["recheck"][1]:.4f} (receipt {cert["min"]:.7f} at {cert["arg"]:.4f}); '
          f'wrote dag/viewer/results.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>New results</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --hz:#1d9e75; --orb:#ba7517; --test:#d85a30;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --hz:#5dcaa5; --orb:#ef9f27; --test:#f0997b;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --hz:#5dcaa5; --orb:#ef9f27; --test:#f0997b;
}
:root{--c-z:#2a5bd7; --c-i:#c77700; --c-w:#7c3aed; --c-g:#0f8a63}
@media (prefers-color-scheme: dark){ :root:not([data-theme="light"]){--c-z:#7aa2ff; --c-i:#f2b13a; --c-w:#b794f6; --c-g:#5dcaa5} }
:root[data-theme="dark"]{--c-z:#7aa2ff; --c-i:#f2b13a; --c-w:#b794f6; --c-g:#5dcaa5}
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
.lede{color:var(--muted);margin:0 0 14px;max-width:860px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-intake{color:var(--live);border-color:var(--live)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.ax{color:var(--muted);font-family:var(--mono);font-size:11.5px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart svg{display:block;width:100%}
.grid-sp{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.2fr);gap:14px;align-items:start}
@media (max-width:860px){.grid-sp{grid-template-columns:1fr}}
.rung{border:1px solid var(--line);border-left:4px solid var(--muted);border-radius:0;background:var(--panel);padding:10px 14px;margin:0 0 6px}
.rung.sealed{border-left-color:var(--sealed)} .rung.intake{border-left-color:var(--live)} .rung.open{border-left-color:var(--open)}
.rung b{display:block;font-size:15px} .rung span{color:var(--muted);font-size:13px}
.rung .refs{margin-top:4px}
.arrow{color:var(--muted);text-align:center;font-size:13px;margin:-2px 0 4px}
.step{border:1px solid var(--line);border-radius:10px;background:var(--panel);padding:8px 12px;margin:0 0 8px}
.step b{display:block;font-size:14px} .step span{color:var(--muted);font-size:13px}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:12px 0}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:240px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(220px,1fr));gap:10px;margin:0 0 12px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:0}
.stat b{display:block;font-size:17px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.facts div{margin:6px 0;font-size:14px}
.tw{overflow-x:auto}
table.dict{border-collapse:collapse;font-size:13.5px;width:100%;min-width:760px}
table.dict th,table.dict td{border:1px solid var(--line);padding:6px 9px;text-align:left;vertical-align:top}
table.dict th{color:var(--muted);font-weight:600;background:var(--panel)}
table.dict td{background:var(--panel)}
h3{font-size:16px;margin:22px 0 8px;font-weight:650}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;margin:0 0 10px;flex-wrap:wrap}
.seg button{font:13px var(--sans);padding:5px 12px;border:0;background:var(--panel);color:var(--ink);cursor:pointer}
.seg button+button{border-left:1px solid var(--line)}
.seg button.on{background:var(--ink);color:var(--bg)}
.grid3{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px}
.grid2{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px}
.grid-sat{display:grid;grid-template-columns:minmax(0,1.53fr) minmax(0,1fr);gap:14px;align-items:start}
@media (max-width:860px){.grid3,.grid2,.grid-sat{grid-template-columns:1fr}}
.cap{color:var(--muted);font-size:12.5px;margin:6px 0 0}
.btn{font:13px var(--sans);padding:5px 12px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink);cursor:pointer}
.btn.on{background:var(--ink);color:var(--bg)}
.btns{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin:8px 0 0}
canvas.t3{display:block;width:100%;aspect-ratio:1/0.9;touch-action:none;cursor:grab}
canvas.clock{display:block;width:100%;aspect-ratio:1/1}
.card b.t{display:block;font-size:15px;margin:0 0 4px}
.card .row{font-size:13.5px;margin:8px 0 0}
.card .row>i{font-style:normal;color:var(--muted);font-size:12.5px}
.card details summary{cursor:pointer;color:var(--muted);font-size:13px}
table.dict.sm{min-width:640px}
table.dict td.mono{white-space:nowrap}
.divider{border-top:2px solid var(--line);padding-top:20px;margin:0 0 18px}
.key{display:inline-block;width:9px;height:9px;border-radius:50%;margin:0 4px 0 10px;vertical-align:0}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>New results</h1>
  <nav class="sec"><a href="#now-s">Where it stands</a><a href="#levels-s">Levels</a><a href="#flow-s">Ground states</a><a href="#satake-s">Satake</a><a href="#tracks-s">3D</a><a href="#lattice-s">Lattices</a><a href="#mod12-s">Mod 12</a><a href="#routes-s">On the proof</a><a href="#nov08">Nov 8 ↓</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="cusp.html">Photon and cusp</a><a href="zeros.html">Zeros</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>
<p class="lede">Where the proof stands on 2026-11-17 first: the routes that reduce RH to levels of a positivity criterion, how far
each has got, the step said in the ways Lean now has it, and what was filed since 2026-11-13. Then the intake of 2026-11-11 and 11-12:
what it says about the mathematics (the levels, the flow of the ground states onto the zeros, the Satake angles, the lattices of the
modular group's two cycles) and where each piece sits on the proof. Below the line, the intake of 2026-11-08. Intake results are not in
the DAG; each is named with its axiom line where its recorded output has one.</p>

<section id="now-s">
  <h2>Where the proof stands, 2026-11-17</h2>
  <p class="lede" id="now-lede"></p>
  <div class="tw"><table class="dict" id="nowtab"></table></div>
  <h3>The step from level n to n + 1, said six ways</h3>
  <p class="lede">The live path's open statement at n is PFLevel (n + 1): the Weil form of level n is non-negative on the pole-free windows
  of level n + 1. Each line on the right is a theorem that says the same thing another way, or says what a failure of it must look like.
  The critical level is where positivity stops: given level n, the step fails exactly when some level y* in [n, n + 1) is the last one at
  which the level-n form is still non-negative; at such a level nothing that the far-completion doors use is available.</p>
  <div class="grid-sp">
    <div class="chart"><svg id="nowcrit" viewBox="0 0 460 270"></svg><p class="cap">A schematic of <span class="mono">critical_obstruction</span>,
    not data: the lowest value of the level-n form on pole-free windows of level y, as y runs from n to n + 1, drawn for a step that fails.</p></div>
    <div class="card facts" id="nowsteps"></div>
  </div>
  <h3>The golden field at level 4: a certificate measured, not yet in Lean</h3>
  <p class="lede">The golden form (ζ times L(·, χ₅), the field ℚ(√5)) has its criterion proved in intake and its levels up to 2 proved. At
  level 4 no prime term enters (the weights at 2 and 3 vanish, and the term at 4 reads the window's edge), so the form is the archimedean
  kernel K<sub>G</sub> = 2k(τ) + log 5 against the squared transform. A certificate is a photon multiple c and cosines beyond log 4 that make
  one function of τ non-negative. The run found one with seven frequencies; the curve is that function, normalised by (τ² + ¼)², computed here
  from the receipt's numbers. The door from such a certificate to PFLevelG 4 is in Lean; the certificate's inequality is not, so PFLevelG 4
  is conditional on it.</p>
  <div class="chart"><svg id="nowcert" viewBox="0 0 680 270"></svg></div>
  <div class="stats" id="nowcertstats" style="margin-top:12px"></div>
  <h3>Filed since 2026-11-13</h3>
  <p class="lede">Each card is one intake folder or sealed file: what it proves, its doors, and what each door still needs. Geometry pictures
  of several are on the <a href="geometry.html#touch-s">Geometry</a> page.</p>
  <div class="grid2" id="nowcards"></div>
</section>

<section id="levels-s">
  <h2>The level ladder of four fields</h2>
  <p class="lede">A level x is Weil's positivity criterion on windows of support log x. RH needs every level for ζ; the ℚ(i)
  route needs every level for ζ<sub>ℚ(i)</sub> = ζ · L(·, χ₋₄), the ℚ(√−3) route for ζ · L(·, χ₋₃), the golden route for
  ζ<sub>ℚ(√5)</sub> = ζ · L(·, χ₅). The curves are the measured margin λ₁(x), the lowest eigenvalue of the
  photon-free form on a finite basis: a measurement, not a bound. A level is proved only by a certificate: the bars on top are
  the levels proved in Lean. A diamond marks a level where a dual certificate was found numerically and is not yet in Lean (ℚ(i) at 6,
  the golden field at 4). The golden curve is the lowest value of the golden form on pole-free windows (2 to 12, two receipts that meet
  at 4). Under the axis, the prime powers n each field switches on at x = n, with weight Λ(n)(1 + χ(n)): filled 2 (a split prime),
  hollow 1, × 0 (an odd power of an inert prime switches nothing on).</p>
  <div class="chart"><svg id="lz" viewBox="0 0 680 336"></svg></div>
  <div class="tw" style="margin-top:12px"><table class="dict sm" id="ltab"></table></div>
  <div class="card facts" id="lfacts" style="margin-top:12px"></div>
</section>

<section id="flow-s">
  <h2>The flow: the ground state reads the zeros</h2>
  <p class="lede">Each grey dot is a zero of the Fourier transform of the photon-free ground state at level x; the dashed lines
  are the zeros of the field's ζ (blue: ζ's own zeros; coloured: those of its L-function). As the level rises the transform's
  zeros come down and settle on the zeros, lowest first, and stay there. Move x to follow one level.</p>
  <div class="seg" id="fseg"></div>
  <div class="chart"><svg id="fz" viewBox="0 0 680 340"></svg></div>
  <div class="controls"><div class="ctl"><label>Level x <b id="fO"></b></label><input type="range" id="fS" min="2" max="20" step="0.05" value="20"></div></div>
  <div class="stats" id="fstats"></div>
  <div class="card facts" id="ffacts"></div>
</section>

<section id="satake-s">
  <h2>Satake angles at the small primes</h2>
  <p class="lede">A Hecke eigenvalue a at the prime p on a Brandt module is 2√p cos θ, and θ is its Satake angle. The histogram
  holds every cusp-form angle at four prime levels. The curves are Sato–Tate's law (2/π) sin²θ, the limit as p grows, and Serre's
  p-adic Plancherel measure μ<sub>p</sub>, the law at one fixed p. The cusp limits |a| = 2√p (green) are the two ends of the angle
  axis, and on the right the unit circle, where each cusp form's Satake pair e<sup>±iθ</sup> sits, drawn as on the Flow page. Every
  cusp form stays inside them. The photon, a = p + 1, lies outside: its pair is √p and 1/√p, and its angle is imaginary. Press
  <b>Flip</b> for the Flow page's flip at the prime p, α ↦ 1/α: each cusp pair trades places with its conjugate without leaving the
  circle, and the photon's √p and 1/√p trade places through it.</p>
  <p class="lede">At every prime the cusp pairs lie on |α| = 1, so drawn at true scale every prime's pairs fall on the same circle.
  <b>Stack the primes</b> gives each prime its own row of the histogram and its own ring on the circle (rings spaced for legibility;
  on every ring |α| = 1). Stacked, the angles at p = 2 crowd toward the cusp limits and pull in toward Sato–Tate as p grows.</p>
  <div class="btns" style="margin:0 0 10px"><div class="seg" id="smode" style="margin:0"></div><div class="seg" id="sseg" style="margin:0"></div></div>
  <div class="grid-sat">
    <div class="chart"><svg id="sz" viewBox="0 0 460 296"></svg></div>
    <div class="chart"><svg id="sc" viewBox="0 0 300 296"></svg>
    <div class="btns"><button class="btn" id="sflip" type="button">Flip α ↦ 1/α</button><button class="btn" id="sloop" type="button">Keep flipping</button><span class="cap" id="sflipcap" style="margin:0"></span></div>
    <p class="cap">Each Satake pair in the plane, a = √p (α + 1/α); radius drawn as 1 + ½ ln |α|; the flip drawn as α ↦ α<sup>1−2t</sup>,
    t from 0 to 1</p></div>
  </div>
  <div class="stats" id="sstats" style="margin-top:12px"></div>
  <div class="card facts" id="sfacts"></div>
  <h3>Plancherel → Sato–Tate as p grows</h3>
  <p class="lede">Serre's measure at one prime is Sato–Tate times a factor, μ<sub>p</sub> = (p + 1)/((√p + 1/√p)² − 4cos²θ) ·
  (2/π) sin²θ. The factor is above 1 near the cusp limits and below 1 in the middle, and it tends to 1 as p grows, so the two laws
  come together. On the left, the distance of the data to each law at p ≤ 13, and the distance between the two laws themselves out to
  p = 1009. On the right, the two densities at any prime up to 1009.</p>
  <div class="grid-sat">
    <div class="chart"><svg id="cv" viewBox="0 0 460 280"></svg></div>
    <div class="chart"><svg id="cvd" viewBox="0 0 300 280"></svg>
      <div class="ctl" style="margin-top:6px"><label>prime p <b id="cvO"></b></label><input type="range" id="cvS" min="0" max="1" step="1" value="0"></div></div>
  </div>
  <div class="card facts" id="cvfacts" style="margin-top:12px"></div>
  <h3>The swap on every rung D</h3>
  <p class="lede">The flip at a prime p is α ↦ 1/α, the local face of the rung mirror w ↦ D/2 − w. On rung D (a theta series of
  rank D) the photon's pair is p<sup>±m/2</sup> with m = D/2 − 1, so the flip carries the photon across a gap of m powers of p,
  and the gap grows by ½ with every dimension. A cusp form's pair stays on |α| = 1 on every rung, so there the flip only trades
  it with its conjugate. Pick a rung and a prime; <b>Flip</b> runs the swap.</p>
  <div class="btns" style="margin:0 0 10px"><div class="seg" id="swd" style="margin:0"></div><div class="seg" id="swp" style="margin:0"></div>
    <button class="btn" id="swflip" type="button">Flip α ↦ 1/α</button><span class="cap" id="swcap" style="margin:0"></span></div>
  <div class="grid-sat">
    <div class="chart"><svg id="swz" viewBox="0 0 460 320"></svg></div>
    <div class="chart"><svg id="swc" viewBox="0 0 300 310"></svg></div>
  </div>
  <div class="chart" style="margin-top:14px"><svg id="swh" viewBox="0 0 680 240"></svg></div>
  <div class="card facts" id="swfacts" style="margin-top:12px"></div>
  <h3>Shells and harmonics on each rung</h3>
  <p class="lede">A rung's theta series counts lattice vectors shell by shell: r(n) vectors of norm 2n (of norm n for ℤ² and ℤ⁴).
  It splits into the photon part, an Eisenstein series whose n-th coefficient is a constant times σ<sub>m</sub>(n) (the harmonic),
  and the cusp part. Below 24 the photon is all there is. At 24 and 32 the cusp part is a ripple on top, and at a prime p the
  shell is c<sub>E</sub>(1 + pᵐ) + c<sub>cusp</sub> · 2p<sup>m/2</sup> cos θ<sub>p</sub>: the photon's pair p<sup>±m/2</sup> and
  the cusp form's pair e<sup>±iθ<sub>p</sub></sup>, the two sides of the swap above. The ripple's phase is the Satake angle.</p>
  <div class="btns" style="margin:0 0 10px"><div class="seg" id="shd" style="margin:0"></div></div>
  <div class="chart"><svg id="shz" viewBox="0 0 680 250"></svg></div>
  <div class="chart" style="margin-top:14px"><svg id="shr" viewBox="0 0 680 230"></svg></div>
  <div class="tw" style="margin-top:12px"><table class="dict sm" id="shtab"></table></div>
  <div class="card facts" id="shfacts" style="margin-top:12px"></div>
  <h3>ζ's values set the constants</h3>
  <p class="lede">Every constant on these rungs is a value of ζ. The photon of weight k = D/2 carries 2/ζ(1 − k), and ζ(1 − k) =
  −B<sub>k</sub>/k is a Bernoulli number, computed here exactly. The rows in grey are the weights where no even unimodular lattice
  exists (D not a multiple of 8). The numerators 691 of ζ(−11) and 3617 of ζ(−15) also tie the cusp forms to the photon: Leech's
  shells are whole numbers only because τ(n) ≡ σ₁₁(n) mod 691, and E8⁴'s only because ΔE₄'s coefficients ≡ σ₁₅(n) mod 3617.</p>
  <div class="tw"><table class="dict sm" id="zvtab"></table></div>
  <div class="chart" style="margin-top:12px"><svg id="zcong" viewBox="0 0 680 170"></svg></div>
  <div class="card facts" id="zfacts" style="margin-top:12px"></div>
</section>

<section id="tracks-s">
  <h2>The tracks in 3D</h2>
  <p class="lede">Drag either model to turn it. Left: the ground-state zero tracks of the three fields, each field in its own layer,
  level x across and height up, with the dashed zeros of the field's ζ in each layer. Right: the Satake rings stacked by prime at
  height ln p: the cusp pairs on a cylinder |α| = 1, and the photon pairs on two cones, √p opening outward and 1/√p closing inward.
  <b>Flip</b> turns every ring and swaps the cones through the cylinder.</p>
  <div class="grid2">
    <div class="chart"><canvas class="t3" id="t3z" aria-label="3D model of the ground-state zero tracks of ζ, ℚ(i) and ℚ(√−3)"></canvas>
      <div class="btns"><button class="btn" id="t3zspin" type="button">Spin</button><span class="cap" style="margin:0">drag to turn</span></div></div>
    <div class="chart"><canvas class="t3" id="t3s" aria-label="3D model of the Satake rings stacked by prime, with the photon cones"></canvas>
      <div class="btns"><button class="btn" id="t3sspin" type="button">Spin</button><button class="btn" id="t3sflip" type="button">Flip α ↦ 1/α</button><span class="cap" id="t3scap" style="margin:0">drag to turn</span></div></div>
  </div>
  <div class="card facts" id="t3facts" style="margin-top:12px"></div>
</section>

<section id="lattice-s">
  <h2>Two cycles of the modular group, two lattices</h2>
  <p class="lede">The modular group has two special points on its fundamental domain: i, fixed by a rotation of order 2, and
  ρ = e<sup>2πi/3</sup>, fixed by one of order 3. Their lattices are the Gaussian integers ℤ[i] and the Eisenstein integers ℤ[ω],
  the integers of ℚ(i) and ℚ(√−3): the two fields now on the ladder. A rational prime splits into two lattice primes
  (χ(p) = +1), stays prime (inert, χ(p) = −1) or ramifies (χ(p) = 0); those are the weights under the ladder's axis.</p>
  <div class="grid3">
    <div class="chart"><svg id="fd" viewBox="0 0 300 270"></svg><p class="cap">The fundamental domain |z| ≥ 1, |Re z| ≤ ½</p></div>
    <div class="chart"><svg id="li" viewBox="0 0 300 270"></svg><p class="cap">ℤ[i]: the points of norm a² + b² ≤ 50</p></div>
    <div class="chart"><svg id="lw" viewBox="0 0 300 270"></svg><p class="cap">ℤ[ω]: the points of norm a² − ab + b² ≤ 50</p></div>
  </div>
  <p class="cap" id="llegend"></p>
  <div class="tw" style="margin-top:12px"><table class="dict sm" id="ftab"></table></div>
</section>

<section id="mod12-s">
  <h2>Mod 12: the two cycles together</h2>
  <p class="lede">The order-2 cycle's field ℚ(i) reads a prime through p mod 4 (split if 1, inert if 3); the order-3 cycle's field
  ℚ(√−3) through p mod 3 (split if 1, inert if 2). Together that is p mod 12 = (p mod 4, p mod 3), the lattice ℤ/4 × ℤ/3 on the
  right, one cell per class. Every prime above 3 lands in one of four cells, 1, 5, 7, 11: split in both fields, in ℚ(i) only,
  in ℚ(√−3) only, in neither. The clock puts each prime at its hour, at radius √p, along the spiral of 12 numbers per turn.
  Slide the count up to a million.</p>
  <div class="controls"><div class="ctl"><label>primes up to <b id="mO"></b></label><input type="range" id="mS" min="0" max="8" step="1" value="4"></div></div>
  <div class="grid-sat">
    <div class="chart"><canvas class="clock" id="mclock" aria-label="the primes on a 12-hour clock, coloured by their splitting in ℚ(i) and ℚ(√−3)"></canvas></div>
    <div class="chart"><svg id="mgrid" viewBox="0 0 322 330"></svg><p class="cap">ℤ/12 = ℤ/4 × ℤ/3: rows p mod 4, columns p mod 3;
    each cell holds the residue, its splitting and its prime count</p></div>
  </div>
  <div class="tw" style="margin-top:12px"><table class="dict sm" id="mtab"></table></div>
  <h3>The Brandt dimension sees both cycles</h3>
  <p class="lede">The dimension of the Brandt module at the prime p is Eichler's class number h(p) = (p − 1)/12 + ¼(1 − χ₋₄(p)) +
  ⅓(1 − χ₋₃(p)). The ¼ term is the order-2 point i, the ⅓ term the order-3 point ρ, and p mod 12 picks them: 0, ⅔, ½ or 7/6 on
  top of (p − 1)/12. The dots are every prime to 5100 on its lane; the rings are the dimensions measured in the receipts' Brandt
  modules.</p>
  <div class="chart"><svg id="mdim" viewBox="0 0 680 260"></svg></div>
  <div class="card facts" id="mfacts" style="margin-top:12px"></div>
</section>

<section id="routes-s">
  <h2>Where the new work sits on the proof</h2>
  <p class="lede" id="rlede"></p>
  <div class="grid2" id="rcards"></div>
  <h3>Lean with no door</h3>
  <div class="tw"><table class="dict sm" id="nodoor"></table></div>
  <h3>The receipts of 2026-11-11 and 11-12</h3>
  <div class="tw"><table class="dict sm" id="rec12"></table></div>
</section>

<div class="divider" id="nov08"><h2>The intake of 2026-11-08</h2>
<p class="lede">The intake of 2026-11-08 against the pictures of the other pages: what each result says in the Kerr, RH and E8
languages, and where it sits on the proof, with statuses as of today.</p></div>

<section id="ladder-s">
  <h2>Level 3 on the ladder</h2>
  <p class="lede">RH needs the Weil form to be non-negative on photon-free windows at every level. Levels up to 2 are sealed; the
  one open statement, <span class="mono">widen_core_ge_three</span>, takes each level n ≥ 3 to the next. Level 3 was proved with no
  hypothesis through the steps on the right, and is now sealed. It is one rung: each level needs its own certificate.</p>
  <div class="grid-sp"><div id="ladder"></div><div id="chain"></div></div>
  <div class="stats" id="margin" style="margin-top:12px"></div>
</section>

<section id="kerr-s">
  <h2>The strip as a Kerr rung</h2>
  <p class="lede">Rung D read as a Kerr hole with M = D/4 and a = √(D − 1)/2: its inner horizon is the critical line Re w = ½,
  its outer horizon Re w = (D − 1)/2 carries ζ's copy, and the flip w ↦ D/2 − w swaps them (D = 8 is E8, whose spectrum is
  ζ(w)ζ(w − 3)). Move δ to see what an off-line zero would be on each side of the dictionary.</p>
  <div class="chart"><svg id="kz" viewBox="0 0 680 345"></svg></div>
  <div class="controls">
    <div class="ctl"><label>Rung D <b id="dO"></b></label><input type="range" id="dS" min="2" max="8" step="0.5" value="8"></div>
    <div class="ctl"><label>Test zero off the line, δ <b id="eO"></b></label><input type="range" id="eS" min="0" max="0.5" step="0.01" value="0"></div>
  </div>
  <div class="stats" id="kstats"></div>
  <div class="card facts" id="kfacts"></div>
</section>

<section id="orbits-s">
  <h2>Levels, prime orbits and the Hodge index</h2>
  <p class="lede">A window of level x reaches u = log x. Each prime power n enters the Weil form as a closed orbit of length
  log n and weight Λ(n)/√n once log n &lt; log x. Read through the Hodge statements, each level asks for at most one negative
  direction, the photon. Level 3 is the first level with a prime orbit switched on.</p>
  <div class="chart"><svg id="oz" viewBox="0 0 680 250"></svg></div>
  <div class="controls">
    <div class="ctl"><label>Level x <b id="xO"></b></label><input type="range" id="xS" min="1.1" max="12" step="0.05" value="3"></div>
  </div>
  <div class="stats" id="ostats"></div>
  <div class="card facts" id="ofacts"></div>
</section>

<section id="dict-s">
  <h2>The dictionary</h2>
  <p class="lede">Each row is one object in three languages, with the Lean statements behind it. The Kerr and Hodge rows that
  concern positivity are equivalences with RH: they translate the problem; they do not shrink it.</p>
  <div class="tw"><table class="dict" id="dict"></table></div>
</section>

<footer>Generated by <span class="mono">scripts/resultsview.py</span>; DAG statuses from <span class="mono">dag/routes.jsonl</span>;
the 2026-11-11 and 11-12 intake statements, their doors and axioms from <span class="mono">dag/intake_graph.jsonl</span> (read off Lean
by <span class="mono">scripts/intake_graph.py</span>), the 2026-11-08 ones with the axiom line of their recorded <span class="mono">.out</span>;
numbers from the receipts named. Lattice points, prime types and the Sato–Tate and Plancherel densities from their definitions,
in this browser. ζ's zeros by
sign changes of Hardy's Z(t) (Riemann–Siegel with one correction term), Hecke values and orbit weights from their definitions,
all float64 in this browser: pictures of the definitions, not receipts and not statuses.</footer>
</main>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'index.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(x){ let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>'; return s; }
function ref(n){ const x = NODE(n);
  if (x) return `<a class="mono" style="font-size:11.5px" href="${vlink(n)}" title="${esc(x.c)}">${esc(short(n))}</a> ${badges(x)}`;
  const i = D.intake[n];
  if (i) return `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span>` +
    (i.ax ? `<span class="ax">${esc(i.ax)}</span>` : '<span class="badge b-missing">no axiom line</span>');
  const j = D.n12.ix[n];
  if (j) return `<span class="mono" style="font-size:11.5px" title="${esc(j.c + '\n' + j.f)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span>` +
    (j.e ? '<span class="badge b-equiv">⟺ RH</span>' : j.d ? '<span class="badge b-door">door</span>' : '') + `<span class="ax">${esc(j.ax)}</span>`;
  if (n === D.L3) return `<span class="mono" style="font-size:11.5px" title="${esc(D.L3file)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span><span class="ax">not yet in dag/routes.jsonl · ${esc(D.L3file)}</span>`;
  const k = D.now.loc[n];
  if (k) return `<span class="mono" style="font-size:11.5px" title="${esc(k.f)}">${esc(short(n))}</span> ` + (k.kind === 'whole'
    ? `<span class="badge b-missing" title="${esc(k.f)}: a whole-file module, sealed after dag/routes.jsonl was last generated">whole file</span>`
    : `<span class="badge b-intake">intake</span>` + (k.ax ? `<span class="ax">${esc(k.ax)}</span>` : `<span class="ax" title="no lake env lean output stored beside ${esc(k.f)}">no recorded output</span>`));
  return `<span class="mono" style="font-size:11.5px">${esc(short(n))}</span> <span class="badge b-missing">not in Lean data</span>`; }
const cls = n => { const x = NODE(n); return x ? (x.o ? 'open' : 'sealed') : (n === D.L3 ? 'intake' : ''); };
const fx = (v, n = 3) => Math.abs(v) >= 1e-2 && Math.abs(v) < 1e4 ? (+v).toFixed(n) : (+v).toExponential(n - 1);
const GE3 = 'RH.Stitch.TransferStep.widen_core_ge_three', W2 = 'RH.Stitch.TransferStep.widen_core_two',
  L72 = 'RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves';

// ---------- ladder ----------
function renderLadder(){
  const rows = [
    ['RH.Stitch.riemannHypothesis_of_widen_core', 'RiemannHypothesis', 'Mathlib’s statement, through the stitched door', ['RH.Stitch.riemannHypothesis_of_widen_core']],
    [GE3, 'Level n + 1 from level n, every n ≥ 3', 'the one open statement on the live path; at n it is PFLevel (n + 1)', [GE3, 'RH.Stitch.TransferStep.widen_core_iff']],
    [D.L3, 'Level 3: the step at n = 2', 'PFLevel 3: windows of support log 3; below 3 by monotonicity; the whole Weil form is sealed up to 7/2', [D.L3, W2, 'RH.Thesis.Transfer.pfLevel_mono', L72]],
    ['RH.Stitch.B2.photonFree_le_two', 'Levels up to 2', 'no prime term reaches these windows', ['RH.Stitch.B2.photonFree_le_two']],
  ];
  $('ladder').innerHTML = rows.map(([k, t, s, r], i) => (i ? '<div class="arrow">↑</div>' : '') +
    `<div class="rung ${cls(k)}"><b>${t}</b><span>${s}</span><div class="refs">${r.map(ref).join('<br>')}</div></div>`).join('');
  const k = D.kb, f = p => `<span class="mono">${esc(p)}</span>`, L = 'intake/raw/plans_2026-11-08/level_three';
  const steps = [
    ['The thesis band reduction, ported to the pin', `PFLevel 3 from six hypotheses at x = 7/2, T = ${k.T}, J = ${k.J}; its windows and Weil form are the DAG’s. ${f(L + '/band_port/')}`],
    ['Five scalar hypotheses, in the kernel', `${f(L + '/band_port/Scalars.lean')}, ${f(L + '/kernel_block/KernelBlock/LevelSmall.lean')}`],
    [`A minorant ℓ ≤ m − μ on (0, ${k.T}]`, `ten polynomial pieces from the sealed digamma series; the receipt samples the defect at ${fx(k.dmin)} to ${fx(k.dmax)}. ${f(L + '/kernel_block/KernelBlock/Minorant.lean')}`],
    ['Exact moments of ℓ', `the block entries as exact moments in even Legendre coordinates. ${f(L + '/kernel_block/KernelBlock/Moments.lean')}`],
    [`The block ${fx(k.lam, 1)}·‖p‖² ≤ Q(p), ${k.J} × ${k.J}`, `a rounded LDLᵀ with a diagonally dominant remainder, every table by decide +kernel. The receipt that sized it: λ_min = ${fx(k.lmin)}, Gershgorin slack ${fx(k.slack)}, closes: ${k.closes} (${f(k.rec)}, verdict ${esc(k.verdict)}).`],
  ];
  $('chain').innerHTML = '<div class="step" style="border-style:dashed"><b>How level 3 is proved</b><span>each step a module of the kernel proof, top to bottom, ending in ' + ref(D.L3) + '</span></div>' +
    steps.map(([t, s]) => `<div class="step"><b>${t}</b><span>${s}</span></div>`).join('');
  const w = D.wb;
  $('margin').innerHTML = [[fx(w.l2), 'λ(2): the level-2 margin'], [fx(w.l3), 'λ(3): the level-3 margin'],
    [fx(w.l3c), 'λ(3) with the prime-2 weight × 1.01']].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('') +
    `<div class="stat"><b style="font-size:13px;font-family:var(--sans);font-weight:500">${esc(w.rec)}</b><span>ground values at J = 80; that receipt’s own verdict, ${esc(w.verdict)}, is on its registered widening inequalities, not on these numbers</span></div>`;
}

// ---------- the Kerr rung ----------
function theta(t){ return t / 2 * Math.log(t / (2 * Math.PI)) - t / 2 - Math.PI / 8 + 1 / (48 * t) + 7 / (5760 * t * t * t); }
function hardyZ(t){ const a = Math.sqrt(t / (2 * Math.PI)), N = Math.floor(a), th = theta(t); let s = 0;
  for (let n = 1; n <= N; n++) s += Math.cos(th - t * Math.log(n)) / Math.sqrt(n);
  const p = a - N; let den = Math.cos(2 * Math.PI * p); if (Math.abs(den) < 1e-9) den = 1e-9;
  return 2 * s + ((N - 1) % 2 === 0 ? 1 : -1) * Math.pow(t / (2 * Math.PI), -0.25) * Math.cos(2 * Math.PI * (p * p - p - 1 / 16)) / den; }
const ZEROS = (() => { const z = []; let a = 10, fa = hardyZ(a);
  for (let b = 10.02; b <= 40; b += 0.02){ const fb = hardyZ(b);
    if (fa * fb < 0){ let lo = a, hi = b; for (let i = 0; i < 50; i++){ const m = (lo + hi) / 2; if (hardyZ(lo) * hardyZ(m) <= 0) hi = m; else lo = m; } z.push((lo + hi) / 2); }
    a = b; fa = fb; } return z; })();
const G0 = 18;
const KX = r => 60 + (r + 0.25) * 128.9, KY = i => 310 - i * (240 / 40);
const st = (x, y, s, a = 'middle', c = 'var(--muted)') => `<text x="${x}" y="${y}" text-anchor="${a}" font-size="12" fill="${c}" dominant-baseline="central" font-family="var(--sans)">${s}</text>`;
const f2 = (v, n = 2) => (+v).toFixed(n).replace(/\.?0+$/, '') || '0';
function renderKerr(){
  const Dd = +$('dS').value, d = +$('eS').value, inn = 0.5, cor = Dd / 4, out = (Dd - 1) / 2, ext = Dd === 2;
  let s = '';
  (ext ? [[0, 1]] : [[0, 1], [Dd / 2 - 1, Dd / 2]]).forEach(([a, b]) => s += `<rect x="${KX(a)}" y="70" width="${KX(b) - KX(a)}" height="240" fill="var(--hz)" opacity="0.09"/>`);
  s += `<line x1="60" y1="310" x2="640" y2="310" stroke="var(--grid)"/>`;
  [0, 1, 2, 3, 4].forEach(k => s += st(KX(k), 326, k));
  s += st(640, 340, 'Re w', 'end');
  ZEROS.forEach(g => s += st(54, KY(g), f2(g, 1), 'end'));
  s += st(54, 62, 'Im w', 'end');
  s += `<line x1="${KX(inn)}" y1="70" x2="${KX(inn)}" y2="310" stroke="var(--hz)" stroke-width="1.5"/>`;
  if (!ext){
    s += `<line x1="${KX(out)}" y1="70" x2="${KX(out)}" y2="310" stroke="var(--hz)" stroke-width="1.5"/>`;
    s += `<line x1="${KX(cor)}" y1="70" x2="${KX(cor)}" y2="310" stroke="var(--muted)" stroke-width="0.8" stroke-dasharray="4 4"/>`;
    s += st(KX(inn), 20, 'inner horizon r₋ = ½, the critical line', 'start', 'var(--hz)');
    s += st(KX(cor), 38, 'corner D/4 = ' + f2(cor) + ', the flip mirror');
    s += st(KX(out), 56, 'outer horizon r₊ = ' + f2(out) + ', ζ’s copy', KX(out) > 470 ? 'end' : 'middle', 'var(--hz)');
  } else s += st(KX(inn), 20, 'D = 2: both horizons meet at ½ (extremal), M₂ = ζ²', 'start', 'var(--hz)');
  ZEROS.forEach(g => { s += `<circle cx="${KX(inn)}" cy="${KY(g)}" r="4" fill="var(--hz)"/>`; if (!ext) s += `<circle cx="${KX(out)}" cy="${KY(g)}" r="4" fill="var(--hz)"/>`; });
  if (d > 0){
    const y = KY(G0);
    [[inn + d, true], [inn - d, false]].forEach(([p, al]) => { const q = Dd / 2 - p;
      if (!ext) s += `<line x1="${KX(p)}" y1="${y}" x2="${KX(q)}" y2="${y}" stroke="var(--test)" stroke-width="0.8" stroke-dasharray="2 3"/>`;
      [p, q].forEach(r => s += al ? `<circle cx="${KX(r)}" cy="${y}" r="5" fill="var(--test)"/>` : `<circle cx="${KX(r)}" cy="${y}" r="5" fill="none" stroke="var(--test)" stroke-width="1.5"/>`); });
    s += st(KX(inn), y + 16, d >= 0.5 ? 'Re ρ = 0 or 1: the photon, ruled out' : 'test zero at height 18 · filled aligned, hollow anti-aligned', 'start', 'var(--test)');
  }
  $('kz').innerHTML = s;
  $('dO').textContent = f2(Dd, 1) + ' · ' + (Dd === 2 ? 'Z², extremal' : Dd === 4 ? 'Z⁴' : Dd === 8 ? 'E8' : 'between lattices');
  $('eO').textContent = d === 0 ? '0 · on the line' : f2(d) + ' · off the line';
  const a = Math.sqrt(Dd - 1) / 2, Om = ext ? 1 : 2 / (Dd * Math.sqrt(Dd - 1));
  const A = G0 * Math.LN2, B = d * Math.LN2, k = 2 * Math.SQRT2, re = k * Math.cos(A) * Math.cosh(B), im = k * Math.sin(A) * Math.sinh(B);
  $('kstats').innerHTML = [
    ['M = ' + f2(Dd / 4, 3) + ', a = ' + f2(a, 3), 'the Kerr hole of the rung'],
    ['r₊ = ' + f2(out) + ', Ω_H = ' + f2(Om, 3), 'outer horizon and its spin rate'],
    [d === 0 ? 'ω = 18, real' : 'ω = 18 ∓ ' + f2(d) + 'i', d === 0 ? 'mode ω = −i(ρ − ½): a pure oscillation' : 'mode ω = −i(ρ − ½): one decays, one grows'],
    [d === 0 ? f2(re, 3) : f2(re, 3) + (im < 0 ? ' − ' : ' + ') + f2(Math.abs(im), 3) + 'i', 'Hecke value 2√2 cos(ω log 2); band ±2.83, real only on the line'],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
}
function renderKerrFacts(){
  $('kfacts').innerHTML = [
    ['A zero ρ is a mode ω = −i(ρ − ½); ω is real exactly when Re ρ = ½', ['RH.KerrModeMap.omega_real_iff']],
    ['Its Hecke value: ℓ^ρ + ℓ^(1−ρ) = 2√ℓ cos(ω log ℓ)', ['RH.KerrModeMap.hecke_eq_cos']],
    ['The photon is ω = −i/2; no zero of ζ with Re ρ > 0 takes the photon’s value p + 1 (this rules out Re ρ = 0 or 1 only)', ['RH.KerrModeMap.omega_photon', 'RH.PhotonRow.zetaZero_heckeEig_ne_photon']],
    ['Rung D spins at Ω_H = 2/(D√(D − 1)); anti-aligned modes are never superradiant', ['RH.KerrSuperradiance.omegaH_rung', 'RH.KerrSuperradiance.not_superradiant_anti']],
    ['RH holds exactly when no zero in the strip is anti-aligned (equivalent to RH)', ['RH.Helicity.rh_iff_no_antiAligned']],
    ['The spectral step is equivalent to RH', ['RH.WardSpectral.spectral_iff_rh']],
    ['E8’s spectrum is ζ(w) ζ(w − 3) up to its factor, and RH is the same as its zeros lying on its two lines; the flip is the rung reflection', ['RH.DLadder.ZE8_eq_zeta', 'RH.DimensionCollapse.rh_iff_e8Lines', 'RH.FoldOrbits.re_rungRefl']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}

// ---------- levels and orbits ----------
const PP = [[2, 2], [3, 3], [4, 2], [5, 5], [7, 7], [8, 2], [9, 3], [11, 11]];
const OU = u => 60 + u * (560 / 2.6);
function renderOrbits(){
  const x = +$('xS').value, L = Math.log(x); let s = '';
  s += `<rect x="${OU(0)}" y="24" width="${OU(L) - OU(0)}" height="14" rx="3" fill="var(--orb)" opacity="0.25"/>`;
  s += st(OU(0) + 4, 12, 'reach of a level-x window: u up to log x = ' + L.toFixed(3), 'start');
  s += `<line x1="${OU(0)}" y1="200" x2="${OU(2.6)}" y2="200" stroke="var(--grid)"/>`;
  [0, 0.5, 1, 1.5, 2, 2.5].forEach(k => s += st(OU(k), 214, k));
  s += st(OU(2.6), 234, 'u = orbit length log n', 'end');
  const on = [];
  PP.forEach(([n, p]) => { const u = Math.log(n), w = Math.log(p) / Math.sqrt(n), h = w * 150, lit = n < x; if (lit) on.push(n);
    s += `<rect x="${OU(u) - 7}" y="${200 - h}" width="14" height="${h}" rx="2" fill="${lit ? 'var(--orb)' : 'var(--muted)'}" opacity="${lit ? 0.9 : 0.3}"/>`;
    s += st(OU(u), 200 - h - 10, n, 'middle', lit ? 'var(--ink)' : 'var(--muted)'); });
  s += `<line x1="${OU(L)}" y1="44" x2="${OU(L)}" y2="200" stroke="var(--orb)" stroke-dasharray="3 3"/>`;
  $('oz').innerHTML = s;
  $('xO').textContent = x.toFixed(2).replace(/\.?0+$/, '');
  const key = x <= 2 ? 'RH.Stitch.B2.photonFree_le_two' : x <= 3 ? D.L3 : x <= 3.5 ? L72 : GE3;
  $('ostats').innerHTML = `<div class="stat"><b style="font-size:13px;font-family:var(--sans);font-weight:500">${ref(key)}</b><span>what covers this level</span></div>` +
    `<div class="stat"><b>${on.length ? on.join(', ') : 'none'}</b><span>prime powers n &lt; x switched on (bar height Λ(n)/√n)</span></div>` +
    `<div class="stat"><b>${x <= 2 ? '—' : x <= 3 ? fx(D.wb.l3) : x <= 3.5 ? '≥ 0' : '?'}</b><span>${x <= 2 ? 'no prime term at these levels' : x <= 3 ? 'λ(3), the margin with the prime-2 orbit on' : x <= 3.5 ? 'the whole Weil form, sealed up to 7/2' : 'not certified here; the widen_budget receipt has λ(4) unconverged'}</span></div>`;
}
function renderOrbitFacts(){
  $('ofacts').innerHTML = [
    ['The prime term of the Weil form is a sum over closed orbits: the m-th winding of the orbit of p, length m log p, weighs Λ(p^m)/√(p^m)', ['RH.KnotsPrimes.primeComb_eq_orbits', 'RH.KnotsPrimes.orbit_weight']],
    ['On a finite family of windows, the Hodge hypothesis is the same as at most one negative direction', ['RH.Hodge.weil_hodgeHyp_iff_index_le_one']],
    ['The model: the lattice U ⊕ E8, its signature and its Hodge index', ['RH.E8Hodge.lattice_signature_1_9', 'RH.E8Hodge.lattice_hodge_index']],
    ['Photon-free positivity at every level is RH', ['RH.Thesis.PhotonFree.photonFree_iff_rh']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}

// ---------- dictionary ----------
function renderDict(){
  const rows = [
    ['Inner horizon r₋ = ½', 'The critical line', 'E8’s first line, Re w = ½', ['RH.DimensionCollapse.rh_iff_e8Lines']],
    ['Outer horizon r₊ = (D − 1)/2', 'ζ’s copy on rung D', 'E8’s second line, Re w = 7/2, from ζ(w − 3)', ['RH.DLadder.ZE8_eq_zeta']],
    ['The flip swapping the horizons', 'w ↦ D/2 − w about the corner D/4', 's ↦ 8 − s on E8', ['RH.FoldOrbits.re_rungRefl']],
    ['A mode ω = −i(ρ − ½)', 'A zero ρ', '—', ['RH.KerrModeMap.omega_real_iff', 'RH.KerrModeMap.hecke_eq_cos']],
    ['The photon, ω = −i/2', 'The pole, Re ρ = 1', 'The class H with norm −2', ['RH.KerrModeMap.omega_photon', 'RH.PhotonRow.zetaZero_heckeEig_ne_photon', 'RH.E8Hodge.lattice_signature_1_9']],
    ['Aligned and anti-aligned', 'ρ and 1 − ρ̄, both present for an off-line zero', '—', ['RH.Helicity.rh_iff_no_antiAligned']],
    ['Spectral positivity', 'RH', 'Hodge index: nothing negative orthogonal to H', ['RH.WardSpectral.spectral_iff_rh', 'RH.Thesis.PhotonFree.photonFree_iff_rh', 'RH.Hodge.weil_hodgeHyp_iff_index_le_one']],
    ['—', 'A prime power n', 'A closed orbit of length log n in the prime term', ['RH.KnotsPrimes.primeComb_eq_orbits']],
    ['—', 'The level x', 'The Hodge index on windows of support log x', ['RH.Stitch.TransferStep.widen_core_iff', D.L3, GE3]],
  ];
  $('dict').innerHTML = '<tr><th>Kerr</th><th>RH</th><th>E8 / Hodge</th><th>In Lean</th></tr>' +
    rows.map(([a, b, c, r]) => `<tr><td>${a}</td><td>${b}</td><td>${c}</td><td>${r.map(ref).join('<br>')}</td></tr>`).join('');
}

// ---------- 2026-11-11 and 11-12 ----------
const N = D.n12;
const FLD = {z: {name: 'ζ', c: 'var(--c-z)'}, i: {name: 'ℚ(i)', c: 'var(--c-i)'}, w: {name: 'ℚ(√−3)', c: 'var(--c-w)'}, g: {name: 'ℚ(√5)', c: 'var(--c-g)'}};
const CHI = {z: n => 0, i: n => n % 2 === 0 ? 0 : (n % 4 === 1 ? 1 : -1), w: n => n % 3 === 0 ? 0 : (n % 3 === 1 ? 1 : -1),
  g: n => n % 5 === 0 ? 0 : (n % 5 === 1 || n % 5 === 4 ? 1 : -1)};
const weight = (f, n) => f === 'z' ? 1 : 1 + CHI[f](n);
const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const primePow = n => { for (let p = 2; p <= n; p++) if (n % p === 0){ let m = n; while (m % p === 0) m /= p; return m === 1 ? p : 0; } return 0; };
const sup = e => String(e).split('').map(c => '⁻⁰¹²³⁴⁵⁶⁷⁸⁹'['-0123456789'.indexOf(c)]).join('');
const near = (rows, x) => rows.reduce((b, r) => Math.abs(r[0] - x) < Math.abs(b[0] - x) ? r : b, rows[0]);
const at = (rows, x) => { const r = near(rows, x); return Math.abs(r[0] - x) < 1e-6 ? fx(r[1]) : '—'; };
const facts = list => list.map(([t, r]) => `<div>${t}${r.length ? '<br>' + r.map(ref).join(' · ') : ''}</div>`).join('');
const recOf = name => N.rec.find(r => r.r === name);

function renderLevels(){
  const X0 = 1.5, X1 = 20, px = x => 80 + (x - X0) / (X1 - X0) * 556;
  const y0 = N.ylo, y1 = N.yhi, py = v => 46 + (y1 - Math.log10(v)) / (y1 - y0) * 182;
  let s = '';
  for (let e = y0; e <= y1; e++){ const y = py(10 ** e); s += `<line x1="80" y1="${y}" x2="636" y2="${y}" stroke="var(--grid)"/>`;
    if ((y1 - e) % 2 === 0) s += st(74, y, '10' + sup(e), 'end'); }
  [[3.5, 'z', 'ζ: every level ≤ 7/2, sealed', 3], [5, 'i', 'ℚ(i): every level ≤ 5, intake', 16], [2, 'g', 'ℚ(√5): every level ≤ 2, intake', 29]].forEach(([b, f, t, y]) => {
    s += `<rect x="${px(X0)}" y="${y}" width="${px(b) - px(X0)}" height="9" rx="2" fill="${FLD[f].c}" opacity="0.4"/>`;
    s += st(px(b) + 6, y + 4.5, t, 'start', 'var(--ink)'); });
  [['z', N.zt], ['i', N.qi], ['w', N.w3], ['g', N.gd]].forEach(([f, rows]) => {
    s += `<polyline fill="none" stroke="${FLD[f].c}" stroke-width="2" points="${rows.map(r => px(r[0]).toFixed(1) + ',' + py(r[1]).toFixed(1)).join(' ')}"/>`;
    const r = rows[rows.length - 1];
    s += st(px(r[0]) + (f === 'z' || f === 'g' ? 6 : -4), py(r[1]) + (f === 'z' || f === 'g' ? 0 : -11), FLD[f].name, f === 'z' || f === 'g' ? 'start' : 'end', FLD[f].c); });
  [['i', N.qi, 6], ['g', N.gd, 4]].forEach(([f, rows, x]) => { const r = near(rows, x), X = px(r[0]), Y = py(r[1]);
    s += `<path d="M${X} ${Y - 7}l7 7l-7 7l-7 -7z" fill="var(--panel)" stroke="${FLD[f].c}" stroke-width="2"><title>${FLD[f].name}: a dual certificate at level ${x} found numerically, not in Lean</title></path>`; });
  s += `<line x1="80" y1="230" x2="636" y2="230" stroke="var(--muted)"/>`;
  for (let x = 2; x <= 20; x += 2) s += st(px(x), 240, x);
  [['z', 262], ['i', 278], ['w', 294], ['g', 310]].forEach(([f, y]) => { s += st(74, y, FLD[f].name, 'end', FLD[f].c);
    for (let n = 2; n <= 20; n++){ if (!primePow(n)) continue; const w = weight(f, n), x = px(n);
      s += w === 2 ? `<rect x="${x - 4.5}" y="${y - 4.5}" width="9" height="9" rx="1.5" fill="${FLD[f].c}"/>`
        : w === 1 ? `<rect x="${x - 4}" y="${y - 4}" width="8" height="8" rx="1.5" fill="none" stroke="${FLD[f].c}" stroke-width="1.5"/>`
        : `<path d="M${x - 3.5} ${y - 3.5}l7 7m0 -7l-7 7" stroke="var(--muted)" stroke-width="1.3"/>`; } });
  for (let n = 2; n <= 20; n++) if (primePow(n)) s += st(px(n), 326, n, 'middle', 'var(--muted)');
  $('lz').innerHTML = s;
  const XS = [3, 4, 5, 6, 8, 10, 14, 20];
  $('ltab').innerHTML = '<tr><th>λ₁ at level x</th>' + XS.map(x => `<th>x = ${x}</th>`).join('') + '</tr>' +
    [['z', N.zt], ['i', N.qi], ['w', N.w3], ['g', N.gd]].map(([f, rows]) => `<tr><td style="color:${FLD[f].c};font-weight:600">${FLD[f].name}</td>` +
      XS.map(x => `<td class="mono">${at(rows, x)}</td>`).join('') + '</tr>').join('');
  $('lfacts').innerHTML = facts([
    ['ζ: the whole Weil form is non-negative at every level 1 < x ≤ 7/2; level 3 is the step at n = 2', [L72, D.L3, W2]],
    ['ζ beyond: the one open statement on the live path, PFLevel (n + 1) for every n ≥ 3', [GE3]],
    ['ℚ(i): photon-free positivity at levels 3, 4 and 5, so at every level 1 < x ≤ 5; levels 4 and 5 by dual certificates the kernel checks piece by piece', ['RH.QiChain.pfLevelK_three', 'RH.QiCheck.pfLevelK_four', 'RH.QiCheck5.pfLevelK_five', 'RH.QiChain.pfLevelK_mono']],
    [`ℚ(√−3): its criterion is sealed (${ref('RH.EisCriterion.weilCriterionE')}); no level above 2 in Lean, measured only. The curves: ζ and ℚ(i) from <span class="mono">${esc(N.flow.i.rec)}</span>, verdict ${esc(N.flow.i.v)}; ℚ(√−3) from <span class="mono">${esc(N.flow.w.rec)}</span>, verdict ${esc(N.flow.w.v)}`, []],
    [`ℚ(i) at level 6: dual certificates found numerically once the far-cosine budget is raised (<span class="mono">2026-11-16_qi_six_budget</span>, verdict ${esc(D.now.rec['2026-11-16_qi_six_budget'])}); not in Lean`, []],
    [`ℚ(√5), the golden field: its criterion is proved in intake and its levels up to 2; its curve is the golden form's lowest value on pole-free windows, from <span class="mono">2026-11-16_golden_low_levels</span> (2 to 4, the margin 2μ + log 5) and <span class="mono">2026-11-17_golden_ladder</span> (4 to 12), both verdict positive: positive and falling at every measured level, ${fx(N.gd[N.gd.length - 1][1])} at ${N.gd[N.gd.length - 1][0]}. A finite-basis minimum is an upper bound for the true infimum, so these are not proofs`, ['RH.Bootstrap.GoldenChain.weilCriterionG', 'RH.Bootstrap.GoldenChain.pfLevelG_of_le_two', 'RH.Bootstrap.GoldenChain.pfLevelG_four_of_magicW']],
  ]);
}

let FF = 'i';
function flowSeg(){ $('fseg').innerHTML = ['i', 'w', 'z'].map(f => `<button data-f="${f}" class="${f === FF ? 'on' : ''}">${FLD[f].name}</button>`).join(''); }
function renderFlow(reset){
  const f = N.flow[FF], rows = f.rows, X0 = rows[0][0], X1 = rows[rows.length - 1][0], sl = $('fS');
  if (reset){ sl.min = X0; sl.max = X1; sl.value = X1; }
  const row = near(rows, +sl.value), px = v => 60 + (v - X0) / (X1 - X0) * 530, py = t => 316 - t / 40 * 290;
  let s = '';
  [0, 10, 20, 30, 40].forEach(t => { s += `<line x1="60" y1="${py(t)}" x2="590" y2="${py(t)}" stroke="var(--grid)"/>` + st(54, py(t), t, 'end'); });
  const step = X1 - X0 > 6 ? 2 : 0.5;
  for (let v = Math.ceil(X0 / step) * step; v <= X1 + 1e-9; v += step) s += st(px(v), 330, f2(v, 2));
  s += st(54, 12, 'height', 'end');
  const T = f.tz.map(g => [g, 'z']).concat(f.tl.map(g => [g, 'l'])).sort((a, b) => a[0] - b[0]);
  let last = -1e9;
  T.forEach(([g, k]) => { const y = py(g), c = k === 'z' ? 'var(--c-z)' : FLD[FF].c;
    s += `<line x1="60" y1="${y}" x2="590" y2="${y}" stroke="${c}" stroke-dasharray="5 4" opacity="0.8"/>`;
    if (Math.abs(y - last) >= 10){ s += st(596, y, f2(g, 2), 'start', c); last = y; } });
  let d = '';
  rows.forEach(r => r[3].forEach(z => { d += `M${(px(r[0]) - 0.9).toFixed(1)} ${(py(z) - 0.9).toFixed(1)}h1.8v1.8h-1.8z`; }));
  s += `<path d="${d}" fill="var(--ink)" opacity="0.5"/>`;
  s += `<line x1="${px(row[0])}" y1="22" x2="${px(row[0])}" y2="316" stroke="${FLD[FF].c}"/>`;
  row[3].forEach(z => s += `<circle cx="${px(row[0])}" cy="${py(z)}" r="3.5" fill="${FLD[FF].c}"/>`);
  $('fz').innerHTML = s;
  $('fO').textContent = f2(row[0], 2);
  const tg = T.map(t => t[0]), locked = tg.filter(g => row[3].some(z => Math.abs(z - g) < 0.05)).length;
  const z1 = row[3].length ? Math.min(...row[3]) : null;
  $('fstats').innerHTML = [
    [fx(row[1]), 'λ₁, the ground state’s margin at this level'],
    [fx(row[2] / row[1], 3), 'λ₂/λ₁, the gap to the next state'],
    [`${locked} of ${tg.length}`, 'zeros below height 40 with a transform zero within 0.05 of them (a display threshold)'],
    [z1 === null ? '—' : f2(z1 - tg[0], 4), `the lowest transform zero minus the first zero, ${f2(tg[0], 4)}`],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  const note = {
    i: `Measured on <span class="mono">${esc(f.rec)}</span>, verdict ${esc(f.v)}. That the zeros settle in increasing order, each coming down from above, was read off its data afterwards, not registered before it. Its registered Part A found no exchange of zeros at avoided crossings and no jump at the split prime 13: the ground state reads the zeros of ζ<sub>ℚ(i)</sub> = ζ · L(·, χ₋₄); it does not constrain them.`,
    w: `Registered in advance and measured on <span class="mono">${esc(f.rec)}</span>, verdict ${esc(f.v)}: the photon-free ground state takes the first eight zeros of ζ<sub>ℚ(√−3)</sub> = ζ · L(·, χ₋₃) in increasing order and keeps them, and the door form's ground state comes down onto the first, ${f2(f.tl[0], 4)}, from above. Its margins are far below ℚ(i)'s.`,
    z: `Rung 1 of <span class="mono">${esc(f.rec)}</span>: ζ alone, at the levels 1.5 to 4 that receipt computed.`,
  };
  $('ffacts').innerHTML = `<div>${note[FF]}</div>`;
}

const SPR = N.sat.map(r => r.p), SAT = p => N.sat.find(r => r.p === p);
let SP = 2, SMODE = 'one', SSEL = new Set(SPR);
const STd = t => 2 / Math.PI * Math.sin(t) ** 2;
const PLd = p => t => (p + 1) / ((Math.sqrt(p) + 1 / Math.sqrt(p)) ** 2 - 4 * Math.cos(t) ** 2) * STd(t);
const selPrimes = () => SMODE === 'one' ? [SP] : SPR.filter(p => SSEL.has(p));
const crv = (F, px, py, c, dash, w = 2) => `<polyline fill="none" stroke="${c}" stroke-width="${w}"${dash ? ' stroke-dasharray="5 4"' : ''} points="${Array.from({length: 161}, (_, i) => { const t = i / 160 * Math.PI; return px(t).toFixed(1) + ',' + py(F(t)).toFixed(1); }).join(' ')}"/>`;
function satSeg(){
  $('smode').innerHTML = [['one', 'One prime'], ['stack', 'Stack the primes']].map(([m, l]) => `<button data-m="${m}" class="${SMODE === m ? 'on' : ''}">${l}</button>`).join('');
  $('sseg').innerHTML = SPR.map(p => `<button data-p="${p}" class="${(SMODE === 'one' ? p === SP : SSEL.has(p)) ? 'on' : ''}">p = ${p}</button>`).join('');
}
function renderRidge(){
  const ps = selPrimes(), RH = 54, top = 70, H = top + ps.length * RH + 48, px = t => 78 + t / Math.PI * 300;
  let ym = 2 / Math.PI;
  ps.forEach(p => { const d = SAT(p), dt = Math.PI / d.h.length; d.h.forEach(c => ym = Math.max(ym, c / (d.n * dt))); for (let i = 0; i <= 100; i++) ym = Math.max(ym, PLd(p)(i / 100 * Math.PI)); });
  let s = st(456, 12, 'Plancherel μₚ, each row its own p', 'end', 'var(--c-z)') + st(456, 26, 'Sato–Tate (2/π) sin²θ, the same in every row', 'end', 'var(--muted)') +
    st(456, 40, 'cusp-form angles', 'end', 'var(--c-i)') + st(456, 54, 'cusp limits |a| = 2√p', 'end', 'var(--hz)');
  ps.forEach((p, k) => { const d = SAT(p), dt = Math.PI / d.h.length, base = top + (k + 1) * RH, py = v => base - v / ym * (RH - 8);
    s += `<line x1="${px(0)}" y1="${base}" x2="${px(Math.PI)}" y2="${base}" stroke="var(--grid)"/>`;
    d.h.forEach((c, i) => { const v = c / (d.n * dt); s += `<rect x="${(px(i * dt) + 0.4).toFixed(1)}" y="${py(v).toFixed(1)}" width="${(px(dt) - px(0) - 0.8).toFixed(1)}" height="${(base - py(v)).toFixed(1)}" fill="var(--c-i)" opacity="0.35"/>`; });
    s += crv(STd, px, py, 'var(--muted)', true, 1.5) + crv(PLd(p), px, py, 'var(--c-z)', false, 2);
    s += st(70, base - (RH - 8) / 2, 'p = ' + p, 'end', 'var(--ink)');
    s += `<text x="388" y="${base - RH + 22}" font-size="10.5" fill="var(--muted)" font-family="var(--sans)">to ST ${fx(d.dst)}</text><text x="388" y="${base - RH + 36}" font-size="10.5" fill="var(--c-z)" font-family="var(--sans)">to μₚ ${fx(d.dpl)}</text>`; });
  const yb = top + ps.length * RH;
  [0, Math.PI].forEach(t => s += `<line x1="${px(t)}" y1="${top}" x2="${px(t)}" y2="${yb}" stroke="var(--hz)" stroke-width="2"/>`);
  [[0, '0'], [Math.PI / 2, 'π/2'], [Math.PI, 'π']].forEach(([t, l]) => s += st(px(t), yb + 12, l));
  s += st(px(Math.PI / 2), yb + 36, 'Satake angle θ, where a = 2√p cos θ', 'middle');
  $('sz').setAttribute('viewBox', `0 0 460 ${H}`);
  $('sz').innerHTML = s;
}
function renderSatake(){
  if (SMODE === 'stack') renderRidge(); else renderHistOne();
  renderCircle();
  renderSatStats();
  renderSatFacts();
}
function renderHistOne(){
  const d = SAT(SP), p = SP, nb = d.h.length, dt = Math.PI / nb, ST = STd, PL = PLd(p);
  const dens = d.h.map(c => c / (d.n * dt));
  $('sz').setAttribute('viewBox', '0 0 460 296');
  let ym = Math.max(...dens, 2 / Math.PI); for (let i = 0; i <= 200; i++) ym = Math.max(ym, PL(i / 200 * Math.PI)); ym *= 1.25;
  const px = t => 120 + t / Math.PI * 326, py = v => 244 - v / ym * 200;
  let s = `<line x1="${px(0)}" y1="244" x2="${px(Math.PI)}" y2="244" stroke="var(--muted)"/>`;
  [[0, '0'], [Math.PI / 4, 'π/4'], [Math.PI / 2, 'π/2'], [3 * Math.PI / 4, '3π/4'], [Math.PI, 'π']].forEach(([t, l]) => s += st(px(t), 256, l));
  s += st(px(Math.PI / 2), 288, 'Satake angle θ, where a = 2√p cos θ', 'middle');
  dens.forEach((v, i) => s += `<rect x="${(px(i * dt) + 0.5).toFixed(1)}" y="${py(v).toFixed(1)}" width="${(px(dt) - px(0) - 1).toFixed(1)}" height="${(244 - py(v)).toFixed(1)}" fill="var(--c-i)" opacity="0.35"/>`);
  const curve = (F, c, dash) => `<polyline fill="none" stroke="${c}" stroke-width="2"${dash ? ' stroke-dasharray="5 4"' : ''} points="${Array.from({length: 201}, (_, i) => { const t = i / 200 * Math.PI; return px(t).toFixed(1) + ',' + py(F(t)).toFixed(1); }).join(' ')}"/>`;
  s += curve(ST, 'var(--muted)', true) + curve(PL, 'var(--c-z)', false);
  s += st(446, 12, 'Plancherel μₚ, p fixed', 'end', 'var(--c-z)') + st(446, 26, 'Sato–Tate (2/π) sin²θ', 'end', 'var(--muted)') +
    st(446, 40, 'cusp-form angles', 'end', 'var(--c-i)') + st(446, 54, 'cusp limits |a| = 2√p', 'end', 'var(--hz)');
  [0, Math.PI].forEach(t => s += `<line x1="${px(t)}" y1="66" x2="${px(t)}" y2="244" stroke="var(--hz)" stroke-width="2"/>`);
  s += st(px(0), 271, 'a = +2√p', 'middle', 'var(--hz)') + st(456, 271, 'a = −2√p', 'end', 'var(--hz)');
  s += `<circle cx="50" cy="132" r="6" fill="var(--test)"/>` + st(50, 110, 'photon', 'middle', 'var(--test)') +
    st(50, 156, 'a = p + 1 = ' + (p + 1), 'middle') + st(50, 174, 'θ = i · ½ log p', 'middle') +
    st(50, 192, '= ' + (0.5 * Math.log(p)).toFixed(4) + ' i', 'middle') + st(50, 214, 'outside the limit', 'middle', 'var(--muted)');
  $('sz').innerHTML = s;
}
function renderSatStats(){
  const lv = `over the levels ${N.levels.map(l => l[0]).join(', ')} (dimensions ${N.levels.map(l => l[1]).join(', ')})`;
  let rows;
  if (SMODE === 'one'){ const d = SAT(SP), p = SP;
    rows = [[String(d.n), `cusp-form angles at p = ${p}, ${lv}`], [fx(d.dst), 'Kolmogorov distance to Sato–Tate'], [fx(d.dpl), 'Kolmogorov distance to Plancherel μₚ'],
      [f2(d.dst / d.dpl, 1) + '×', `closer to μₚ (${esc(N.satrec)}, Part B)`], [d.mx.toFixed(4), `the largest |a|/2√p over the ${d.n} cusp forms: inside the cusp limit 1`]];
  } else { const ds = selPrimes().map(SAT), a = ds[0], b = ds[ds.length - 1], dpl = ds.map(d => d.dpl);
    rows = [[`${a.n} each`, `cusp-form angles at each of ${ds.length} primes, ${lv}`],
      [`${fx(a.dst)} → ${fx(b.dst)}`, `distance to Sato–Tate from p = ${a.p} to p = ${b.p}: it falls as p grows`],
      [`${fx(Math.min(...dpl))} – ${fx(Math.max(...dpl))}`, 'distance to Plancherel μₚ at every p: it stays flat'],
      [Math.max(...ds.map(d => d.mx)).toFixed(4), 'the largest |a|/2√p over all of them: inside the cusp limit 1']];
  }
  $('sstats').innerHTML = rows.map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
}
function renderSatFacts(){
  const be = recOf('2026-11-12_born_exact');
  $('sfacts').innerHTML = facts([
    ['How + and − are modelled: each cusp form gives a pair, α = e<sup>+iθ</sup> (amber) and its conjugate ᾱ = e<sup>−iθ</sup> (blue). Its eigenvalue λ is real, so the pair satisfies α + ᾱ = λ and αᾱ = ℓ, |α| = √ℓ (divided by √ℓ, the unit circle). Every +θ has its −θ: the picture is a mirror image across the real axis, with no handedness, and the flip α ↦ 1/α swaps the colours. The histogram folds ±θ into [0, π]', ['RHIntake.EichlerRam.satake_add_conj', 'RHIntake.EichlerRam.satake_mul_conj', 'RHIntake.EichlerRam.norm_satake']],
    ['The flip of the Flow page is the mirror w ↦ D/2 − w of rung D, which fixes exactly the corner line Re w = D/4; at the prime p it is α ↦ 1/α. The photon part of a theta function of rank D is ζ(w)ζ(w − m), m = D/2 − 1, so its prime p has eigenvalue σ<sub>m</sub>(p) and normalised pair p<sup>±m/2</sup>. The Brandt modules’ theta series come from rank-4 lattices (the norm forms of quaternion ideals): D = 4, m = 1, the photon σ₁(p) = p + 1 and its pair √p, 1/√p', ['RH.FoldOrbits.re_rungRefl', 'RH.FoldOrbits.rungRefl_fixed_iff', 'RH.FoldOrbits.eis_dirichlet']],
    ['The cusp limit at p = 2, in Lean on the certified Brandt levels: an eigenvalue λ of B₂ orthogonal to the photon (the mass vector) has (λ/√2)² ≤ 4, that is |λ| ≤ 2√2, from the level’s Ramanujan certificate; λ/√2 is then a Lee–Yang site', ['RH.BrandtSites.brandtCert_site_sq_le_four', 'RH.FillM8.BrandtCert.ramanujan_sq']],
    ['The photon is the eigenvalue p + 1 = 2√p cosh(½ log p): its Satake parameter is cosh(½ log p) > 1, an imaginary angle, frequency i/2', ['RH.BornPhoton.satakeU_photon', 'RH.BornPhoton.imFreq_photon']],
    ['The thesis’s Born witness took it at angle 0, and that clamp was its whole floor', ['RH.BornPhoton.old_photon_angle']],
    ['At its exact angle the photon’s term is (∫ g cosh(w/2))², the Weil form’s pole moment squared, and 0 on pole-free windows', ['RH.BornPhoton.termExact_photon', 'RH.BornPhoton.weilForm_pole_split', 'RH.BornPhoton.bornWitnessExact_photon_poleFree']],
    [`Measured with the photon fixed on <span class="mono">${esc(be.r)}</span>, verdict ${esc(be.v)}: ${esc(be.w)}`, []],
  ]);
}

let SFP = 0, SPLAY = 0, SLOOP = 0, SLOOPON = false;  // SFP ∈ [0, 1]: how far the flip α ↦ 1/α has turned
function renderCircle(){ if (SMODE === 'stack') renderRings(); else renderCircleOne(); }
function renderRings(){
  const ps = selPrimes(), n = ps.length, e = 1 - 2 * SFP, cx = 150, cy = 130, R0 = 36, R1 = 96;
  let c = `<line x1="14" y1="${cy}" x2="286" y2="${cy}" stroke="var(--grid)"/><line x1="${cx}" y1="14" x2="${cx}" y2="246" stroke="var(--grid)"/>`;
  ps.forEach((p, k) => { const R = n === 1 ? 72 : R0 + (R1 - R0) * k / (n - 1), d = SAT(p);
    c += `<circle cx="${cx}" cy="${cy}" r="${R.toFixed(1)}" fill="none" stroke="var(--hz)" stroke-width="1.3"/>`;
    const pth = sg => d.a.map(t => { const th = sg * t, x = cx + R * Math.cos(th * e), y = cy - R * Math.sin(th * e); return `M${(x - 1.6).toFixed(1)} ${y.toFixed(1)}a1.6 1.6 0 1 0 3.2 0a1.6 1.6 0 1 0 -3.2 0`; }).join('');
    c += `<path d="${pth(1)}" fill="var(--c-i)" opacity="0.28"/><path d="${pth(-1)}" fill="var(--c-z)" opacity="0.28"/>`;
    const phi = n === 1 ? 0 : ((n - 1) / 2 - k) * 0.14, g = 7 * 0.5 * Math.log(p) * e, ro = R + g, ri = R - g;
    c += `<circle cx="${(cx + ro * Math.cos(phi)).toFixed(1)}" cy="${(cy - ro * Math.sin(phi)).toFixed(1)}" r="3.6" fill="var(--test)"/>`;
    c += `<circle cx="${(cx + ri * Math.cos(phi)).toFixed(1)}" cy="${(cy - ri * Math.sin(phi)).toFixed(1)}" r="3.2" fill="var(--panel)" stroke="var(--test)" stroke-width="1.5"/>`;
    c += `<text x="${cx + 3}" y="${(cy - R - 3).toFixed(1)}" font-size="9.5" fill="var(--ink)" font-family="var(--sans)">${p}</text>`; });
  c += st(cx, 250, `one ring per prime, p = ${ps[0]} innermost`, 'middle', 'var(--hz)') + st(cx, 266, 'on every ring |α| = 1', 'middle', 'var(--hz)') +
    st(cx, 282, 'photons on their own rays: √p ●, 1/√p ○', 'middle', 'var(--test)');
  $('sc').innerHTML = c;
  $('sflipcap').textContent = SFP === 0 ? '' : SFP === 1 ? 'flipped at every prime: √p and 1/√p have traded places, and each cusp pair with its conjugate' : 'flipping…';
}
function renderCircleOne(){
  const d = SAT(SP), p = SP, e = 1 - 2 * SFP, cx = 150, cy = 136, U = 72;
  const at = (la, th) => { const r = U * (1 + 0.5 * la * e); return [cx + r * Math.cos(th * e), cy - r * Math.sin(th * e)]; };  // α^(1−2t), α = e^(la + iθ)
  let c = `<line x1="14" y1="${cy}" x2="286" y2="${cy}" stroke="var(--grid)"/><line x1="${cx}" y1="18" x2="${cx}" y2="254" stroke="var(--grid)"/>`;
  c += `<circle cx="${cx}" cy="${cy}" r="${U}" fill="none" stroke="var(--hz)" stroke-width="2"/>`;
  const pth = sg => d.a.map(t => { const [x, y] = at(0, sg * t); return `M${(x - 2.2).toFixed(1)} ${y.toFixed(1)}a2.2 2.2 0 1 0 4.4 0a2.2 2.2 0 1 0 -4.4 0`; }).join('');
  c += `<path d="${pth(1)}" fill="var(--c-i)" opacity="0.32"/><path d="${pth(-1)}" fill="var(--c-z)" opacity="0.32"/>`;
  c += `<circle cx="${cx + U}" cy="${cy}" r="7" fill="none" stroke="var(--muted)" stroke-dasharray="2 2"/>`;
  const L = 0.5 * Math.log(p), po = at(L, 0), pi = at(-L, 0);
  c += `<circle cx="${po[0].toFixed(1)}" cy="${cy}" r="5" fill="var(--test)"/><circle cx="${pi[0].toFixed(1)}" cy="${cy}" r="5" fill="none" stroke="var(--test)" stroke-width="2"/>`;
  const outer = po[0] >= pi[0];
  c += st(po[0] + (outer ? 3 : -3), cy - 14, '√p', outer ? 'start' : 'end', 'var(--test)') + st(pi[0] + (outer ? -3 : 3), cy - 14, '1/√p', outer ? 'end' : 'start', 'var(--test)');
  c += st(cx + U - 8, cy + 22, 'angle 0: the old clamp', 'middle', 'var(--muted)');
  c += st(cx, cy - U - 14, 'cusp limit |α| = 1', 'middle', 'var(--hz)') +
    st(cx, cy + U + 22, `${d.n} pairs: e<tspan baseline-shift="super" font-size="9">+iθ</tspan> amber, e<tspan baseline-shift="super" font-size="9">−iθ</tspan> blue`, 'middle', 'var(--c-i)') +
    st(cx, cy + U + 40, 'photon pair √p (filled), 1/√p (ring)', 'middle', 'var(--test)');
  $('sc').innerHTML = c;
  $('sflipcap').textContent = SFP === 0 ? '' : SFP === 1 ? 'flipped: √p and 1/√p have traded places, and each cusp pair with its conjugate' : 'flipping…';
}
function stopLoop(){ SLOOPON = false; cancelAnimationFrame(SLOOP); $('sloop').textContent = 'Keep flipping'; $('sloop').classList.remove('on'); }
$('sflip').addEventListener('click', () => { cancelAnimationFrame(SPLAY); if (SLOOPON) stopLoop();
  const from = SFP > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now();
  const step = now => { const u = Math.min(1, (now - t0) / 1800); SFP = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * u)); if (u >= 1) SFP = to; renderCircle(); if (u < 1) SPLAY = requestAnimationFrame(step); };
  SPLAY = requestAnimationFrame(step); });
$('sloop').addEventListener('click', () => { if (SLOOPON){ stopLoop(); return; } cancelAnimationFrame(SPLAY); SLOOPON = true;
  $('sloop').textContent = 'Stop flipping'; $('sloop').classList.add('on');
  const t0 = performance.now() - Math.acos(1 - 2 * SFP) / Math.PI * 1800; let last = 0;
  const step = now => { if (now - last > 33){ last = now; SFP = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 1800); renderCircle(); } if (SLOOPON) SLOOP = requestAnimationFrame(step); };
  SLOOP = requestAnimationFrame(step); });

// Plancherel → Sato–Tate: the two laws from their definitions; the data's distances from the receipt
const PR1009 = (() => { const a = []; for (let n = 2; n <= 1009; n++) if (isPrime(n)) a.push(n); return a; })();
function lawDist(p){ const M = 800, h = Math.PI / M, F = PLd(p); let a = 0, b = 0, vP = F(0), vS = 0; const fp = [], fs = [];
  for (let i = 1; i <= M; i++){ const t = i * h, nP = F(t), nS = STd(t); a += (vP + nP) / 2 * h; b += (vS + nS) / 2 * h; fp.push(a); fs.push(b); vP = nP; vS = nS; }
  let m = 0; for (let i = 0; i < M; i++) m = Math.max(m, Math.abs(fp[i] / a - fs[i] / b)); return m; }
let LAWD = null;
function renderConv(){
  if (!LAWD) LAWD = PR1009.map(p => [p, lawDist(p)]);
  const lx0 = Math.log10(2), lx1 = Math.log10(1009), px = v => 64 + (Math.log10(v) - lx0) / (lx1 - lx0) * 376;
  const ymax = Math.max(...N.sat.map(r => r.dst), LAWD[0][1]) * 1.15, py = y => 232 - y / ymax * 190;
  let s = `<rect x="${px(2)}" y="42" width="${(px(13) - px(2)).toFixed(1)}" height="190" fill="var(--soft)"/>` + st((px(2) + px(13)) / 2, 52, 'the data, p ≤ 13', 'middle');
  for (let y = 0; y <= ymax + 1e-9; y += 0.02) s += `<line x1="64" y1="${py(y).toFixed(1)}" x2="440" y2="${py(y).toFixed(1)}" stroke="var(--grid)"/>` + st(58, py(y), y.toFixed(2), 'end');
  [2, 3, 5, 10, 30, 100, 300, 1000].forEach(v => s += st(px(v), 246, v));
  s += st(252, 268, 'prime p, log scale', 'middle');
  s += `<polyline fill="none" stroke="var(--ink)" stroke-width="1.6" points="${LAWD.map(([p, v]) => px(p).toFixed(1) + ',' + py(v).toFixed(1)).join(' ')}"/>`;
  N.sat.forEach(r => { s += `<circle cx="${px(r.p).toFixed(1)}" cy="${py(r.dst).toFixed(1)}" r="4.5" fill="var(--c-i)"/><circle cx="${px(r.p).toFixed(1)}" cy="${py(r.dpl).toFixed(1)}" r="4.5" fill="var(--c-z)"/>`; });
  s += st(440, 12, 'between the two laws, from their definitions', 'end', 'var(--ink)') + st(440, 26, 'data to Sato–Tate', 'end', 'var(--c-i)') + st(440, 40, 'data to Plancherel μₚ', 'end', 'var(--c-z)');
  $('cv').innerHTML = s;
  $('cvS').max = PR1009.length - 1;
  renderConvD();
  const a = SAT(SPR[0]), b = SAT(SPR[SPR.length - 1]), dpl = N.sat.map(r => r.dpl), last = LAWD[LAWD.length - 1];
  $('cvfacts').innerHTML = facts([
    [`At one fixed prime the angles of the Hecke eigenforms of growing level follow μₚ (Serre, 1997). The data does: its distance to μₚ stays between ${fx(Math.min(...dpl))} and ${fx(Math.max(...dpl))}, while its distance to Sato–Tate falls from ${fx(a.dst)} at p = ${a.p} to ${fx(b.dst)} at p = ${b.p}, close to the distance between the two laws (the line), which is ${fx(LAWD[0][1])} at p = 2 and ${fx(LAWD[PR1009.indexOf(13)][1])} at p = 13`, []],
    [`The factor is (p + 1)/(p − 2 + 1/p) at the cusp limits and (p + 1)/(p + 2 + 1/p) at θ = π/2: at small p the angles crowd toward the limits, and both values tend to 1. At p = ${last[0]} the two laws are ${fx(last[1])} apart; p times the distance goes from ${f2(2 * LAWD[0][1], 3)} at p = 2 to ${f2(last[0] * last[1], 3)} at p = ${last[0]}, so the laws come together like 1/p`, []],
    ['Sato–Tate the other way round, one form with p varying, is the theorem of Barnet-Lamb, Geraghty, Harris and Taylor (2011); the Flow page draws it for Δ. Neither law is in Lean here; the curves are their definitions', []],
  ]);
}
function renderConvD(){
  const p = PR1009[+$('cvS').value], F = PLd(p), px = t => 40 + t / Math.PI * 246;
  let ym = 2 / Math.PI; for (let i = 0; i <= 160; i++) ym = Math.max(ym, F(i / 160 * Math.PI)); ym *= 1.12;
  const py = v => 232 - v / ym * 180;
  let s = `<line x1="${px(0)}" y1="232" x2="${px(Math.PI)}" y2="232" stroke="var(--muted)"/>`;
  [[0, '0'], [Math.PI / 2, 'π/2'], [Math.PI, 'π']].forEach(([t, l]) => s += st(px(t), 246, l));
  [0, Math.PI].forEach(t => s += `<line x1="${px(t)}" y1="52" x2="${px(t)}" y2="232" stroke="var(--hz)" stroke-width="2"/>`);
  s += crv(STd, px, py, 'var(--muted)', true) + crv(F, px, py, 'var(--c-z)', false);
  const lo = (p + 1) / (p + 2 + 1 / p), hi = (p + 1) / (p - 2 + 1 / p), dist = LAWD[PR1009.indexOf(p)][1];
  s += st(163, 14, `factor ${lo.toFixed(4)} at π/2 … ${hi.toFixed(4)} at the limits`, 'middle') + st(163, 32, `the two laws are ${fx(dist)} apart`, 'middle');
  s += st(163, 268, 'μₚ (solid) against Sato–Tate (dashed)', 'middle');
  $('cvd').innerHTML = s;
  $('cvO').textContent = p + (SPR.includes(p) ? ', with data above' : ', definition only');
}

// ---------- the tracks in 3D: a perspective projection drawn on canvas, no library ----------
const T3 = {z: {yaw: -0.65, pitch: 0.3, spin: false}, s: {yaw: -0.5, pitch: 0.45, spin: false, f: 0}};
const cssv = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
function canvas2d(cv){ const dpr = window.devicePixelRatio || 1, w = cv.clientWidth, h = cv.clientHeight;
  if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)){ cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, w, h); g.font = '12px ' + cssv('--sans'); return [g, w, h]; }
function projector(v, w, h, sc){ const cy = Math.cos(v.yaw), sy = Math.sin(v.yaw), cp = Math.cos(v.pitch), sp = Math.sin(v.pitch), D = 4.2;
  return (x, y, z) => { const x1 = x * cy + z * sy, z1 = -x * sy + z * cy, y2 = y * cp - z1 * sp, z2 = y * sp + z1 * cp, s = D / (D - z2);
    return [w / 2 + x1 * s * sc, h / 2 - y2 * s * sc]; }; }
const poly = (g, pts) => { g.beginPath(); pts.forEach(([u, v], i) => i ? g.lineTo(u, v) : g.moveTo(u, v)); g.stroke(); };
function draw3dZ(){
  const cv = $('t3z'); if (!cv.clientWidth) return;
  const [g, w, h] = canvas2d(cv), P = projector(T3.z, w, h, Math.min(w, h) * 0.29);
  const X = x => (x - 10.75) / 9.25, Y = t => (t - 20) / 20 * 0.8 + 0.15, LZ = {z: -0.75, i: 0, w: 0.75};
  const col = {z: cssv('--c-z'), i: cssv('--c-i'), w: cssv('--c-w')}, grid = cssv('--grid'), muted = cssv('--muted');
  ['z', 'i', 'w'].forEach(f => { const F = N.flow[f], z = LZ[f], rows = F.rows, x0 = rows[0][0], x1 = rows[rows.length - 1][0];
    g.setLineDash([]); g.globalAlpha = 1; g.strokeStyle = grid; g.lineWidth = 1;
    poly(g, [[x0, 0], [x1, 0], [x1, 40], [x0, 40], [x0, 0]].map(([x, t]) => P(X(x), Y(t), z)));
    g.setLineDash([4, 4]); g.globalAlpha = 0.5;
    F.tz.concat(F.tl).forEach((gm, i) => { g.strokeStyle = i < F.tz.length ? col.z : col[f]; poly(g, [P(X(x0), Y(gm), z), P(X(x1), Y(gm), z)]); });
    g.setLineDash([]); g.globalAlpha = 0.85; g.fillStyle = col[f];
    rows.forEach(r => r[3].forEach(t => { const [u, v] = P(X(r[0]), Y(t), z); g.fillRect(u - 1.1, v - 1.1, 2.2, 2.2); }));
    g.globalAlpha = 1; const [lu, lv] = P(X(x0), Y(44), z); g.fillText(FLD[f].name, lu, lv); });
  g.fillStyle = muted;
  [2, 6, 10, 14, 18].forEach(x => { const [u, v] = P(X(x), Y(-4), 0.75); g.fillText(String(x), u - 4, v + 4); });
  const [au, av] = P(X(10), Y(-9), 0.75); g.fillText('level x', au, av + 6);
  [0, 20, 40].forEach(t => { const [u, v] = P(X(20.4), Y(t), 0.75); g.fillText(String(t), u + 2, v + 4); });
  const [hu, hv] = P(X(20.4), Y(47), 0.75); g.fillText('height', hu, hv);
}
function draw3dS(){
  const cv = $('t3s'); if (!cv.clientWidth) return;
  const [g, w, h] = canvas2d(cv), P = projector(T3.s, w, h, Math.min(w, h) * 0.38), e = 1 - 2 * T3.s.f, Rw = 0.55;
  const lp0 = Math.log(2), lp1 = Math.log(13), H = p => -0.8 + 1.6 * (Math.log(p) - lp0) / (lp1 - lp0);
  const hz = cssv('--hz'), ci = cssv('--c-i'), test = cssv('--test'), muted = cssv('--muted'), grid = cssv('--grid'), ink = cssv('--ink'), panel = cssv('--panel');
  const pt = (r, th, y) => P(Rw * r * Math.cos(th), y, Rw * r * Math.sin(th));
  const circ = (r, y) => Array.from({length: 97}, (_, i) => pt(r, i / 96 * 2 * Math.PI, y));
  g.strokeStyle = grid; g.lineWidth = 1; poly(g, [P(0, -0.95, 0), P(0, 1.0, 0)]);
  const outer = [], inner = [];
  N.sat.forEach(d => { const y = H(d.p), L = 0.5 * Math.log(d.p), ro = 1 + 0.5 * L * e, ri = 1 - 0.5 * L * e;
    g.setLineDash([3, 4]); g.globalAlpha = 0.35; g.strokeStyle = test; g.lineWidth = 1; poly(g, circ(ro, y)); poly(g, circ(ri, y));
    g.setLineDash([]); g.globalAlpha = 1; g.strokeStyle = hz; g.lineWidth = 1.5; poly(g, circ(1, y));
    g.globalAlpha = 0.3;
    [[1, ci], [-1, cssv('--c-z')]].forEach(([sg, fc]) => { g.fillStyle = fc; d.a.forEach(t => { const [u, v] = pt(1, sg * t * e, y); g.fillRect(u - 1.1, v - 1.1, 2.2, 2.2); }); });
    g.globalAlpha = 1; g.fillStyle = ink; const [lu, lv] = pt(1.3, Math.PI, y); g.fillText('p = ' + d.p, lu - 44, lv + 4);
    outer.push(pt(ro, 0, y)); inner.push(pt(ri, 0, y)); });
  g.strokeStyle = test; g.lineWidth = 2; poly(g, outer); poly(g, inner);
  outer.forEach(([u, v]) => { g.fillStyle = test; g.beginPath(); g.arc(u, v, 4, 0, 2 * Math.PI); g.fill(); });
  inner.forEach(([u, v]) => { g.fillStyle = panel; g.strokeStyle = test; g.lineWidth = 1.5; g.beginPath(); g.arc(u, v, 3.5, 0, 2 * Math.PI); g.fill(); g.stroke(); });
  g.fillStyle = muted; const [au, av] = P(0, 1.08, 0); g.fillText('ln p', au + 4, av);
  $('t3scap').textContent = T3.s.f === 0 ? 'drag to turn' : T3.s.f === 1 ? 'flipped: the cones have traded places, every ring has turned' : 'flipping…';
}
function drag3d(id, key, draw){ const cv = $(id); let on = false, lx = 0, ly = 0;
  cv.addEventListener('pointerdown', e => { on = true; lx = e.clientX; ly = e.clientY; cv.setPointerCapture(e.pointerId); cv.style.cursor = 'grabbing'; });
  cv.addEventListener('pointermove', e => { if (!on) return; const v = T3[key]; v.yaw += (e.clientX - lx) * 0.01; v.pitch = Math.max(-1.4, Math.min(1.4, v.pitch + (e.clientY - ly) * 0.01)); lx = e.clientX; ly = e.clientY; draw(); });
  const up = () => { on = false; cv.style.cursor = 'grab'; }; cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up); }
let T3RAF = 0, T3F = 0;
function t3spin(){ cancelAnimationFrame(T3RAF); const step = () => { if (T3.z.spin){ T3.z.yaw += 0.006; draw3dZ(); } if (T3.s.spin){ T3.s.yaw += 0.006; draw3dS(); }
  if (T3.z.spin || T3.s.spin) T3RAF = requestAnimationFrame(step); }; if (T3.z.spin || T3.s.spin) T3RAF = requestAnimationFrame(step); }
function render3d(){
  drag3d('t3z', 'z', draw3dZ); drag3d('t3s', 's', draw3dS);
  [['t3zspin', 'z'], ['t3sspin', 's']].forEach(([id, k]) => $(id).addEventListener('click', () => { T3[k].spin = !T3[k].spin; $(id).classList.toggle('on', T3[k].spin); t3spin(); }));
  $('t3sflip').addEventListener('click', () => { cancelAnimationFrame(T3F); const from = T3.s.f > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now();
    const step = now => { const u = Math.min(1, (now - t0) / 1800); T3.s.f = u >= 1 ? to : from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * u)); draw3dS(); if (u < 1) T3F = requestAnimationFrame(step); };
    T3F = requestAnimationFrame(step); });
  const redraw = () => { draw3dZ(); draw3dS(); };
  window.addEventListener('resize', redraw); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', redraw);
  $('t3facts').innerHTML = facts([
    [`Left: the photon-free ground state's transform zeros at every level, the data of the flow picture (<span class="mono">${esc(N.flow.i.rec)}</span> for ζ and ℚ(i), <span class="mono">${esc(N.flow.w.rec)}</span> for ℚ(√−3)); the layers are spaced for legibility. Turned side on, each field's dots come down onto its dashed zeros and stay; the ζ layer stops at level 4, where that receipt stops.`, []],
    [`Right: the cusp angles at p ≤ 13 from <span class="mono">${esc(N.satrec)}</span>, each ring at height ln p on |α| = 1; the photon pairs from their definition, |α| = p<sup>±1/2</sup>. With the radius drawn as 1 + ½ ln |α| the photon tracks are straight in ln p: √p traces a cone opening outward, 1/√p one closing inward (dashed circles). The flip α ↦ α<sup>1−2t</sup> turns every ring and passes the cones through the cylinder.`, []],
  ]);
  redraw();
}

// ---------- the swap on every rung D (photon pair p^(±m/2) from eis_dirichlet; Δ and ΔE₄ from their definitions) ----------
const RUNGS = [[2, 'ℤ²'], [4, 'Brandt'], [8, 'E8'], [16, 'D16⁺'], [24, 'Leech, Δ'], [32, 'ΔE₄']];
let SWD = 4, SWP = 2, SWF = 0, SWRAF = 0, CUSPF = null;
function cuspForms(){ if (CUSPF) return CUSPF; const NT6 = 600, T = [0n, 1n], s1 = [0n];
  for (let m = 1; m <= NT6; m++){ let v = 0n; for (let k = 1; k <= m; k++) if (m % k === 0) v += BigInt(k); s1.push(v); }
  for (let n = 2; n <= NT6; n++){ let acc = 0n; for (let m = 1; m < n; m++) acc += s1[m] * T[n - m]; T.push(-24n * acc / BigInt(n - 1)); }
  const E4 = [1n]; for (let m = 1; m <= NT6; m++){ let v = 0n; for (let k = 1; k <= m; k++) if (m % k === 0) v += BigInt(k) ** 3n; E4.push(240n * v); }
  const DE4 = [0n]; for (let n = 1; n <= NT6; n++){ let v = 0n; for (let m = 0; m < n; m++) v += E4[m] * T[n - m]; DE4.push(v); }
  const ps = []; for (let n = 2; n <= NT6; n++) if (isPrime(n)) ps.push(n);
  const rows = (A, k) => ps.map(p => { const c = Number(A[p]) / (2 * Math.pow(p, (k - 1) / 2)); return [p, c, Math.acos(Math.max(-1, Math.min(1, c)))]; });
  CUSPF = {24: {name: 'Δ', k: 12, rows: rows(T, 12)}, 32: {name: 'ΔE₄', k: 16, rows: rows(DE4, 16)}, T, DE4, E4,
    ok: T[2] === -24n && T[3] === 252n && T[5] === 4830n && DE4[2] === 216n && DE4[3] === -3348n};
  return CUSPF; }
const supx = v => String(v).replace('-', '−');
function swSeg(){
  $('swd').innerHTML = RUNGS.map(([D, n]) => `<button data-d="${D}" class="${D === SWD ? 'on' : ''}">D = ${D}</button>`).join('');
  $('swp').innerHTML = SPR.map(p => `<button data-p="${p}" class="${p === SWP ? 'on' : ''}">p = ${p}</button>`).join(''); }
function renderSwap(){
  const C = cuspForms(), e = 1 - 2 * SWF, D = SWD, m = D / 2 - 1, p = SWP;
  // the wedge: log_p |α| of the photon's pair against D
  const px = d => 64 + (d - 2) / 30 * 376, py = y => 150 - y / 8 * 118;
  let s = '';
  for (let y = -8; y <= 8; y += 2) s += `<line x1="64" y1="${py(y)}" x2="440" y2="${py(y)}" stroke="var(--grid)"/>` + st(58, py(y), (y > 0 ? '+' : '') + supx(y), 'end');
  s += st(58, 14, 'logₚ |α|', 'end');
  s += `<path d="M${px(2)} ${py(0)} L${px(32)} ${py(7.5 * e)} L${px(32)} ${py(-7.5 * e)} Z" fill="var(--test)" opacity="0.08"/>`;
  s += `<line x1="${px(2)}" y1="${py(0)}" x2="${px(32)}" y2="${py(7.5 * e)}" stroke="var(--test)" stroke-width="2"/>`;
  s += `<line x1="${px(2)}" y1="${py(0)}" x2="${px(32)}" y2="${py(-7.5 * e)}" stroke="var(--test)" stroke-width="2" stroke-dasharray="5 4"/>`;
  s += `<line x1="${px(2)}" y1="${py(0)}" x2="${px(32)}" y2="${py(0)}" stroke="var(--hz)" stroke-width="2"/>`;
  s += st(px(12), py(2.5 * e) + (e >= 0 ? -14 : 14), 'photon p^(+m/2)', 'middle', 'var(--test)') + st(px(12), py(-2.5 * e) + (e >= 0 ? 14 : -14), 'photon p^(−m/2)', 'middle', 'var(--test)');
  s += st(px(21), py(0) - 10, 'cusp forms: |α| = 1 on every rung', 'middle', 'var(--hz)');
  [[4, 'Brandt (data)', -12, 'start'], [24, 'Δ', 14, 'middle'], [32, 'ΔE₄', 14, 'end']].forEach(([d, l, dy, an]) => s += `<circle cx="${px(d)}" cy="${py(0)}" r="5" fill="var(--hz)"/>` + st(px(d) + (an === 'start' ? 6 : 0), py(0) + dy, l, an, 'var(--hz)'));
  s += `<line x1="${px(D)}" y1="${py(8)}" x2="${px(D)}" y2="${py(-8)}" stroke="var(--ink)" stroke-dasharray="3 3"/>`;
  s += `<circle cx="${px(D)}" cy="${py(m / 2 * e)}" r="5" fill="var(--test)"/><circle cx="${px(D)}" cy="${py(-m / 2 * e)}" r="4.5" fill="var(--panel)" stroke="var(--test)" stroke-width="2"/>`;
  RUNGS.forEach(([d, n], i) => s += st(px(d), 280, d, 'middle') + st(px(d), i % 2 ? 310 : 296, n, d === 32 ? 'end' : 'middle', 'var(--muted)'));
  s += st(440, 266, 'rung D', 'end');
  $('swz').innerHTML = s;
  // the circle at rung D and prime p
  const cx = 150, cy = 136, U = 68, L = 0.5 * m * Math.log(p), rad = la => L > 0 ? U * Math.pow(1.75, la / L) : U;
  let c = `<line x1="14" y1="${cy}" x2="286" y2="${cy}" stroke="var(--grid)"/><line x1="${cx}" y1="14" x2="${cx}" y2="258" stroke="var(--grid)"/>`;
  c += `<circle cx="${cx}" cy="${cy}" r="${U}" fill="none" stroke="var(--hz)" stroke-width="2"/>`;
  let what;
  const dots = (angs, rr, hi) => [[1, 'var(--c-i)'], [-1, 'var(--c-z)']].map(([sg, fc]) => `<path d="${angs.map(t => { const x = cx + U * Math.cos(sg * t * e), y = cy - U * Math.sin(sg * t * e); return `M${(x - rr).toFixed(1)} ${y.toFixed(1)}a${rr} ${rr} 0 1 0 ${2 * rr} 0a${rr} ${rr} 0 1 0 ${-2 * rr} 0`; }).join('')}" fill="${fc}" opacity="${hi ? 0.95 : 0.35}"/>`).join('');
  if (D === 4){ const d = SAT(p); c += dots(d.a, 2.1, false); what = `${d.n} Brandt cusp pairs at p = ${p} (data)`; }
  else if (C[D]){ const f = C[D]; c += dots(f.rows.map(r => r[2]), 2.6, false); const r = f.rows.find(r => r[0] === p); if (r) c += dots([r[2]], 5, true); what = `${f.name}: one pair per prime below 600; p = ${p} large`; }
  else what = 'no level-one cusp form on this rung: photon only';
  const po = rad(L * e), pi = rad(-L * e);
  c += `<circle cx="${(cx + po).toFixed(1)}" cy="${cy}" r="5" fill="var(--test)"/><circle cx="${(cx + pi).toFixed(1)}" cy="${cy}" r="4.5" fill="var(--panel)" stroke="var(--test)" stroke-width="2"/>`;
  const big = v => v >= 1e4 || v < 1e-3 ? v.toExponential(2) : v.toPrecision(4);
  c += st(cx, 14, m === 0 ? `D = 2: m = 0, the pair is 1, 1, on the circle` : `p^(±${f2(m / 2, 1)}) = ${big(Math.pow(p, m / 2))}, ${big(Math.pow(p, -m / 2))}`, 'middle', 'var(--test)');
  c += st(cx, 272, what, 'middle', D === 4 || C[D] ? 'var(--c-i)' : 'var(--muted)');
  c += st(cx, 290, `radius drawn as 1.75^(logₚ|α| / (m/2)), for legibility`, 'middle', 'var(--muted)');
  $('swc').innerHTML = c;
  $('swcap').textContent = SWF === 0 ? '' : SWF === 1 ? 'flipped: the photon’s two numbers have traded places, each cusp pair with its conjugate' : 'flipping…';
}
function renderSwapHist(){
  const C = cuspForms(), D = SWD, f = C[D] || C[24], nb = 12, dt = Math.PI / nb, h = new Array(nb).fill(0), angs = f.rows.map(r => r[2]).sort((a, b) => a - b), n = angs.length;
  angs.forEach(t => h[Math.min(nb - 1, Math.floor(t / dt))]++);
  const ST = t => 2 / Math.PI * Math.sin(t) ** 2, Fst = t => (t - Math.sin(2 * t) / 2) / Math.PI;
  let ks = 0; angs.forEach((t, i) => ks = Math.max(ks, Math.abs(Fst(t) - (i + 1) / n), Math.abs(Fst(t) - i / n)));
  const mx = Math.max(...f.rows.map(r => Math.abs(r[1])));
  const dens = h.map(c => c / (n * dt)), ym = Math.max(...dens, 2 / Math.PI) * 1.2, px = t => 60 + t / Math.PI * 400, py = v => 200 - v / ym * 170;
  let s = `<line x1="${px(0)}" y1="200" x2="${px(Math.PI)}" y2="200" stroke="var(--muted)"/>`;
  dens.forEach((v, i) => s += `<rect x="${(px(i * dt) + 1).toFixed(1)}" y="${py(v).toFixed(1)}" width="${(px(dt) - px(0) - 2).toFixed(1)}" height="${(200 - py(v)).toFixed(1)}" fill="var(--hz)" opacity="0.4"/>`);
  s += crv(ST, px, py, 'var(--muted)', true);
  [[0, '0'], [Math.PI / 2, 'π/2'], [Math.PI, 'π']].forEach(([t, l]) => s += st(px(t), 214, l));
  s += st(px(Math.PI / 2), 232, 'Satake angle θ', 'middle');
  const note = C[D] ? null : D === 4 ? ['rung 4: its Brandt angles', 'are the histograms above'] : [`rung ${D}: no level-one`, 'cusp form'];
  const lines = [[`${f.name}, weight ${f.k}, ${n} primes`, 'var(--hz)'], ['below 600: one form, many primes', 'var(--muted)']]
    .concat(note ? [[note[0], 'var(--muted)'], [note[1] + '; shown: Δ', 'var(--muted)']] : [])
    .concat([[`to Sato–Tate: ${fx(ks)}`, 'var(--ink)'], [`max |a(p)|/2p^((k−1)/2): ${mx.toFixed(4)}`, 'var(--ink)'], ['inside the cusp limit 1', 'var(--muted)'], ['Sato–Tate dashed', 'var(--muted)']]);
  lines.forEach(([t, c], i) => s += st(482, 30 + 20 * i, t, 'start', c));
  $('swh').innerHTML = s;
  $('swfacts').innerHTML = facts([
    ['The photon part of a rank-D theta series is ζ(w)ζ(w − m), m = D/2 − 1: its prime p has eigenvalue σₘ(p) = 1 + pᵐ and normalised Satake pair p<sup>±m/2</sup>. The flip trades the two across a gap of m powers of p: the Flow page’s horizon gap r₊ − r₋ = D/2 − 1, mirrored at the corner D/4', ['RH.FoldOrbits.eis_dirichlet', 'RH.FoldOrbits.re_rungRefl', 'RH.FoldOrbits.rungRefl_fixed_iff']],
    ['At D = 2 the gap is 0: the rung model ζ(w)ζ(w) puts both photon numbers at 1, on the circle, and the flip fixes them (the horizons merge). The ℤ² lattice itself has theta series ζ · L(·, χ₋₄), the ℚ(i) route’s zeta, whose pair (1, χ₋₄(p)) is on the circle too', []],
    ['A cusp form’s pair stays on |α| = 1 on every rung (Deligne’s theorem, classical; at p = 2 on the certified Brandt levels it is in Lean). At level one the first cusp form is Δ at D = 24, then ΔE₄ at D = 32; below 24 a level-one theta series is photon only. The Brandt forms of the data are weight 2 at prime level: D = 4', ['RH.BrandtSites.brandtCert_site_sq_le_four']],
    [`Δ and ΔE₄ here come from their definitions: τ(n) by the exact recursion (n − 1)τ(n) = −24 Σ σ₁(m) τ(n − m), and ΔE₄ = Δ · E₄, in integer arithmetic as on the Flow page; τ(2) = −24, τ(3) = 252, τ(5) = 4830 and ΔE₄’s 216, −3348 check ${C.ok ? 'out' : 'FAILED'}. Their angles are one form over many primes, the Sato–Tate direction; the Brandt histograms above are many forms at one prime, the Plancherel direction`, []],
  ]);
}

// ---------- shells and harmonics: each rung's theta series from its definition, checked against the sealed values ----------
const SHR = [[2, 'ℤ²'], [4, 'ℤ⁴'], [8, 'E8'], [16, 'E8 ⊕ E8'], [24, 'Leech'], [32, 'E8⁴']];
const SHINFO = {2: {m: 0, cE: '4', form: 'r(n) = 4 Σ χ₋₄(d) over d | n'}, 4: {m: 1, cE: '8', form: 'r(n) = 8 Σ d over d | n, 4 ∤ d'},
  8: {m: 3, cE: '240', form: 'r(n) = 240 σ₃(n)'}, 16: {m: 7, cE: '480', form: 'r(n) = 480 σ₇(n)'},
  24: {m: 11, cE: '65520/691', form: 'r(n) = (65520/691)(σ₁₁(n) − τ(n))'}, 32: {m: 15, cE: '16320/3617', form: 'r(n) = (16320 σ₁₅(n) + 3456000 a(n))/3617, a = ΔE₄'}};
let SHD = 24, SHCACHE = {}, SHCHECK = null;
const sigB = (k, n) => { let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d) ** BigInt(k); return s; };
function shells(D, NS){ const key = D + ':' + NS; if (SHCACHE[key]) return SHCACHE[key]; const C = cuspForms(), out = [];
  for (let n = 1; n <= NS; n++){ let r, ph, cu = 0;
    if (D === 2){ let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d % 2 ? (d % 4 === 1 ? 1 : -1) : 0); r = 4n * s; ph = Number(r); }
    else if (D === 4){ let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0 && d % 4) s += BigInt(d); r = 8n * s; ph = Number(r); }
    else if (D === 8){ r = 240n * sigB(3, n); ph = Number(r); }
    else if (D === 16){ r = 480n * sigB(7, n); ph = Number(r); }
    else if (D === 24){ const s = sigB(11, n), num = 65520n * (s - C.T[n]); r = num % 691n ? null : num / 691n; ph = 65520 * Number(s) / 691; cu = -65520 * Number(C.T[n]) / 691; }
    else { const s = sigB(15, n), num = 16320n * s + 3456000n * C.DE4[n]; r = num % 3617n ? null : num / 3617n; ph = 16320 * Number(s) / 3617; cu = 3456000 * Number(C.DE4[n]) / 3617; }
    out.push({n, r, ph, cu}); }
  return SHCACHE[key] = out; }
function shellChecks(){ if (SHCHECK) return SHCHECK; const C = cuspForms(), res = [];
  const L = shells(24, 40), ok1 = N.leechL.slice(1).every((v, i) => L[i].r !== null && L[i].r === BigInt(v));
  res.push([`Leech shells 1–${N.leechL.length - 1} equal the sealed leech_values`, ok1]);
  res.push([`τ(1)–τ(${N.tauL.length - 1}) equal the sealed tau_values`, N.tauL.slice(1).every((v, i) => C.T[i + 1] === BigInt(v))]);
  const E8 = shells(8, 3); res.push(['E8 shells 1–3 are 240, 2160, 6720 (e8_shells)', E8[0].r === 240n && E8[1].r === 2160n && E8[2].r === 6720n]);
  const conv = (A, B, n) => { let v = 0n; for (let a = 0; a <= n; a++) v += A[a] * B[n - a]; return v; };
  const E42 = [], E44 = []; for (let n = 0; n <= 40; n++) E42.push(conv(C.E4, C.E4, n)); for (let n = 0; n <= 40; n++) E44.push(conv(E42, E42, n));
  const D16 = shells(16, 40), D32 = shells(32, 40);
  res.push(['E₄² has coefficients 480 σ₇(n) to n = 40 (sigma7_convolution)', D16.every((s, i) => E42[i + 1] === s.r)]);
  res.push(['E₄⁴ (the E8⁴ theta series) has the coefficients of E₁₆ + (3456000/3617) ΔE₄ to n = 40, all integers (E4_pow_four_decomp)', D32.every((s, i) => s.r !== null && E44[i + 1] === s.r)]);
  res.push(['Leech shells are integers to n = 40', L.every(s => s.r !== null)]);
  return SHCHECK = res; }
function shSeg(){ $('shd').innerHTML = SHR.map(([D, n]) => `<button data-d="${D}" class="${D === SHD ? 'on' : ''}">D = ${D}: ${n}</button>`).join(''); }
function renderShells(){
  const D = SHD, I = SHINFO[D], S = shells(D, 40), m = I.m, cuspy = D >= 24, C = cuspForms();
  const lr = S.map(s => s.r === null || s.r === 0n ? null : Math.log10(Number(s.r))), top = Math.ceil(Math.max(...lr.filter(v => v !== null)));
  const px = n => 70 + (n - 0.5) / 40 * 590, py = v => 214 - v / Math.max(top, 1) * 180;
  let s = '';
  for (let v = 0; v <= top; v += Math.max(1, Math.ceil(top / 6))) s += `<line x1="70" y1="${py(v)}" x2="660" y2="${py(v)}" stroke="var(--grid)"/>` + st(64, py(v), '10' + sup(v), 'end');
  S.forEach((x, i) => { const v = lr[i], X = px(x.n);
    if (v === null) s += `<path d="M${X - 4} ${py(0) - 4}l8 8m0 -8l-8 8" stroke="var(--test)" stroke-width="1.6"/>`;
    else s += `<rect x="${(X - 5).toFixed(1)}" y="${py(v).toFixed(1)}" width="10" height="${(py(0) - py(v)).toFixed(1)}" fill="var(--c-i)" opacity="0.55"/>`; });
  s += `<polyline fill="none" stroke="var(--c-z)" stroke-width="2" points="${S.map(x => px(x.n).toFixed(1) + ',' + py(Math.log10(Math.max(x.ph, 1e-9))).toFixed(1)).join(' ')}"/>`;
  [1, 10, 20, 30, 40].forEach(n => s += st(px(n), 228, n));
  s += st(365, 244, 'shell n', 'middle') + st(660, 12, `${SHR.find(r => r[0] === D)[1]}: ${I.form}`, 'end', 'var(--ink)') +
    st(660, 30, 'bars: vectors on the shell · line: the photon part alone' + (S.some(x => x.r === 0n) ? ' · ×: an empty shell' : ''), 'end', 'var(--muted)');
  $('shz').innerHTML = s;
  // the ripple: cusp part over photon part, n ≤ 100
  let t = '';
  if (!cuspy){ t = st(340, 110, `rung ${D}: the theta series is photon only, so there is no cusp ripple; the shells are the harmonic alone`, 'middle', 'var(--muted)'); }
  else { const R = shells(D, 100), refc = D === 24 ? 1 : 3456000 / 16320, lo = -16, hi = 3, qx = n => 70 + (n - 1) / 99 * 590, qy = v => 200 - (v - lo) / (hi - lo) * 176;
    for (let v = lo; v <= hi; v += 3) t += `<line x1="70" y1="${qy(v)}" x2="660" y2="${qy(v)}" stroke="var(--grid)"/>` + st(64, qy(v), '10' + sup(v), 'end');
    t += `<polyline fill="none" stroke="var(--muted)" stroke-dasharray="4 4" points="${Array.from({length: 100}, (_, i) => { const n = i + 1; return qx(n).toFixed(1) + ',' + qy(Math.log10(refc * 2 * Math.pow(n, -m / 2))).toFixed(1); }).join(' ')}"/>`;
    R.forEach(x => { if (!x.cu) return; const v = Math.log10(Math.abs(x.cu / x.ph)), pr = isPrime(x.n);
      t += `<circle cx="${qx(x.n).toFixed(1)}" cy="${qy(v).toFixed(1)}" r="${pr ? 3.6 : 2}" fill="${x.cu > 0 ? 'var(--c-i)' : 'var(--c-z)'}" opacity="${pr ? 0.95 : 0.45}"/>`; });
    [1, 25, 50, 75, 100].forEach(n => t += st(qx(n), 214, n));
    t += st(660, 12, `|cusp part / photon part| on a log scale; amber +, blue −; primes large`, 'end', 'var(--ink)') +
      st(660, 30, `dashed: ${refc === 1 ? '' : f2(refc, 1) + ' · '}2 n^(−${m / 2}), the bound at primes (Deligne)`, 'end', 'var(--muted)');
  }
  $('shr').innerHTML = t;
  const rows = S.slice(0, 10).map(x => { const pr = isPrime(x.n) && cuspy ? C[D].rows.find(r => r[0] === x.n) : null;
    return `<tr><td class="mono">${x.n}</td><td class="mono">${x.r === null ? '—' : x.r.toLocaleString('en-US')}</td><td class="mono">${x.ph.toPrecision(7)}</td><td class="mono">${cuspy ? x.cu.toPrecision(7) : '0'}</td><td class="mono">${pr ? pr[2].toFixed(4) : ''}</td></tr>`; }).join('');
  $('shtab').innerHTML = `<tr><th>shell n</th><th>vectors r(n)</th><th>photon part ${I.cE} σ<sub>${m}</sub>(n)</th><th>cusp part</th><th>θ<sub>n</sub> at a prime</th></tr>` + rows;
  const refs = {2: [], 4: [], 8: ['RH.DLadder.thetaE8MF_eq_E4', 'Thermo47.e8_shells', 'RH.DLadder.ZE8_eq_zeta'], 16: ['RH.CascadeBridge.D16Rung.rPair_eq', 'RH.CascadeBridge.D16Rung.ZPair_eq_zeta', 'RH.Doubling.sigma7_convolution'],
    24: ['RH.LadderRing.leechForm_apply', 'RH.LadderRing.leech_values', 'RH.LadderRing.tau_values', 'Thermo47.leech_shells'], 32: ['RH.Doubling.E4_pow_four_decomp', 'RH.Doubling.E16_coeff_one']}[D];
  const say = {2: 'ℤ²’s theta series has weight 1; its Dirichlet series is 4 ζ(s) L(s, χ₋₄), the ℚ(i) route’s zeta, so its harmonic at p is the pair (1, χ₋₄(p)): an inert prime gives an empty shell (Jacobi, classical)',
    4: 'ℤ⁴’s theta series has weight 2: r(n) = 8 Σ d over the divisors of n not divisible by 4 (Jacobi’s four-square theorem, classical); a photon of weight 2, as for the Brandt modules',
    8: 'E8’s theta series is E₄: r(n) = 240 σ₃(n), photon only, and its spectrum is 240 · 2<sup>−s</sup> ζ(s) ζ(s − 3)',
    16: 'E8 ⊕ E8 (and D16⁺) has theta series E₈ = E₄²: r(n) = 480 σ₇(n), photon only, spectrum 480 · 2<sup>−s</sup> ζ(s) ζ(s − 7)',
    24: 'Leech: Θ = Θ<sub>E8</sub>³ − 720Δ = E₁₂ − (65520/691)Δ. Its shell 1 is empty, with no roots, because the cusp part cancels the photon there exactly: σ₁₁(1) = τ(1) = 1. At a prime, r(p) = (65520/691)(1 + p¹¹ − 2p<sup>11/2</sup> cos θ<sub>p</sub>)',
    32: 'E8⁴: Θ = E₄⁴ = E₁₆ + (3456000/3617) ΔE₄. At shell 1 the cusp part is most of it: of the 960 roots, 16320/3617 ≈ 4.5 are photon and 955.5 are cusp'}[D];
  $('shfacts').innerHTML = facts([[say, refs], ['Checked in this page against the sealed statements: ' + shellChecks().map(([t, ok]) => `${t} ${ok ? '✓' : '✗'}`).join('; '), []]]);
}

// ---------- ζ's values: Bernoulli numbers exactly, and the 691 / 3617 congruences ----------
const bgcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const bred = ([n, d]) => { if (d < 0n){ n = -n; d = -d; } const g = bgcd(n, d) || 1n; return [n / g, d / g]; };
const bfrac = ([n, d]) => d === 1n ? n.toString().replace('-', '−') : `${n.toString().replace('-', '−')}/${d}`;
function bernoulli(nmax){ const B = [[1n, 1n]];
  const binom = (n, k) => { let r = 1n; for (let i = 0n; i < BigInt(k); i++) r = r * (BigInt(n) - i) / (i + 1n); return r; };
  for (let n = 1; n <= nmax; n++){ let num = 0n, den = 1n;
    for (let j = 0; j < n; j++){ const c = binom(n + 1, j), [a, b] = B[j]; [num, den] = bred([num * b + c * a * den, den * b]); }
    B.push(bred([-num, den * BigInt(n + 1)])); }
  return B; }
function sigArr(k, N){ const a = new Array(N + 1).fill(0n); for (let d = 1; d <= N; d++){ const pw = BigInt(d) ** BigInt(k); for (let m = d; m <= N; m += d) a[m] += pw; } return a; }
function renderZeta(){
  const B = bernoulli(16), ok = bfrac(B[12]) === '−691/2730' && bfrac(B[16]) === '−3617/510' && bfrac(B[2]) === '1/6';
  const lat = {2: 'E₂ (weight 2): the photon of the Brandt rung; 12 = −1/ζ(−1)', 4: 'E8', 6: '—', 8: 'E8 ⊕ E8, D16⁺', 10: '—', 12: 'Leech (and the 23 other Niemeier lattices); Δ', 14: '—', 16: 'E8⁴, BW32 and more than a billion others; ΔE₄'};
  const refs = {4: ['RH.DLadder.thetaE8MF_eq_E4'], 8: ['RH.Doubling.qExpansion_E8_eq'], 12: ['Thermo47.leech_shells'], 16: ['RH.Doubling.E16_coeff_one']};
  $('zvtab').innerHTML = '<tr><th>weight k</th><th>rung D = 2k</th><th>ζ(1 − k) = −Bₖ/k</th><th>photon constant 2/ζ(1 − k)</th><th>lattice or form</th><th>in Lean</th></tr>' +
    [2, 4, 6, 8, 10, 12, 14, 16].map(k => { const z = bred([-B[k][0], B[k][1] * BigInt(k)]), c = bred([2n * z[1], z[0]]), well = k % 4 === 0;
      return `<tr style="${well || k === 2 ? '' : 'opacity:.5'}"><td class="mono">${k}</td><td class="mono">${2 * k}</td><td class="mono">${bfrac(z)}</td><td class="mono">${bfrac(c)}</td><td>${lat[k]}</td><td>${(refs[k] || []).map(ref).join('<br>')}</td></tr>`; }).join('');
  // the congruences at every n ≤ 600
  const C = cuspForms(), NC = 600, s11 = sigArr(11, NC), s15 = sigArr(15, NC);
  const rows = [['τ(n) ≡ σ₁₁(n) mod 691', n => (C.T[n] - s11[n]) % 691n === 0n, 'var(--hz)'], ['ΔE₄: a(n) ≡ σ₁₅(n) mod 3617', n => (C.DE4[n] - s15[n]) % 3617n === 0n, 'var(--hz)'],
    ['for contrast: τ(n) ≡ σ₁₁(n) mod 683', n => (C.T[n] - s11[n]) % 683n === 0n, 'var(--muted)']];
  const px = n => 210 + (n - 1) / NC * 460;
  let s = ''; const hits = [];
  rows.forEach(([l, f, col], i) => { const y = 24 + i * 44; let h = 0;
    s += st(200, y + 8, l, 'end', 'var(--ink)');
    for (let n = 1; n <= NC; n++){ const yes = f(n); if (yes) h++; s += `<rect x="${px(n).toFixed(2)}" y="${y}" width="${(460 / NC + 0.2).toFixed(2)}" height="16" fill="${yes ? col : 'var(--test)'}" opacity="${yes ? 0.85 : 0.5}"/>`; }
    hits.push(h); s += st(670, y + 28, `${h} of ${NC}`, 'end', 'var(--muted)'); });
  [1, 200, 400, 600].forEach(n => s += st(px(n), 160, 'n = ' + n, n === 600 ? 'end' : 'middle', 'var(--muted)'));
  $('zcong').innerHTML = s;
  const ex = n => `n = ${n}: τ − σ₁₁ = ${(C.T[n] - s11[n]).toString().replace('-', '−')} = ${((C.T[n] - s11[n]) / 691n).toString().replace('-', '−')} × 691`;
  $('zfacts').innerHTML = facts([
    [`Bernoulli numbers exactly by their recursion: B₁₂ = −691/2730 and B₁₆ = −3617/510 ${ok ? '✓' : '✗'}. The photon constants 240, 480 and 16320/3617 and Leech’s 65520/691 are sealed through the statements on their rows`, []],
    [`Ramanujan’s congruence (classical): ${hits[0]} of ${NC} shells satisfy it here; for example ${ex(2)}, ${ex(3)}. Since 65520 has no factor 691, it is exactly what makes every Leech shell (65520/691)(σ₁₁(n) − τ(n)) a whole number; the sealed leech_shells has n = 1 … 4`, ['Thermo47.leech_shells', 'RH.LadderRing.leech_values']],
    [`At weight 16, ${hits[1]} of ${NC}: ΔE₄’s coefficients agree with σ₁₅(n) mod 3617, the numerator of ζ(−15), so E8⁴’s shells E₁₆ + (3456000/3617) ΔE₄ are whole (3456000 ≡ −16320 mod 3617)`, ['RH.Doubling.E4_pow_four_decomp', 'RH.Doubling.E16_coeff_one']],
    [`The contrast row: a nearby prime, 683, divides τ(n) − σ₁₁(n) at only ${hits[2]} of ${NC}; 691 is not an accident. Checked from the definitions at every n ≤ ${NC}, not proved here. These are ζ’s values at negative integers; RH is about its zeros in the strip, which ride on each rung’s two lines Re w = ½ and m + ½`, []],
  ]);
}

// ---------- mod 12: the two cycles together (residues, splitting and Eichler's dimension from their definitions) ----------
const MN = [100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000];
let PRIMES1M = null;
function primesTo(n){ const s = new Uint8Array(n + 1), out = []; for (let i = 2; i <= n; i++){ if (s[i]) continue; out.push(i); for (let j = i * i; j <= n; j += i) s[j] = 1; } return out; }
const sideI = r => r % 4 === 1 ? 'split' : r % 4 === 3 ? 'inert' : r === 2 ? 'ramified' : '—';
const sideW = r => r % 3 === 1 ? 'split' : r % 3 === 2 ? 'inert' : r === 3 ? 'ramified' : '—';
const MCORR = {1: '0', 5: '⅔', 7: '½', 11: '7/6'};
const mcol = () => ({1: cssv('--hz'), 5: cssv('--c-i'), 7: cssv('--c-w'), 11: cssv('--test'), 2: cssv('--orb'), 3: cssv('--orb')});
function renderMod(){
  if (!PRIMES1M) PRIMES1M = primesTo(1000000);
  const NN = MN[+$('mS').value], ps = PRIMES1M.filter(p => p <= NN), cnt = new Array(12).fill(0);
  ps.forEach(p => cnt[p % 12]++);
  $('mO').textContent = `${NN.toLocaleString('en-US')} (${ps.length.toLocaleString('en-US')} primes)`;
  const col = mcol(), cv = $('mclock');
  if (cv.clientWidth){ const [g, w, h] = canvas2d(cv), cx = w / 2, cy = h / 2, R = Math.min(w, h) / 2 - 28, ang = r => -Math.PI / 2 + 2 * Math.PI * r / 12;
    g.strokeStyle = cssv('--grid'); g.lineWidth = 1;
    for (let r = 0; r < 12; r++){ g.beginPath(); g.moveTo(cx, cy); g.lineTo(cx + R * Math.cos(ang(r)), cy + R * Math.sin(ang(r))); g.stroke(); }
    g.beginPath(); g.arc(cx, cy, R, 0, 2 * Math.PI); g.stroke();
    if (NN <= 1000){ g.globalAlpha = 0.6; g.beginPath(); for (let n = 1; n <= NN; n++){ const rr = R * Math.sqrt(n / NN), a = ang(n % 12); n === 1 ? g.moveTo(cx + rr * Math.cos(a), cy + rr * Math.sin(a)) : g.lineTo(cx + rr * Math.cos(a), cy + rr * Math.sin(a)); } g.stroke(); g.globalAlpha = 1; }
    const sz = NN <= 1000 ? 4 : NN <= 30000 ? 2 : 1.2;
    g.globalAlpha = NN <= 30000 ? 0.95 : 0.4;
    ps.forEach(p => { const r = p % 12, rr = R * Math.sqrt(p / NN), a = ang(r); g.fillStyle = col[r]; g.fillRect(cx + rr * Math.cos(a) - sz / 2, cy + rr * Math.sin(a) - sz / 2, sz, sz); });
    g.globalAlpha = 1; g.textAlign = 'center'; g.textBaseline = 'middle';
    for (let r = 0; r < 12; r++){ const a = ang(r); g.fillStyle = col[r] || cssv('--muted'); g.fillText(String(r), cx + (R + 15) * Math.cos(a), cy + (R + 15) * Math.sin(a)); }
    g.textAlign = 'start'; g.textBaseline = 'alphabetic'; }
  const mx = Math.max(cnt[1], cnt[5], cnt[7], cnt[11]);
  let s = st(196, 12, 'ℚ(√−3) (order 3) reads p mod 3', 'middle', 'var(--c-w)');
  [0, 1, 2].forEach(b => s += st(76 + 80 * b + 40, 32, '≡ ' + b, 'middle'));
  s += `<text transform="translate(14 182) rotate(-90)" text-anchor="middle" font-size="12" fill="var(--c-i)" font-family="var(--sans)">ℚ(i) (order 2) reads p mod 4</text>`;
  [0, 1, 2, 3].forEach(a => { s += st(68, 46 + 68 * a + 34, '≡ ' + a, 'end');
    [0, 1, 2].forEach(b => { let r = 0; while (!(r % 4 === a && r % 3 === b)) r++;
      const x = 76 + 80 * b, y = 46 + 68 * a, has = cnt[r] > 0, fill = has ? (MCORR[r] ? col[r] : col[2]) : cssv('--soft');
      const op = has ? (MCORR[r] ? 0.18 + 0.5 * cnt[r] / mx : 0.3) : 1;
      s += `<rect x="${x + 2}" y="${y + 2}" width="76" height="64" rx="6" fill="${fill}" opacity="${op.toFixed(2)}"/>`;
      s += `<text x="${x + 40}" y="${y + 22}" text-anchor="middle" font-size="17" font-weight="650" fill="var(--ink)" font-family="var(--sans)">${r}</text>`;
      s += `<text x="${x + 40}" y="${y + 40}" text-anchor="middle" font-size="9.5" fill="var(--ink)" font-family="var(--sans)">${has ? sideI(r) + ' · ' + sideW(r) : 'no primes'}</text>`;
      if (has) s += `<text x="${x + 40}" y="${y + 56}" text-anchor="middle" font-size="11" fill="var(--ink)" font-family="var(--mono)">${cnt[r].toLocaleString('en-US')}</text>`; }); });
  $('mgrid').innerHTML = s;
  const big = cnt[1] + cnt[5] + cnt[7] + cnt[11];
  $('mtab').innerHTML = '<tr><th>p mod 12</th><th>in ℚ(i), the order-2 cycle</th><th>in ℚ(√−3), the order-3 cycle</th><th>Brandt correction</th><th>primes up to the count</th><th>share of primes above 3</th></tr>' +
    [1, 5, 7, 11, 2, 3].map(r => `<tr><td style="color:${col[r]};font-weight:650">${r}</td><td>${sideI(r)}</td><td>${sideW(r)}</td><td class="mono">${MCORR[r] ? '+' + MCORR[r] : '—'}</td><td class="mono">${cnt[r].toLocaleString('en-US')}</td><td class="mono">${MCORR[r] ? (100 * cnt[r] / big).toFixed(2) + '%' : '—'}</td></tr>`).join('');
}
function renderDims(){
  const col = mcol(), X0 = 0, X1 = 5100, px = p => 96 + (p - X0) / (X1 - X0) * 564, py = c => 214 - c / (7 / 6) * 164;
  let s = '';
  [[1, 0, '≡ 1: +0'], [7, 0.5, '≡ 7: +½'], [5, 2 / 3, '≡ 5: +⅔'], [11, 7 / 6, '≡ 11: +7/6']].forEach(([r, c, l]) => {
    s += `<line x1="96" y1="${py(c)}" x2="660" y2="${py(c)}" stroke="var(--grid)"/>` + st(90, py(c), l, 'end', col[r]); });
  for (let x = 0; x <= 5000; x += 1000) s += st(px(x), 236, x);
  s += st(660, 248, 'the prime p', 'end');
  (PRIMES1M || primesTo(5100)).filter(p => p > 3 && p <= X1).forEach(p => { const r = p % 12, c = {1: 0, 5: 2 / 3, 7: 0.5, 11: 7 / 6}[r];
    s += `<circle cx="${px(p).toFixed(1)}" cy="${py(c).toFixed(1)}" r="1.8" fill="${col[r]}" opacity="0.7"/>`; });
  N.dims.forEach(([p, d]) => { const c = d - (p - 1) / 12;
    s += `<circle cx="${px(p).toFixed(1)}" cy="${py(c).toFixed(1)}" r="6.5" fill="none" stroke="var(--ink)" stroke-width="1.6"><title>p = ${p} (≡ ${p % 12} mod 12): measured dimension ${d} = (p − 1)/12 + ${MCORR[p % 12]}</title></circle>`;
    s += `<text x="${px(p).toFixed(1)}" y="${(py(c) - 10).toFixed(1)}" text-anchor="middle" font-size="9.5" fill="var(--muted)" font-family="var(--sans)">${p}</text>`; });
  $('mdim').innerHTML = s;
  $('mfacts').innerHTML = facts([
    ['Eichler’s mass formula, in Lean at three primes: Σᵢ 1/aut(i) = (p − 1)/24 over the ideal classes', ['RH.Thesis.PackingMass.eichler41', 'RH.Thesis.PackingMass.eichler83', 'RH.Thesis.PackingMass.eichler167']],
    [`The dimension formula is Eichler’s (standard, not in Lean here). All ${N.dims.length} dimensions measured in <span class="mono">${N.dimrec.join('</span> and <span class="mono">')}</span> sit on their lanes; the generator checks each one against the formula`, []],
    ['The splitting is the character: χ₋₄(2) = 0, so 2 ramifies in ℚ(i); χ₋₄(3) = −1, so 3 stays prime there', ['RH.Plans.DedekindGaussian.chi4_two', 'RH.Plans.DedekindGaussian.chi4_three']],
    ['12 is the photon’s constant at weight 2, −1/ζ(−1); at weight 4 the same constant is 240 = 2/ζ(−3), the root count of E8, whose theta series is E₄ and whose spectrum is 240 · 2<sup>−s</sup> ζ(s) ζ(s − 3)', ['RH.DLadder.thetaE8MF_eq_E4', 'RH.DLadder.ZE8_eq_zeta']],
    ['In the limit each of the four classes 1, 5, 7, 11 holds a quarter of the primes (Dirichlet, classical). At a finite count the square class 1 tends to trail the other three (Chebyshev’s bias, classical); the table shows the counts at the chosen size', []],
  ]);
}

const LK = {u: 'var(--ink)', s: 'var(--hz)', n: 'var(--test)', r: 'var(--orb)', c: 'var(--muted)'};
const sqr = n => { const r = Math.round(Math.sqrt(n)); return r * r === n ? r : 0; };
const kindI = (a, b, n) => n === 1 ? 'u' : n === 2 ? 'r' : isPrime(n) ? 's' : (isPrime(sqr(n)) && sqr(n) % 4 === 3) ? 'n' : 'c';
const kindW = (a, b, n) => n === 1 ? 'u' : n === 3 ? 'r' : isPrime(n) ? 's' : (isPrime(sqr(n)) && sqr(n) % 3 === 2) ? 'n' : 'c';
function latticeSvg(id, emb, norm, kind){
  const S = 17, cx = 150, cy = 135;
  let s = `<line x1="8" y1="${cy}" x2="292" y2="${cy}" stroke="var(--grid)"/><line x1="${cx}" y1="6" x2="${cx}" y2="264" stroke="var(--grid)"/>`;
  for (let a = -10; a <= 10; a++) for (let b = -10; b <= 10; b++){
    const n = norm(a, b); if (n > 50) continue;
    const [u, v] = emb(a, b), X = cx + u * S, Y = cy - v * S, k = n === 0 ? 'o' : kind(a, b, n);
    s += k === 'o' ? `<circle cx="${X}" cy="${Y}" r="3" fill="none" stroke="var(--ink)"/>`
      : `<circle cx="${X.toFixed(1)}" cy="${Y.toFixed(1)}" r="${k === 'c' ? 2 : 4}" fill="${LK[k]}"${k === 'c' ? ' opacity="0.35"' : ''}/>`; }
  $(id).innerHTML = s;
}
function renderFD(){
  const S = 104, ox = 150, oy = 248, X = x => ox + x * S, Y = y => oy - y * S, h = Math.sqrt(3) / 2;
  let s = `<line x1="8" y1="${oy}" x2="292" y2="${oy}" stroke="var(--muted)"/>`;
  s += `<path d="M${X(-1)} ${oy} A${S} ${S} 0 0 1 ${X(1)} ${oy}" fill="none" stroke="var(--grid)"/>`;
  s += `<path d="M${X(-0.5)} ${Y(2.2)} L${X(-0.5)} ${Y(h)} A${S} ${S} 0 0 1 ${X(0.5)} ${Y(h)} L${X(0.5)} ${Y(2.2)} Z" fill="var(--soft)" stroke="none"/>`;
  s += `<path d="M${X(-0.5)} ${Y(2.2)} L${X(-0.5)} ${Y(h)} A${S} ${S} 0 0 1 ${X(0.5)} ${Y(h)} L${X(0.5)} ${Y(2.2)}" fill="none" stroke="var(--ink)" stroke-width="1.2"/>`;
  [[-1, '−1'], [-0.5, '−½'], [0, '0'], [0.5, '½'], [1, '1']].forEach(([x, l]) => s += st(X(x), oy + 12, l));
  s += `<circle cx="${X(0)}" cy="${Y(1)}" r="6" fill="var(--c-i)"/>` + st(X(0) + 10, Y(1) - 12, 'i: order 2 → ℤ[i]', 'start', 'var(--c-i)');
  s += `<circle cx="${X(-0.5)}" cy="${Y(h)}" r="6" fill="var(--c-w)"/><circle cx="${X(0.5)}" cy="${Y(h)}" r="6" fill="var(--c-w)"/>`;
  s += st(X(-0.5) - 8, Y(h) + 14, 'ρ', 'end', 'var(--c-w)') + st(X(0.5) + 8, Y(h) + 14, 'ρ + 1', 'start', 'var(--c-w)') + st(X(0), Y(h) + 34, 'ρ: order 3 → ℤ[ω]', 'middle', 'var(--c-w)');
  $('fd').innerHTML = s;
}
function renderLattices(){
  renderFD();
  latticeSvg('li', (a, b) => [a, b], (a, b) => a * a + b * b, kindI);
  latticeSvg('lw', (a, b) => [a - b / 2, b * Math.sqrt(3) / 2], (a, b) => a * a - a * b + b * b, kindW);
  $('llegend').innerHTML = [['s', 'split: a lattice prime of norm p, χ(p) = +1'], ['n', 'inert: the rational prime itself, norm p², χ(p) = −1'],
    ['r', 'ramified: norm 2 in ℤ[i], 3 in ℤ[ω], χ = 0'], ['u', 'unit'], ['c', 'not prime']].map(([k, t]) =>
    `<span class="key" style="background:${LK[k]}${k === 'c' ? ';opacity:.35' : ''}"></span>${t}`).join('');
  $('ftab').innerHTML = '<tr><th>field</th><th>fixed point</th><th>integers</th><th>first zero of its L-function</th><th>λ₁ at x = 4</th><th>λ₁ at x = 5</th><th>levels in Lean</th></tr>' + [
    ['z', '—', 'ℤ', `ζ itself: ${f2(N.flow.i.tz[0], 4)}`, at(N.zt, 4), at(N.zt, 5), `1 < x ≤ 7/2<br>${ref(L72)}`],
    ['i', 'i, order 2', 'ℤ[i]', `L(·, χ₋₄): ${f2(N.flow.i.tl[0], 4)}`, at(N.qi, 4), at(N.qi, 5), `1 < x ≤ 5<br>${ref('RH.QiCheck5.pfLevelK_five')}`],
    ['w', 'ρ = e<sup>2πi/3</sup>, order 3', 'ℤ[ω]', `L(·, χ₋₃): ${f2(N.flow.w.tl[0], 4)}`, at(N.w3, 4), at(N.w3, 5), 'none'],
  ].map(([f, ...c]) => `<tr><td style="color:${FLD[f].c};font-weight:600">${FLD[f].name}</td>${c.map((v, i) => `<td${i >= 3 && i <= 4 ? ' class="mono"' : ''}>${v}</td>`).join('')}</tr>`).join('');
}

function renderRoutes(){
  $('rlede').innerHTML = `No theorem of the ${N.mods.length} intake modules filed on 2026-11-11 and 11-12 concludes PFLevel or widen_core (${N.live.length} found in <span class="mono">dag/intake_graph.jsonl</span>): none of this work reaches the live path, whose one open statement is still ${ref(GE3)}. Each piece adds to another route, a door “hypothesis ⇒ RH” whose hypothesis is that route’s open input. Nothing here is frozen.`;
  const many = (list, what) => list.length > 4 ? `<details><summary>${list.length} ${what}</summary>${list.map(ref).join('<br>')}</details>` : (list.length ? list.map(ref).join('<br>') : '—');
  $('rcards').innerHTML = N.cards.map(c => { const top = N.ix[c.doors[0]];
    return `<div class="card"><b class="t">${esc(c.t)}</b>` +
      `<div class="row"><i>doors</i><br>${many(c.doors, 'doors')}</div>` +
      (c.proved.length ? `<div class="row"><i>proved on the route</i><br>${c.proved.map(ref).join('<br>')}</div>` : '') +
      `<div class="row"><i>lands on, sealed</i><br>${many(c.lands, 'sealed doors, one under each')}</div>` +
      `<div class="row"><i>open input</i><br>${esc(c.open)}${top.h.length ? `<br><span class="ax">hypotheses of ${esc(short(c.doors[0]))}: ${esc(top.h.join(', '))}</span>` : ''}</div></div>`; }).join('');
  $('nodoor').innerHTML = '<tr><th>module</th><th>theorems</th><th>axioms</th><th>what it holds</th></tr>' +
    N.nodoor.map(m => `<tr><td class="mono" title="${esc(m.f)}">${esc(m.m)}</td><td class="mono">${m.n}</td><td class="ax">${esc(m.ax)}</td><td>${esc(m.w)}</td></tr>`).join('');
  $('rec12').innerHTML = '<tr><th>receipt</th><th>verdict</th><th>bears on</th><th>what it found</th></tr>' +
    N.rec.map(r => `<tr><td class="mono">${esc(r.r)}</td><td>${esc(r.v)}</td><td>${esc(r.b)}</td><td>${esc(r.w)}</td></tr>`).join('');
}

flowSeg(); satSeg();
$('fseg').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; FF = b.dataset.f; flowSeg(); renderFlow(true); });
$('sseg').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; const p = +b.dataset.p;
  if (SMODE === 'one') SP = p; else if (SSEL.has(p) && SSEL.size > 1) SSEL.delete(p); else SSEL.add(p);
  satSeg(); renderSatake(); });
$('smode').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; SMODE = b.dataset.m; satSeg(); renderSatake(); });
$('cvS').addEventListener('input', renderConvD);
$('fS').addEventListener('input', () => renderFlow(false));
swSeg(); shSeg();
$('shd').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; SHD = +b.dataset.d; shSeg(); renderShells(); });
$('swd').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; SWD = +b.dataset.d; swSeg(); renderSwap(); renderSwapHist(); });
$('swp').addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; SWP = +b.dataset.p; swSeg(); renderSwap(); });
$('swflip').addEventListener('click', () => { cancelAnimationFrame(SWRAF); const from = SWF > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now();
  const step = now => { const u = Math.min(1, (now - t0) / 1800); SWF = u >= 1 ? to : from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * u)); renderSwap(); if (u < 1) SWRAF = requestAnimationFrame(step); };
  SWRAF = requestAnimationFrame(step); });
$('mS').addEventListener('input', renderMod);
window.addEventListener('resize', renderMod);
// ---------- 2026-11-13 … 17: where the proof stands ----------
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i; for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; } return re + acc; }
const CD = 'RH.Bootstrap.CriticalDuality.', GC = 'RH.Bootstrap.GoldenChain.';
const recv = r => `<span class="mono">${esc(r)}</span> (verdict ${esc(D.now.rec[r] || '?')})`;
function renderNow(){
  const root = NODE('RH.riemann_hypothesis'), ro = root ? root.ro : [];
  $('now-lede').innerHTML = `The root ${ref('RH.riemann_hypothesis')} rests on ${ro.length === 1 ? 'one open statement' : ro.length + ' open statements'} in <span class="mono">dag/routes.jsonl</span>, ${ro.map(ref).join(', ')}: the step from level n to n + 1 for every n ≥ 3. Each row below is a door “hypothesis ⇒ RH” whose hypothesis is that route's open input, and each open input is RH or more: the field routes ask for RH together with the same statement for one Dirichlet L-function. None is a proof. The proof closes when any one row's open input is proved. Badges come from <span class="mono">dag/routes.jsonl</span>${(() => { const w = Object.values(D.now.loc).filter(v => v.kind === 'whole').length; return w ? ` (${w} whole-file statements named here were sealed after it was generated and carry no status from it)` : ''; })()}; intake names from their source files and their recorded output.`;
  const g = N.gd, ga = x => at(g, x), c = D.now.cert;
  const rows = [
    ['ζ, the live path', ['RH.Stitch.riemannHypothesis_of_widen_core'], `every level ≤ 7/2<br>${ref(L72)}`, `λ₁(3) = ${at(N.zt, 3)}, λ₁(4) = ${at(N.zt, 4)} (<span class="mono">${esc(N.flow.i.rec)}</span>; its ζ ladder stops at 4)`, `${ref(GE3)}: PFLevel (n + 1) for every n ≥ 3; its first instance, n = 3, from Wilson-loop weights: ${ref('RH.Bootstrap.StepThree.widen_three_of_wilson_loops')}`, 'RH'],
    ['ℚ(i)', ['RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four', 'RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six'], `the criterion ${ref('RH.QiCriterion.weilCriterionK')}; every level ≤ 5: ${ref('RH.QiCheck5.pfLevelK_five')}`, `λ₁(6) = ${at(N.qi, 6)}; dual certificates at level 6: ${recv('2026-11-16_qi_six_budget')}, not in Lean`, 'PFLevelK n for every n ≥ 6', 'RH and GRH for χ₋₄'],
    ['ℚ(√−3)', ['RH.EisCriterion.riemannHypothesis_of_pfLevelE_ge_three'], `the criterion ${ref('RH.EisCriterion.weilCriterionE')}`, `λ₁ at 3, 4, 5: ${at(N.w3, 3)}, ${at(N.w3, 4)}, ${at(N.w3, 5)} (${recv('2026-11-12_rung_minus3')})`, 'PFLevelE n for every n ≥ 3', 'RH and GRH for χ₋₃'],
    ['ℚ(√5), the golden field', [GC + 'riemannHypothesis_of_pfLevelG_ge_three_levels', GC + 'riemannHypothesis_of_magicW_ge_five'], `the criterion ${ref(GC + 'weilCriterionG')}; every level ≤ 2: ${ref(GC + 'pfLevelG_of_le_two')}; a level-4 certificate gives level 4: ${ref(GC + 'pfLevelG_four_of_magicW')}`, `lowest value ${ga(2)} at 2, ${ga(4)} at 4, ${ga(8)} at 8, ${ga(12)} at 12 (${recv('2026-11-16_golden_low_levels')}, ${recv('2026-11-17_golden_ladder')}); a level-4 certificate (${recv('2026-11-17_golden_four_magicW')})`, `PFLevelG n for every n ≥ 3; or the level-4 certificate's inequality in Lean and PFLevelG n for every n ≥ 5`, `GoldenRH: RH and GRH for χ₅ (${ref('RH.Golden.goldenRH')})`],
    ['The rungs as phases', ['RH.HawkingPage.rh_iff_confined_rungs'], `the photon rung is the Hagedorn point; m₁² = √(D − 1)(4 − D)/2: ${ref('RH.HawkingPage.polyakovMass_rung')}`, '—', 'RungDefinite D for every confined rung, 2 &lt; D &lt; 4 (the sealed corner, ' + ref('RH.KerrComplexTime.rh_iff_corner') + ')', 'RH (an equivalence)'],
  ];
  $('nowtab').innerHTML = '<tr><th>route</th><th>door</th><th>proved in Lean</th><th>measured (receipts; not proofs)</th><th>open input</th><th>strength</th></tr>' +
    rows.map(([t, d, p, m, o, st_]) => `<tr><td><b>${t}</b></td><td>${d.map(ref).join('<br>')}</td><td>${p}</td><td>${m}</td><td>${o}</td><td>${st_}</td></tr>`).join('');
  $('nowsteps').innerHTML = facts([
    ['At n the step is PFLevel (n + 1); the step at every n ≥ 2 is RH', ['RH.Stitch.TransferStep.widen_core_iff', 'RH.ConnectLeeYang.widen_core_iff_riemannHypothesis']],
    ['Given PFLevel n, the step holds iff no critical level lies in [n, n + 1); a failing step has one, y*, with PosAt n y* and with no TailDom, no ApproxLift and no ApproxFar there', [CD + 'step_iff_no_critical_below', CD + 'critical_obstruction']],
    ['Tail domination at the critical levels below n + 1 (the form bounds the spectral mass above one frequency), or an approximate far completion there, is equivalent to the step; tail domination alone excludes the null vector. The opening\'s negative: positivity at a critical level gives no part of that input (<span class="mono">plans_2026-11-17/critical_duality/NOTES.md</span>)', [CD + 'step_iff_critical_tailDom', CD + 'step_iff_critical_approxFar', CD + 'no_null_of_tailDom', CD + 'riemannHypothesis_of_steps_or_tail']],
    ['The step is a dilation by λ = log(n + 1)/log n, the ratio of two touch angles; RH iff what is left after the stretch is non-negative at every n', ['RH.TouchStep.touch_ratio', 'RH.TouchStep.rh_iff_stretch_residual']],
    ['Positivity at unboundedly many integer levels is RH, and the target gives it: any hypothesis with a door onto the whole of widen_core_ge_three is RH-strength. The search behind it (the 486 doors of dag/ROUTES.md, the 2424 entries of dag/intake_graph.jsonl) found no door with every hypothesis proved', ['RH.WidenCoreAttempt.cofinal_iff_riemannHypothesis', 'RH.WidenCoreAttempt.cofinal_of_target']],
    ['Carried continuously from level 2 along dilation paths (a frozen door repaired: as frozen, its hypothesis failed at the empty truncation)', ['RH.Flips.riemannHypothesis_of_dilation_galerkin', 'RH.Flips.not_nondegAlong_zero']],
  ]);
  // the schematic of a failing step
  const W = 460, H = 270, m = {l: 54, r: 16, t: 22, b: 40}, X = y => m.l + y * (W - m.l - m.r), Y = v => m.t + (1 - (v + 0.95) / 2.0) * (H - m.t - m.b), ys = 0.58;
  const mu = y => 0.9 * (ys - y) / ys - 0.25 * (y - ys) * (y - ys) * (y > ys ? 1 : 0);
  let s = `<rect x="${X(0)}" y="${m.t}" width="${X(ys) - X(0)}" height="${H - m.t - m.b}" fill="var(--sealed)" opacity="0.10"/>`
    + `<rect x="${X(ys)}" y="${m.t}" width="${X(1) - X(ys)}" height="${H - m.t - m.b}" fill="var(--open)" opacity="0.10"/>`
    + `<line x1="${m.l}" x2="${W - m.r}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)"/>`;
  const pts = []; for (let i = 0; i <= 100; i++){ const y = i / 100; pts.push(X(y).toFixed(1) + ',' + Y(mu(y)).toFixed(1)); }
  s += `<polyline fill="none" stroke="var(--ink)" stroke-width="2.2" points="${pts.join(' ')}"/>`
    + `<circle cx="${X(ys)}" cy="${Y(0)}" r="5" fill="var(--open)"/><line x1="${X(ys)}" x2="${X(ys)}" y1="${m.t}" y2="${H - m.b}" stroke="var(--open)" stroke-dasharray="4 3"/>`
    + st(X(0), H - m.b + 14, 'n') + st(X(ys), H - m.b + 14, 'y*', 'middle', 'var(--open)') + st(X(1), H - m.b + 14, 'n + 1') + st(W - m.r, H - 6, 'level y of the windows', 'end')
    + st(m.l - 6, Y(0), '0', 'end') + st(X(0.02), m.t + 10, 'PosAt n y: the level-n form ≥ 0', 'start', 'var(--sealed)')
    + st(X(ys) + 6, m.t + 10, 'no PosAt above y*', 'start', 'var(--open)')
    + st(X(ys) + 8, Y(0) - 44, 'at y*: PosAt, and no TailDom,', 'start', 'var(--ink)') + st(X(ys) + 8, Y(0) - 30, 'no ApproxLift, no ApproxFar', 'start', 'var(--ink)')
    + `<circle cx="${X(1)}" cy="${Y(mu(1))}" r="4" fill="none" stroke="var(--open)" stroke-width="2"/>` + st(X(1) - 10, Y(mu(1)) + 2, 'PFLevel (n + 1) fails', 'end', 'var(--open)');
  $('nowcrit').innerHTML = s;
  // the golden level-4 certificate, normalised by (τ² + ¼)², from the receipt's numbers
  const L4 = Math.log(4), sh = Math.sinh(L4 / 2), ch = Math.cosh(L4 / 2), KG = t => 2 * (digammaRe(0.25, t / 2) - Math.log(Math.PI)) + Math.log(5);
  const Fn = t => { const w = (t * t + 0.25) ** 2, Pi = (sh * Math.cos(t * L4) + 2 * t * ch * Math.sin(t * L4)) / (t * t + 0.25);
    let cs = 0; for (let j = 0; j < c.s.length; j++) cs += c.d[j] * Math.cos(t * c.s[j]); return KG(t) + c.c * Pi + cs / w; };
  let lo = [Infinity, 0]; for (let i = 0; i <= 10000; i++){ const t = i * 0.0005, v = Fn(t); if (v < lo[0]) lo = [v, t]; }
  const T1 = 40, cw = 680, chh = 270, cm = {l: 54, r: 16, t: 14, b: 34}, CX = t => cm.l + t / T1 * (cw - cm.l - cm.r), y0 = -4, y1 = 7, CY = v => cm.t + (1 - (Math.max(y0, Math.min(y1, v)) - y0) / (y1 - y0)) * (chh - cm.t - cm.b);
  const fp = [], kp = []; for (let i = 0; i <= 2000; i++){ const t = i * T1 / 2000; fp.push(CX(t).toFixed(1) + ',' + CY(Fn(t)).toFixed(1)); kp.push(CX(t).toFixed(1) + ',' + CY(KG(t)).toFixed(1)); }
  let q = '';
  for (let v = y0; v <= y1; v += 2){ q += `<line x1="${cm.l}" x2="${cw - cm.r}" y1="${CY(v)}" y2="${CY(v)}" stroke="${v === 0 ? 'var(--muted)' : 'var(--grid)'}"/>` + st(cm.l - 6, CY(v), v, 'end'); }
  for (let t = 0; t <= T1; t += 5) q += st(CX(t), chh - cm.b + 14, t);
  q += st(cw - cm.r, chh - 6, 'τ', 'end')
    + `<polyline fill="none" stroke="var(--muted)" stroke-width="1.4" stroke-dasharray="5 4" points="${kp.join(' ')}"/>`
    + `<polyline fill="none" stroke="var(--c-g)" stroke-width="2.2" points="${fp.join(' ')}"/>`
    + `<circle cx="${CX(lo[1])}" cy="${CY(lo[0])}" r="4.5" fill="var(--c-g)"/>` + st(CX(lo[1]) + 10, CY(lo[0]) - 16, `min ${lo[0].toFixed(4)} at τ = ${lo[1].toFixed(4)}`, 'start', 'var(--ink)')
    + st(CX(9), CY(-3.2), 'dashed: the kernel K_G alone, negative near 0 (clipped at −4)', 'start');
  $('nowcert').innerHTML = q;
  $('nowcertstats').innerHTML = [
    [lo[0].toFixed(5) + ' at ' + lo[1].toFixed(4), 'the normalised minimum on [0, 5], computed here (step 0.0005)'],
    [c.min.toFixed(5) + ' at ' + c.arg.toFixed(4), 'the receipt’s fine-grid minimum on [0, 40]; the generator rechecked it before writing the page'],
    [c.tail.toFixed(3), 'the receipt’s lower bound on τ ≥ 40'],
    [c.c.toFixed(4), 'c, the photon multiple of Π<sub>log 4</sub>'],
    [c.sl4.map(v => v.toFixed(3)).join(', '), 's<sub>j</sub> − log 4, the seven frequencies beyond log 4'],
    [c.sumd.toFixed(2), 'Σ|d<sub>j</sub>|, the weights'],
  ].map(([v, l]) => `<div class="stat"><b style="font-size:14px">${v}</b><span>${l}</span></div>`).join('');
  // the cards
  const cards = [
    ['The golden field’s level chain (ℚ(√5))', `Criterion proved: an off-line zero of ξ gives a pole-free window on which the golden form is negative, with L(t, χ₅) ≠ 0 at every real t &gt; 0 by a new argument (the partial sums of χ₅ are 1, 0, −1, 0, 0, so the nonnegative-sum argument of ChiGen does not apply). Levels up to 2 proved; below 4 a level is the archimedean form with −½ log 5 as threshold; at 4 the form is K<sub>G</sub> against the squared transform. Still needs: the levels from 3 (or 5, with a certificate at 4), GoldenRH-strength.`, [GC + 'weilCriterionG', GC + 'LFunction_chi5_ne_zero_of_real', GC + 'pfLevelG_of_le_two', GC + 'pfLevelG_lt_four_iff', GC + 'weilFormG_four', GC + 'riemannHypothesis_of_pfLevelG_ge_three_levels', GC + 'pfLevelG_four_of_magicW', GC + 'riemannHypothesis_of_magicW_ge_five']],
    ['Three golden runs', `The golden form's lowest value on pole-free windows: ${ga(2)} at 2 falling to ${ga(4)} at 4 (${recv('2026-11-16_golden_low_levels')}), then to ${ga(12)} at 12 (${recv('2026-11-17_golden_ladder')}); a sparse level-4 certificate with seven frequencies and Σ|d| = ${c.sumd.toFixed(1)} (${recv('2026-11-17_golden_four_magicW')}). Floating point on a grid with a tail bound; finite-basis minima are upper bounds. Not proofs.`, []],
    ['Critical duality: what a failing step looks like', `At a failing step from n to n + 1 the last level y* of positivity carries PosAt and nothing the far-completion doors use; tail domination (or an approximate far completion) at those levels is the step itself. An approximate far completion forces positivity on the nonnegative part of the span of the squared transforms.`, [CD + 'TailDom', CD + 'critical_obstruction', CD + 'step_iff_critical_tailDom', CD + 'farkas_of_approxFar', CD + 'riemannHypothesis_of_steps_or_tail']],
    ['Widening the core: no closed wiring', `PFCofinal, positivity at unboundedly many integer levels, gives the exact target, is equivalent to Mathlib's RiemannHypothesis, and follows from the target. No smaller tractable statement was found, and no analytic approach was tried.`, ['RH.WidenCoreAttempt.PFCofinal', 'RH.WidenCoreAttempt.cofinal_iff_riemannHypothesis', 'RH.WidenCoreAttempt.cofinal_of_target']],
    ['Door repairs', `Two frozen doors whose statements could not be used, repaired. The Galerkin door asked a nondegeneracy that the empty truncation cannot meet; the repaired door asks it for nonempty truncations. The whole-plane ground-state doors' own hypotheses force their scale to zero (in Lean); the repaired doors put a holomorphic zero-free factor in place of the constant. Each still needs an RH-strength input.`, ['RH.Flips.not_nondegAlong_zero', 'RH.Flips.riemannHypothesis_of_dilation_galerkin', 'RH.ConnesVSQuad.ScaleNoGo.sigma_tendsto_zero', 'RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun']],
    ['The touch angle (geometry)', `The touch angle of rung n + 1 is the edge of a level-n window; the step is a dilation by the ratio of touch angles; the E8 shell of a prime is 240 · e<sup>3τ</sup> · 2cosh 3τ. <a href="geometry.html#touch-s">Pictures</a>.`, ['RH.TouchStep.touch_ratio', 'RH.TouchStep.rh_iff_stretch_residual', 'RH.TouchStep.e8_shell_touch']],
    ['Square and hexagonal lattices together', `The mode count of ℤ[i] and ℤ[ω] together is one lattice's count convolved with its twist by the other's character, a function of period 12; ladderS 12 = 2 + √3. Doors: Z12 = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂) zero-free on Re s &gt; ½ gives RH (more than RH); with both lattices' forms non-negative at every level, Z12 vanishes there only where L(χ₁₂) does.`, ['RH.TwelveFold.modes12_eq_sq_twist', 'RH.TwelveFold.ladderS_twelve', 'RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero', 'RH.TwelveFold.Z12_ne_zero_iff_interaction']],
    ['Prograde and retrograde (geometry)', `Reversing a prime's spin moves its Poisson kernel half a period; the term and its twisted copy add to twice the term of p². No door. <a href="geometry.html#tw-s">Pictures</a>.`, ['RH.Bootstrap.Midpoint.poissonK_twist', 'RH.Bootstrap.Midpoint.euler_pair']],
    ['Sealed whole on 2026-11-16', `StepThree: Wilson-loop weights give level 4 and the step at n = 3. Winding: the k-th winding of a prime's loop is the first loop of the rung of dimension 2k, a Boltzmann factor at inverse temperature ½; RH iff the winding traces are bounded. HawkingPage: the rungs as phases (<a href="geometry.html#hp-s">pictures</a>). RicciHorth: the Brandt–Banach door with the photon clipped by a flow; its input is the contraction hbanach.`, ['RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops', 'RH.Bootstrap.StepThree.widen_three_of_wilson_loops', 'RH.Bootstrap.Winding.loop_boltzmann', 'RH.Bootstrap.Winding.rh_iff_winding_bound', 'RH.HawkingPage.rh_iff_confined_rungs', 'RH.RicciHorth.rh_of_brandt_banach_clip']],
  ];
  $('nowcards').innerHTML = cards.map(([t, b, r]) => `<div class="card"><b class="t">${t}</b><div style="font-size:13.5px">${b}</div>${r.length ? `<div class="row">${r.map(ref).join('<br>')}</div>` : ''}</div>`).join('');
}
renderNow();
renderLevels(); renderFlow(true); renderSatake(); renderConv(); renderSwap(); renderSwapHist(); renderShells(); renderZeta(); render3d(); renderLattices(); renderMod(); renderDims(); renderRoutes();
renderLadder(); renderKerr(); renderKerrFacts(); renderOrbits(); renderOrbitFacts(); renderDict();
$('dS').addEventListener('input', renderKerr); $('eS').addEventListener('input', renderKerr); $('xS').addEventListener('input', renderOrbits);

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
