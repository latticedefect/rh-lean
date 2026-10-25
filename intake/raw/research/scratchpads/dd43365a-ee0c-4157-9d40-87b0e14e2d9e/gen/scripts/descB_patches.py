import re
from boundary import lits, patches

"""Descent step at θ = 30001/48000: OpenAI's chain there (`boundary.py`); the Δ range from the first step, β ≤ 36002/48000."""

THETA = '30001/48000'
LITS = lits('30001/48000', '-2999/48000', '-2999/24000')
DST_PREFIX = 'OAI.Bridge.DescentB.'
SUFFIX = 'descB'

PATCHES = patches('30001/48000', '-2999/48000', 'descB', 'Bridge.DescentAMotive.beta_le_descA', 'OAI.Bridge.DescentAMotive')

# OpenAI's principal and region slot errors `‖slot + 1‖ ≤ 1440 Q^{−θ}` (`principal_marked_error_bounds`,
# `region_marked_error_bounds`): their `B·R` terms are `Q^{3 − 5 Re s}` and `Q^{4 − 5 Re s − 6 Re z} ≤ Q^{3.01 − 5θ}`, which
# are `Q^{−θ}` only for `θ ≥ 3/4` (`4θ ≥ 301/100`). At `θ_B` they are `Q^{−0.1251}` and `Q^{−0.1151}`, so the slot chains
# carry the exponent `γ_B = 23/200` instead of `θ_B`.
_SLOT_FILES = ['PrincipalSlotEstimate', 'PrincipalSignalComparison', 'Detector/FiniteProductBounds',
               'Detector/PrincipalRemainderBounds']
for _pm in _SLOT_FILES:
    PATCHES.append((_pm, re.compile(r'\(-\(30001/48000 ?: ?ℝ\)\)'), '(-(23/200 : ℝ))'))

# OpenAI's selected unramified factor `≤ 961` takes the first-region bound at `eps = 1/4`, which needs `x + w ≥ 5/4`
# (`θ ≥ 3/4` with `Re w ≥ ½`). At `θ_B` it takes `eps = 1/8` (`θ_B + ½ ≥ 9/8`); the bound uses only `min eps (1/50)`.
PATCHES.append(('Detector/HighRowsSelectedUnramified', re.compile(
    r'(?s)(lemma unramifiedSelected_bound_descB\b.*?)\(1/4\)(.*?)\(1/4:ℝ\)'), r'\1(1/8)\2(1/8:ℝ)'))

# The principal window carries the slot rate: OpenAI's `window_budget : σ + e ≤ θ·ellMin` and the principal error
# `Z^{β − 11/16 + e − θ·ellMin}`. At `θ_B` the rate is `γ_B`, and OpenAI's free choice `σ = min(t/2, ellMin/4)` becomes
# `σ = min(t/2, ellMin/10)`, so that `σ + e ≤ γ_B·ellMin`.
_WINDOW_FILES = ['ParametersHighData', 'ParametersHighDataFine', 'PrimeRows/NonfloorTransport',
                 'PrimeRows/NormalizedTransportSaving', 'PrimeRows/NormalizedTransport', 'Detector/FinalAssemblyHigh',
                 'Detector/PrincipalNormalized', 'Detector/RayPoolThresholds', 'Detector/PrincipalResidueActual']
for _pm in _WINDOW_FILES:
    PATCHES.append((_pm, re.compile(r'\(30001/48000\)\*(?=ellMin|\(\(41999/48000\)\*rmin\)|\(dmax\*rmin\))'), '(23/200)*'))
    PATCHES.append((_pm, re.compile(r'\(-\(30001/48000( ?: ?ℝ)\)'), r'(-(23/200\1)'))
    PATCHES.append((_pm, re.compile(r'\(0:ℝ\)<30001/48000\)'), '(0:ℝ)<23/200)'))
# `exists_detector_scales` uses its `ellMin` argument only for `e ≤ ellMin/4`: pass `ellMin/10` (so `e ≤ ellMin/40`).
for _pm in ['ParametersHighData', 'ParametersHighDataFine']:
    PATCHES.append((_pm, re.compile(r'\(ellMin/4\)'), '(ellMin/20)'))
    PATCHES.append((_pm, re.compile(r'sigma≤ ?ellMin/4\b'), 'sigma≤ ellMin/20'))
    PATCHES.append((_pm, re.compile(r'(exists_detector_scales t rmin t \(1/200\) t) ellMin (small 0\s+ht\.le hr ht \(by norm_num\) ht) hmin'),
                    r'\1 (ellMin/10) \2 (by positivity)'))

SKIP = set()

# Proofs that fail at this θ: short declaration name → why (filled from the build).
SORRY = {
    'sourceRowTerm_selected_base_descB':
        'OpenAI\'s local row-term bound `≤ 2 N(p)^{−Re x + max(1 − Re w, 0)}`: the `(e, l) = (0, 1)` term has exponent '
        '`3/2 − 3 Re x`, below it only for `Re x ≥ 3/4` (at `θ_B` it is `−0.375` against `−0.625`).',
    'continuedRowOnLines_x_transport_descB':
        'AUTO: fails at this θ (PrimeRows/SourceTransport.lean).',
    'continuedRowOnLines_z_transport_descB':
        'AUTO: fails at this θ (PrimeRows/WZTransport.lean).',
    'calibrated_physical_tuple_sum_descB':
        'AUTO: fails at this θ (PrimeRows/PhysicalBound.lean).',
    'unramifiedClosed_open_region_bound_descB':
        'AUTO: fails at this θ (Detector/GlobalRegion.lean).',
    'unramifiedClosed_second_region_bound_descB':
        'AUTO: fails at this θ (Detector/EulerRegion.lean).',
    'source_gram_power_descB':
        'AUTO: fails at this θ (Detector/LowGramScale.lean).',
    'balanced_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'high_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
    'floor_source_margin_descB':
        'AUTO: fails at this θ (Detector/CentralExponent.lean).',
}


# ---------------------------------------------------------------------------------------------------------------------
# Step B's global Euler correction, continued (2026-10-24; `Bridge/DescentBGlobalCont.lean`).
#
# OpenAI's `globalClosedCorrection η S x w z = ∏'_{𝔭 ∉ S} idealClosedCorrection η 𝔭 x w z` does not converge absolutely
# on the step-B region (`Re x ≥ θ_B`, `Re w ≥ 9/10`, `Re z ≥ 4/25`): each factor carries the motive's `(1 − R)⁻¹`,
# `R = A Q^{4 − 6x − 6z}` (`Q^{−0.71}` there), so OpenAI's per-prime bound `240 Q^{−17/10}`
# (`unramifiedClosed_open_region_bound`, `_second_region_bound`) is false at θ_B. The step-B copy uses the continued
# correction instead:
#   `globalClosedCorrection_descB η S x w z = motiveL S η (x + z − 1/6) · ∏'_{𝔭 ∉ S} residualClosed(…)`,
# the entire motive L-function times the residual product (defect `20 Q^{−37/25}`). It equals OpenAI's where OpenAI's
# converges (`cont_hasProd`: the large-Re series identities and the signal on `Re s = 2` are OpenAI's), is analytic on the
# step-B region, and is bounded by `(3/2) · motiveConst · (1 + |Im(x + z)|)^{motiveDeg}` (`cont_norm_le`) in place of
# OpenAI's `‖G‖ ≤ 3/2`. The degree `motiveDeg` enters OpenAI's contour integrals (`8 → 8 + motiveDeg`,
# `5 → 5 + motiveDeg`, `2 → 2 + motiveDeg`), the constant `motiveConst` their amplitudes; OpenAI's Gaussian
# `exp((x + z − 1)²)` and Schwartz profiles absorb any polynomial degree. The exclusion set also carries the residual
# tail (`CorrectionTail_descB.residual_small`, from the same cutoff argument).

# OpenAI's definitions with the correction in their bodies, and their lemmas, are re-made with the continued correction
# in `Bridge/DescentBGlobalContour.lean` (same names with `_descB`).
_G_RENAMES = ['globalClosedCorrection', 'continuedSourceMultiplier', 'continued_source_eq_raw', 'continued_joint_ae_raw',
              'arithmeticMultiplier', 'arithmetic_profile_eq_source', 'global_correction_measurable',
              'arithmetic_onLines_measurable', 'residueArithmetic', 'residue_profile_eq_source',
              'residue_arithmetic_measurable', 'continued_triple_eq_raw']
for _n in _G_RENAMES:
    PATCHES.append((None, re.compile(r"(?<![\w'])((?:[\w']+\.)*)" + _n + r"(?![\w'])"), r'\g<1>' + _n + '_descB'))

for _pm in ['Detector/GlobalCorrection', 'PrincipalSlotEstimate', 'Hecke/SignalShift', 'Hecke/SignalBounds',
            'Detector/FiniteProductBounds', 'Detector/FiniteProductX', 'Detector/PrincipalContours',
            'Detector/PrincipalTransport', 'Detector/PrincipalRemainderBounds', 'PrincipalSignalComparison',
            'Detector/HighLFactorization', 'PrimeRows/MarkedExclusions']:
    PATCHES.append((_pm, '\n\n/-! Boundary copy of', '\nimport OAI.Bridge.DescentBGlobalContour\n\n/-! Boundary copy of'))


# The motive (`MotiveHecke`) brings OpenAI's `HeckeInverseAmplification.PrimeIdeal` into scope. In every step-B module that
# opens both `HeckeInverseAmplification` and `ProbePhysical`, OpenAI's `PrimeIdeal` is `ProbePhysical.PrimeIdeal` (its
# imports have `Detector/IdealFactorization` and not `Hecke/InverseAmplificationAggregate`); say so.
def _qualify_prime_ideal(mo):
    t = mo.group(0)
    opens = ' '.join(l for l in t.split('\n') if l.startswith('open '))
    if re.search(r'\bHeckeInverseAmplification\b', opens) and re.search(r'\bProbePhysical\b', opens):
        t = re.sub(r"(?<![\w.'])PrimeIdeal(?![\w'])", 'ProbePhysical.PrimeIdeal', t)
    return t
PATCHES.append((None, re.compile(r'(?s)\A.*\Z'), _qualify_prime_ideal))

def _decl_re(name):
    """A whole top-level declaration `name`, up to the next top-level command."""
    return re.compile(r"(?ms)^(?:theorem|lemma|structure|def) " + re.escape(name) + r"(?![\w'.]).*?(?=^\S|\Z)")


# OpenAI's local factor bound `240 Q^{−17/10}` is used at step B only at large real parts (the series identities):
# it is OpenAI's own lemma there.
PATCHES.append(('Detector/GlobalCorrection', _decl_re('idealClosedCorrection_bound_descB'), lambda mo: r"""lemma idealClosedCorrection_bound_descB (η : HeckeFamily.Character) (P : PrimeIdeal)
    (hP : 4≤ Ideal.absNorm P.val) (x w z : ℂ)
    (hx : 41999/48000≤ x.re) (hw : 9/10≤ w.re) (hz : 4/25≤ z.re) :
    ‖idealClosedCorrection η P x w z-1‖≤ globalPrimeDefectBound_descB P := by
  apply unramifiedClosed_open_region_bound
  · exact_mod_cast hP
  · exact actualAPhase_norm_le_one η _
  · exact HeckeFamily.idealCoeff_norm_le_one η P.val
  · simp
  · exact hx
  · exact hw
  · exact hz

"""))
# The free-row product is used at step B only at large real parts (`continuedCorrection_eq_initial`).
PATCHES.append(('PrimeRows/Product', '(30001/48000 : ℝ)≤x.re', '(41999/48000 : ℝ)≤x.re'))
PATCHES.append(('PrimeRows/Product', 'unramifiedClosed_open_region_bound_descB', 'unramifiedClosed_open_region_bound'))
# Monotonicity of the tail now also carries the residual tail.
PATCHES.append(('PrimeRows/MarkedExclusions', _decl_re('correctionTail_mono_descB'), lambda mo: r"""theorem correctionTail_mono_descB {S T : Finset (Ideal O)} (hS : CorrectionTail_descB S) (hst : S⊆T) :
    CorrectionTail_descB T := by
  let inc : {P : PrimeIdeal // P.val∉T}→{P : PrimeIdeal // P.val∉S} :=
    fun P=>⟨P.val,fun h=> P.property (hst h)⟩
  have hi : Function.Injective inc := by
    intro P Q h
    exact Subtype.ext (congrArg (fun R : {P : PrimeIdeal // P.val∉S}=> R.val) h)
  constructor
  · intro P hP
    exact hS.norm_four P (fun h=> hP (hst h))
  · apply le_trans _ hS.small
    exact Summable.tsum_le_tsum_of_inj inc hi (fun P _=> globalPrimeDefectBound_nonneg_descB P.val)
      (fun _=> le_rfl) (globalPrimeDefectBound_summable_descB.subtype _) hS.summable
  · apply le_trans _ hS.residual_small
    exact Summable.tsum_le_tsum_of_inj inc hi (fun P _=> Bridge.DescentBGlobalCont.resDefect_nonneg P.val)
      (fun _=> le_rfl) (Bridge.DescentBGlobalCont.resDefect_summable.subtype _)
      (Bridge.DescentBGlobalCont.resDefect_summable.subtype _)

"""))
# OpenAI's z-contour in the principal transport: the Gaussian moment carries the motive's degree.
PATCHES.append(('Detector/PrincipalTransport', 'verticalIntegral_eq_of_shifted_gaussian _ 8 t hξ2',
                'verticalIntegral_eq_of_shifted_gaussian _ (8+motiveDeg_descB S η) t hξ2'))
PATCHES.append(('Detector/PrincipalTransport', 'gaussianMoment 8 (t+v)', 'gaussianMoment (8+motiveDeg_descB S η) (t+v)'))
PATCHES.append(('Detector/PrincipalTransport', 'gaussianMoment_nonneg 8 (t+v)',
                'gaussianMoment_nonneg (8+motiveDeg_descB S η) (t+v)'))

# The step-B declarations re-proved with the continued correction (bounds with the motive's growth; the large-Re
# identities through `cont_hasProd`; the signal comparison with `‖H‖ ≤ A(1 + |Im s|^J)`; the slot chains' local factors
# through `unramifiedClosed_defect_half`). Each is OpenAI's proof with the motive factor carried along.
_NEW_DECLS = [
    ('Detector/GlobalCorrection', 'CorrectionTail_descB', r'''
structure CorrectionTail_descB (S : Finset Id) : Prop where
  norm_four : ∀P : PrimeIdeal,P.val∉S → 4≤ Ideal.absNorm P.val
  small : (∑' P : {P : PrimeIdeal // P.val∉S},globalPrimeDefectBound_descB P.val)≤1/6
  residual_small : Bridge.DescentBGlobalCont.ResidualSmall S
'''),
    ('Detector/GlobalCorrection', 'globalClosedCorrection_bound_descB', r'''
theorem globalClosedCorrection_bound_descB (η : HeckeFamily.Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (x w z : ℂ)
    (hx : 30001/48000≤ x.re) (hw : 9/10≤ w.re) (hz : 4/25≤ z.re) :
    ‖globalClosedCorrection_descB η S x w z‖≤
      (3/2)*motiveConst_descB S η*ProbeMellinBoundary.height (x.im+z.im)^motiveDeg_descB S η :=
  Bridge.DescentBGlobalCont.cont_norm_le hS.norm_four hS.residual_small η x w z (by linarith) hw hz
'''),
    ('Detector/GlobalCorrection', 'globalClosedCorrection_multipliable_descB', r'''
lemma globalClosedCorrection_hasProd_descB (η : HeckeFamily.Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (x w z : ℂ)
    (hx : 41999/48000≤ x.re) (hw : 9/10≤ w.re) (hz : 4/25≤ z.re) :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S}=> idealClosedCorrection η P.val x w z)
      (globalClosedCorrection_descB η S x w z) :=
  Bridge.DescentBGlobalCont.cont_hasProd hS.norm_four η x w z (by linarith) hw hz (by linarith)
'''),
    ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_x_descB', r'''
theorem globalClosedCorrection_analytic_x_descB (η : HeckeFamily.Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (w z : ℂ) (hw : 9/10≤ w.re) (hz : 4/25≤ z.re) :
    AnalyticOnNhd ℂ (fun x=> globalClosedCorrection_descB η S x w z) {x : ℂ|30001/48000< x.re} :=
  Bridge.DescentBGlobalCont.cont_analytic_x hS.norm_four hS.residual_small η w z hw hz (by norm_num)
'''),
    ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_w_descB', r'''
theorem globalClosedCorrection_analytic_w_descB (η : HeckeFamily.Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (x z : ℂ) (hx : 30001/48000≤ x.re) (hz : 4/25≤ z.re) :
    AnalyticOnNhd ℂ (fun w=> globalClosedCorrection_descB η S x w z) {w : ℂ|9/10< w.re} :=
  Bridge.DescentBGlobalCont.cont_analytic_w hS.norm_four hS.residual_small η x z (by linarith) hz
'''),
    ('Detector/GlobalCorrection', 'globalClosedCorrection_analytic_z_descB', r'''
theorem globalClosedCorrection_analytic_z_descB (η : HeckeFamily.Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (x w : ℂ) (hx : 30001/48000≤ x.re) (hw : 9/10≤ w.re) :
    AnalyticOnNhd ℂ (fun z=> globalClosedCorrection_descB η S x w z) {z : ℂ|4/25< z.re} :=
  Bridge.DescentBGlobalCont.cont_analytic_z hS.norm_four hS.residual_small η x w (by linarith) hw
'''),
    ('Detector/GlobalCorrection', 'exists_uniform_global_cutoff_descB', r'''
theorem exists_uniform_global_cutoff_descB :
    ∃N : ℕ,4≤ N ∧ ∀S : Finset Id,
      (∀P : PrimeIdeal,Ideal.absNorm P.val≤ N → P.val∈S) → CorrectionTail_descB S := by
  obtain ⟨N₁,h₁⟩ := Bridge.DescentBGlobalCont.exists_tail_cutoff globalPrimeDefectBound_descB
    globalPrimeDefectBound_nonneg_descB globalPrimeDefectBound_summable_descB
  obtain ⟨N₂,h₂⟩ := Bridge.DescentBGlobalCont.exists_tail_cutoff Bridge.DescentBGlobalCont.resDefect
    Bridge.DescentBGlobalCont.resDefect_nonneg Bridge.DescentBGlobalCont.resDefect_summable
  refine ⟨max 4 (max N₁ N₂),le_max_left _ _,?_⟩
  intro S hS
  refine ⟨?_,h₁ S (fun P hP=> hS P (hP.trans ((le_max_left _ _).trans (le_max_right _ _)))),
    h₂ S (fun P hP=> hS P (hP.trans ((le_max_right _ _).trans (le_max_right _ _))))⟩
  intro P hP
  have hn : ¬Ideal.absNorm P.val≤ max 4 (max N₁ N₂) := fun hn=> hP (hS P hn)
  exact (le_max_left _ _).trans (Nat.le_of_lt (Nat.lt_of_not_ge hn))
'''),
    ('Detector/HighLFactorization', 'principalHigh_L_factorization_descB', r'''
theorem principalHigh_L_factorization_descB (S : Finset Id) (hS : ∀P∈S,Prime P)
    (hgood : ∀P : PrimeIdeal,P.val∉S → Supported P.val) (htail : CorrectionTail_descB S)
    (η : Character) (x w z : ℂ) (hx : 3/2< x.re) (hw : 2< w.re) (hz : 1/6< z.re) :
    markedIdealHighSeries S 1 η 1 x w z =
      LFunction (fixedSourcePrincipal S hS) (6*z) * LFunction (fixedSourcePrincipal S hS) w /
        LFunction (η.excludePrimes S hS) x * globalClosedCorrection_descB η S x w z := by
  have hx1 : 1< x.re := by linarith
  have hw1 : 1< w.re := by linarith
  have hz1 : 1<(6*z).re := by
    norm_num [Complex.mul_re]
    linarith
  have hH := globalClosedCorrection_hasProd_descB η S htail x w z (by linarith) (by linarith) (by linarith)
  have he := (((fixedSourcePrincipal_hasProd S hS (6*z) hz1).mul
    (fixedSourcePrincipal_hasProd S hS w hw1)).mul
      ((excludedTarget_hasProd η S hS x hx1).inv₀
        (LFunction_ne_zero_of_one_lt_re (η.excludePrimes S hS) hx1))).mul hH
  have hlocal (P : {P : PrimeIdeal // P.val∉S}) :
      ((1-CubicEisenstein.fullIdealWeight (6*z) P.val.val)⁻¹ *
       (1-CubicEisenstein.fullIdealWeight w P.val.val)⁻¹ *
       ((1-idealCoeff η P.val.val*CubicEisenstein.fullIdealWeight x P.val.val)⁻¹)⁻¹) *
       idealClosedCorrection η P.val x w z = idealHighLocalFactor η P.val.val x w z := by
    rw [idealHighLocalFactor_rational η P.val (hgood P.val P.property) x w z hx hw hz]
    simp only [CubicEisenstein.fullIdealWeight,P.val.property.ne_zero,ite_false,
      Complex.ofReal_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
    rw [show -(6*z)=(-6:ℂ)*z by ring]
    ring
  have he' : HasProd (fun P : {P : PrimeIdeal // P.val∉S}=> idealHighLocalFactor η P.val.val x w z)
      (LFunction (fixedSourcePrincipal S hS) (6*z) * LFunction (fixedSourcePrincipal S hS) w /
        LFunction (η.excludePrimes S hS) x * globalClosedCorrection_descB η S x w z) := by
    simpa only [hlocal,div_eq_mul_inv] using he
  exact (excludedIdealHighSeries_hasProd_outside S hS η x w z hx hw hz).unique he'
'''),
    ('PrincipalSlotEstimate', 'principal_correction_defect_descB', r'''
theorem principal_correction_defect_descB {Q : ℝ} {A η s : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 30001/48000 ≤ s.re) :
    ‖unramifiedClosed Q A η 1 s 1 (1 / 6) - 1‖ ≤ 1 / 2 :=
  Bridge.DescentBGlobalCont.unramifiedClosed_defect_half Q A η s 1 (1 / 6) hQ hA hη (by linarith)
    (by norm_num) (by norm_num)
'''),
    ('PrincipalSlotEstimate', 'region_correction_defect_descB', r'''
theorem region_correction_defect_descB {Q : ℝ} {A η s w z : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 30001/48000 ≤ s.re)
    (hw : 19 / 20 ≤ w.re) (hz : 33 / 200 ≤ z.re) :
    ‖unramifiedClosed Q A η 1 s w z - 1‖ ≤ 1 / 2 :=
  Bridge.DescentBGlobalCont.unramifiedClosed_defect_half Q A η s w z hQ hA hη (by linarith)
    (by linarith) (by linarith)
'''),
    ('Detector/FiniteProductBounds', 'correction_lower_bound_descB', r'''
theorem correction_lower_bound_descB (η : Character) (S : Finset Id) (hS : CorrectionTail_descB S)
    (P : PrimeIdeal) (hP : P.val ∉ S) (x w z : ℂ)
    (hx : 30001/48000 ≤ x.re) (hw : 9/10 ≤ w.re) (hz : 4/25 ≤ z.re) :
    1/2 ≤ ‖idealClosedCorrection η P x w z‖ :=
  Bridge.DescentBGlobalCont.local_lower η P (by exact_mod_cast hS.norm_four P hP)
    (Bridge.DescentBGlobalCont.resDefect_le_sixth hS.residual_small ⟨P,hP⟩) x w z (by linarith) hw hz
'''),
    ('Detector/FiniteProductBounds', 'global_norm_bound_descB', r'''
lemma global_norm_bound_descB (η : Character) (S : Finset Id) (hS : CorrectionTail_descB S)
    (x w z : ℂ) (hx : 30001/48000 ≤ x.re) (hw : 9/10 ≤ w.re) (hz : 4/25 ≤ z.re) :
    ‖globalClosedCorrection_descB η S x w z‖ ≤
      (3/2)*motiveConst_descB S η*height (x.im+z.im)^motiveDeg_descB S η :=
  globalClosedCorrection_bound_descB η S hS x w z hx hw hz
'''),
    ('Detector/FiniteProductBounds', 'combined_slot_bound_descB', r'''
theorem combined_slot_bound_descB {ι : Type*} (η : Character) (S : Finset Id) (hS : CorrectionTail_descB S)
    (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ)
    (hT : ∀ j ∈ J, ∀ P ∈ T j, P.val ∉ S) (x w z : ℂ) (Bx Bz : ℝ)
    (hx : x.re ∈ Icc (30001/48000) Bx) (hw : 19/20 ≤ w.re) (hz : z.re ∈ Icc (33/200) Bz) :
    ‖globalClosedCorrection_descB η S x w z * slotMultiplier η J T b x w z‖ ≤
      ((3/2)*motiveConst_descB S η*height (x.im+z.im)^motiveDeg_descB S η)*slotBound J T b Bx Bz := by
  rw [norm_mul]
  exact mul_le_mul (global_norm_bound_descB η S hS x w z hx.1 (by linarith) (by linarith [hz.1]))
    (slot_norm_bound_descB η S hS J T b hT x w z Bx Bz hx hw hz) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (Bridge.DescentBGlobalCont.motiveConst_nonneg S η))
      (pow_nonneg (height_pos _).le _))
'''),
    ('Detector/FiniteProductBounds', 'source_w_boundary_descB', r'''
theorem source_w_boundary_descB {ι : Type*} (η : Character) (S : Finset Id) (hS : SourceExclusions_descB S)
    (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ)
    (hT : ∀ j ∈ J, ∀ P ∈ T j, P.val ∉ S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a1 b1 : ℝ) (ha1 : 0< a1)
    (hW1 : Function.support W1 ⊆ Icc a1 b1)
    (M : Ideal HeckeFamily.O) [NeZero M] (X Y Z : ℝ) (hY : 0< Y)
    (s z : ℂ) (hs : 30001/48000 ≤ s.re) (hz : 33/200 ≤ z.re)
    (hEta : LFunction (η.excludePrimes S hS.prime) s ≠ 0)
    {cw : ℝ} (hcw : 1< cw) :
    BoundaryControl (fun w => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection_descB η S s) (slotMultiplier η J T b s) w z *
        LFunction (fixedPrincipal M) w) (19/20) cw := by
  apply PrincipalMellinGrowth.source_w_boundary W0 W1 a1 b1 ha1 hW1 M X Y Z hY
    (η.excludePrimes S hS.prime) s z hEta (globalClosedCorrection_descB η S s) (slotMultiplier η J T b s)
    (AH := ((3/2)*motiveConst_descB S η*height (s.im+z.im)^motiveDeg_descB S η)*slotBound J T b s.re z.re) hcw
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Bridge.DescentBGlobalCont.motiveConst_nonneg S η))
      (pow_nonneg (height_pos _).le _)) (slotBound_nonneg J T b _ _)) 0
  · exact (combined_slot_analytic_w_descB η S hS.tail J T b hT s z hs (by linarith)).continuousOn.mono
      (by intro w hw; change (9/10:ℝ)< w.re; linarith [hw.1])
  · intro x hx t _
    simpa only [pow_zero,mul_one] using combined_slot_bound_descB η S hS.tail J T b hT s
      ((x : ℂ)+t*I) z s.re z.re ⟨hs,le_rfl⟩ (by simpa using hx.1) ⟨hz,le_rfl⟩
'''),
    ('Detector/FiniteProductBounds', 'combined_slot_bound_sharp_descB', r'''
theorem combined_slot_bound_sharp_descB {ι : Type*} (η : Character) (S : Finset Id) (hS : CorrectionTail_descB S)
    (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℝ) (Pmin : ℝ)
    (hPmin : 480 ≤ Pmin) (hb : ∀j∈J,∀P∈T j,0≤ b j P)
    (hQ : ∀j∈J,∀P∈T j,Pmin≤(Ideal.absNorm P.val : ℝ))
    (hη : ∀j∈J,∀P∈T j,‖idealCoeff η P.val‖=1) (s w z : ℂ)
    (hs : 30001/48000≤ s.re) (hw : 19/20≤ w.re) (hz : 33/200≤ z.re) :
    ‖globalClosedCorrection_descB η S s w z * slotMultiplier η J T (fun j P => (b j P : ℂ)) s w z‖ ≤
      ((3/2)*motiveConst_descB S η*height (s.im+z.im)^motiveDeg_descB S η) *
        ∏ j ∈ J, (1+1440*Pmin^(-(23/200 : ℝ))) *
        ∑ P ∈ T j, b j P*(Ideal.absNorm P.val : ℝ)^(z.re-1) := by
  rw [norm_mul]
  exact mul_le_mul (global_norm_bound_descB η S hS s w z hs (by linarith) (by linarith))
    (slot_norm_bound_sharp_descB η J T b Pmin hPmin hb hQ hη s w z hs hw hz) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (Bridge.DescentBGlobalCont.motiveConst_nonneg S η))
      (pow_nonneg (height_pos _).le _))
'''),
    ('Detector/PrincipalContours', 'arithmetic_onLines_bound_of_gaps_descB', r'''
lemma arithmetic_onLines_bound_of_gaps_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (X Y Z a Bs Bz cw σ ξ υ C : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hσ : σ∈Icc a Bs) (hξ : ξ∈Icc (33/200 : ℝ) Bz)
    (hcw : 1< cw) (hυ : υ∈Icc (19/20 : ℝ) cw) (δw δz : ℝ) (hdw : 0<δw) (hdz : 0<δz)
    (hC : 0≤ C) (hR : ∀s : ℂ, a≤ s.re → ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) s‖≤ C*(1+|s.im|^2))
    (p : HeightSpace)
    (hwgap : δw≤‖((υ:ℂ)+p.2*I)-1‖) (hzgap : δz≤‖6*((ξ:ℂ)+p.1.2*I)-1‖) :
    ‖arithmeticMultiplier_descB η S hS.prime J T b X Y Z ((σ:ℂ)+p.1.1*I)
      ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)‖≤
      arithmeticAmplitude S J T b X Y Z a Bs Bz cw (C*motiveConst_descB S η) δw δz *
        jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  have hx := cpow_le_scaleBound hX (1/2-((ξ:ℂ)+p.1.2*I))
    (show (1/2-((ξ:ℂ)+p.1.2*I) : ℂ).re∈Icc (1/2-Bz) (1/2-33/200) by
      simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,add_zero]
      norm_num only [show (1/2:ℂ).re=1/2 by norm_num]
      constructor <;> linarith [hξ.1,hξ.2])
  have hz := cpow_le_scaleBound hZ (((σ:ℂ)+p.1.1*I)+((ξ:ℂ)+p.1.2*I)-1)
    (show ((((σ:ℂ)+p.1.1*I)+((ξ:ℂ)+p.1.2*I)-1) : ℂ).re∈Icc (a+33/200-1) (Bs+Bz-1) by
      simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,one_re]; constructor <;> linarith [hσ.1,hσ.2,hξ.1,hξ.2])
  have hy := cpow_le_scaleBound hY (((υ:ℂ)+p.2*I)-1)
    (show (((υ:ℂ)+p.2*I)-1 : ℂ).re∈Icc (19/20-1) (cw-1) by
      simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,one_re]; constructor <;> linarith [hυ.1,hυ.2])
  have hr : ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((σ:ℂ)+p.1.1*I)‖≤ C*height p.1.1^2 := by
    apply (hR _ (by simpa using hσ.1)).trans
    simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ hC
    unfold height
    nlinarith [abs_nonneg p.1.1]
  have hh := combined_slot_bound_descB η S hS.tail J T b hT ((σ:ℂ)+p.1.1*I)
    ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I) Bs Bz
    (by simpa using And.intro (ha.trans hσ.1) hσ.2) (by simpa using hυ.1) (by simpa using hξ)
  have him : ((σ:ℂ)+p.1.1*I).im+((ξ:ℂ)+p.1.2*I).im=p.1.1+p.1.2 := by simp
  rw [him] at hh
  have hw0 : (υ:ℂ)+p.2*I≠0 := by
    intro h; have hh := congrArg Complex.re h; simp at hh; linarith [hυ.1]
  have hw1 : (υ:ℂ)+p.2*I≠1 := by
    intro h; rw [h,sub_self,norm_zero] at hwgap; linarith
  have hz0 : (6*((ξ:ℂ)+p.1.2*I) : ℂ)≠0 := by
    intro h; have hh := congrArg Complex.re h; simp at hh; linarith [hξ.1]
  have hz1 : (6*((ξ:ℂ)+p.1.2*I) : ℂ)≠1 := by
    intro h; rw [h,sub_self,norm_zero] at hzgap; linarith
  have hlz0 := LFunction_norm_le_of_poleRemoved (fixedPrincipal (∏P∈S,P)) _ hz0 hz1 _ _ hdz hzgap
    (fixed_principal_z_box_growth (∏P∈S,P) Bz ξ p.1.2 hξ)
  have hlw0 := LFunction_norm_le_of_poleRemoved (fixedPrincipal (∏P∈S,P)) _ hw0 hw1 _ _ hdw hwgap
    (fixed_principal_w_growth (∏P∈S,P) hcw hυ p.2)
  have hlz : ‖LFunction (fixedPrincipal (∏P∈S,P)) (6*((ξ:ℂ)+p.1.2*I))‖≤
      (zBoxAmplitude (∏P∈S,P) Bz/δz)*height p.1.2^3 := by convert hlz0 using 1; ring
  have hlw : ‖LFunction (fixedPrincipal (∏P∈S,P)) ((υ:ℂ)+p.2*I)‖≤
      (wAmplitude (∏P∈S,P) cw/δw)*height p.2^3 := by convert hlw0 using 1; ring
  have hp1 := (height_pos p.1.1).le
  have hp2 := (height_pos p.1.2).le
  have hp3 := (height_pos p.2).le
  have hp12 := (height_pos (p.1.1+p.1.2)).le
  have hpJ := (jointHeight_pos p.1.1 p.1.2 p.2).le
  have hsX := (scaleBound_pos X (1/2-Bz) (1/2-33/200)).le
  have hsY := (scaleBound_pos Y (19/20-1) (cw-1)).le
  have hsZ := (scaleBound_pos Z (a+33/200-1) (Bs+Bz-1)).le
  have hsl := slotBound_nonneg J T b Bs Bz
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hjm := Bridge.DescentBGlobalCont.height_add_le_joint p.1.1 p.1.2 p.2
  have hAZ := div_nonneg (zBoxAmplitude_nonneg (∏P∈S,P) Bz) hdz.le
  have hAW := div_nonneg (wAmplitude_pos (∏P∈S,P) hcw).le hdw.le
  calc
    _ = ‖(X:ℂ)^(1/2-((ξ:ℂ)+p.1.2*I))‖ *
        ‖(Z:ℂ)^(((σ:ℂ)+p.1.1*I)+((ξ:ℂ)+p.1.2*I)-1)‖ *
        ‖(Y:ℂ)^(((υ:ℂ)+p.2*I)-1)‖ *
        ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((σ:ℂ)+p.1.1*I)‖ *
        ‖globalClosedCorrection_descB η S ((σ:ℂ)+p.1.1*I) ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I) *
          slotMultiplier η J T b ((σ:ℂ)+p.1.1*I) ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)‖ *
        ‖LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))‖ *
        ‖LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)‖ := by
      simp only [arithmeticMultiplier_descB,norm_mul]
    _ ≤ scaleBound X (1/2-Bz) (1/2-33/200)*scaleBound Z (a+33/200-1) (Bs+Bz-1)*
        scaleBound Y (19/20-1) (cw-1)*(C*height p.1.1^2)*
        (((3/2)*motiveConst_descB S η*height (p.1.1+p.1.2)^motiveDeg_descB S η)*slotBound J T b Bs Bz)*
        ((zBoxAmplitude (∏P∈S,P) Bz/δz)*height p.1.2^3)*
        ((wAmplitude (∏P∈S,P) cw/δw)*height p.2^3) := by
      gcongr <;> first | positivity | exact hlz | exact hlw
    _ ≤ scaleBound X (1/2-Bz) (1/2-33/200)*scaleBound Z (a+33/200-1) (Bs+Bz-1)*
        scaleBound Y (19/20-1) (cw-1)*(C*jointHeight p.1.1 p.1.2 p.2^2)*
        (((3/2)*motiveConst_descB S η*jointHeight p.1.1 p.1.2 p.2^motiveDeg_descB S η)*slotBound J T b Bs Bz)*
        ((zBoxAmplitude (∏P∈S,P) Bz/δz)*jointHeight p.1.1 p.1.2 p.2^3)*
        ((wAmplitude (∏P∈S,P) cw/δw)*jointHeight p.1.1 p.1.2 p.2^3) := by
      gcongr <;> first | positivity | exact height_le_joint_s _ _ _ | exact height_le_joint_z _ _ _ | exact height_le_joint_w _ _ _ | exact hjm
    _ = _ := by unfold arithmeticAmplitude boxScale; ring
'''),
    ('Detector/PrincipalContours', 'arithmetic_onLines_bound_descB', r'''
lemma arithmetic_onLines_bound_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (X Y Z a Bs Bz cw σ ξ υ C : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hσ : σ∈Icc a Bs) (hξ : ξ∈Icc (33/200 : ℝ) Bz)
    (hcw : 1< cw) (hυ : υ∈Icc (19/20 : ℝ) cw) (hξ1 : 6*ξ≠1) (hυ1 : υ≠1)
    (hC : 0≤ C) (hR : ∀s : ℂ, a≤ s.re → ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) s‖≤ C*(1+|s.im|^2))
    (p : HeightSpace) :
    ‖arithmeticMultiplier_descB η S hS.prime J T b X Y Z ((σ:ℂ)+p.1.1*I)
      ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)‖≤
      arithmeticAmplitude S J T b X Y Z a Bs Bz cw (C*motiveConst_descB S η) |υ-1| |6*ξ-1| *
        jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η) := by
  apply arithmetic_onLines_bound_of_gaps_descB η S hS J T b hT X Y Z a Bs Bz cw σ ξ υ C hX hY hZ
    ha hσ hξ hcw hυ |υ-1| |6*ξ-1| (abs_pos.mpr (sub_ne_zero.mpr hυ1))
    (abs_pos.mpr (sub_ne_zero.mpr hξ1)) hC hR p
  · exact pole_distance_vertical 1 υ p.2
  · simpa using Complex.abs_re_le_norm (6*((ξ:ℂ)+p.1.2*I)-1)
'''),
    ('Detector/PrincipalContours', 'continued_source_joint_integrable_descB', r'''
theorem continued_source_joint_integrable_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξ υ cw : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hβ : HeckeZeroSupremum.beta< a) (hξ : 33/200≤ξ)
    (hcw : 1< cw) (hυ : υ∈Icc (19/20 : ℝ) cw) (hξ1 : 6*ξ≠1) (hυ1 : υ≠1) :
    Integrable (fun p : HeightSpace =>
      continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z ((a:ℂ)+p.1.1*I)
        ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I) *
      LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I)) *
      LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)) heightMeasure := by
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound (η.excludePrimes S hS.prime) a hβ
  have hi := profile_arithmetic_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 a ξ υ
    (by linarith) (fun p : HeightSpace => arithmeticMultiplier_descB η S hS.prime J T b X Y Z
      ((a:ℂ)+p.1.1*I) ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I))
    (arithmetic_onLines_measurable_descB η S hS.prime J T b X Y Z a ξ υ hX hY hZ hβ
      (by linarith) hξ1 (by linarith [hυ.1]) hυ1).aestronglyMeasurable
    (arithmeticAmplitude S J T b X Y Z a a ξ cw (C*motiveConst_descB S η) |υ-1| |6*ξ-1|)
    (8+motiveDeg_descB S η)
    (arithmetic_onLines_bound_descB η S hS J T b hT X Y Z a a ξ cw a ξ υ C hX hY hZ ha
      ⟨le_rfl,le_rfl⟩ ⟨hξ,le_rfl⟩ hcw hυ hξ1 hυ1 hC hR)
  apply hi.congr
  exact Eventually.of_forall (fun p => arithmetic_profile_eq_source_descB η S hS.prime J T b W0 W1 X Y Z _ _ _)
'''),
    ('Detector/PrincipalContours', 'continued_source_slices_descB', r'''
theorem continued_source_slices_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξ υ cw : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hβ : HeckeZeroSupremum.beta< a) (hξ : 33/200≤ξ)
    (hcw : 1< cw) (hυ : υ∈Icc (19/20 : ℝ) cw) (hξ1 : 6*ξ≠1) (hυ1 : υ≠1) (N : ℕ) :
    ∃ C K : ℝ, 0≤ C ∧ 0< K ∧ ∀axis : SliceAxis,∀R : ℝ,
      let F := fun p : HeightSpace =>
        continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z ((a:ℂ)+p.1.1*I)
          ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I) *
        LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I)) *
        LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)
      Integrable (fun q : ℝ×ℝ => F (sliceMap axis R q)) (volume.prod volume) ∧
      (∫q : ℝ×ℝ,‖F (sliceMap axis R q)‖ ∂volume.prod volume)≤
        arithmeticAmplitude S J T b X Y Z a a ξ cw C |υ-1| |6*ξ-1| *K/height R^N := by
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound (η.excludePrimes S hS.prime) a hβ
  obtain ⟨K,hK,hk⟩ := profile_arithmetic_slices W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    a a ξ ξ υ υ (by linarith) (8+motiveDeg_descB S η) N
  have hCM : 0≤ C*motiveConst_descB S η := mul_nonneg hC (Bridge.DescentBGlobalCont.motiveConst_nonneg S η)
  refine ⟨C*motiveConst_descB S η,K,hCM,hK,?_⟩
  intro axis R
  let G : HeightSpace → ℂ := fun p => arithmeticMultiplier_descB η S hS.prime J T b X Y Z
    ((a:ℂ)+p.1.1*I) ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)
  have hm := arithmetic_onLines_measurable_descB η S hS.prime J T b X Y Z a ξ υ hX hY hZ hβ
    (by linarith) hξ1 (by linarith [hυ.1]) hυ1
  have hbound := arithmetic_onLines_bound_descB η S hS J T b hT X Y Z a a ξ cw a ξ υ C hX hY hZ ha
    ⟨le_rfl,le_rfl⟩ ⟨hξ,le_rfl⟩ hcw hυ hξ1 hυ1 hC hR
  have hh := hk a ⟨le_rfl,le_rfl⟩ ξ ⟨le_rfl,le_rfl⟩ υ ⟨le_rfl,le_rfl⟩ axis R
    (arithmeticAmplitude S J T b X Y Z a a ξ cw (C*motiveConst_descB S η) |υ-1| |6*ξ-1|)
    (arithmeticAmplitude_nonneg S hS.prime J T b X Y Z a a ξ cw (C*motiveConst_descB S η) _ _ hcw hCM
      (abs_nonneg _) (abs_nonneg _))
    (fun q => G (sliceMap axis R q)) ((hm.comp (sliceMap_continuous axis R).measurable).aestronglyMeasurable)
    (fun q => hbound (sliceMap axis R q))
  simpa only [G,onLines,arithmetic_profile_eq_source_descB] using hh
'''),
    ('Detector/PrincipalContours', 'source_z_boundary_any_descB', r'''
theorem source_z_boundary_any_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 : ℝ) (ha0 : 0< a0)
    (hW0 : Function.support W0⊆Icc a0 b0) (X Y Z : ℝ) (hX : 0< X) (hZ : 0< Z)
    (s : ℂ) (hs : 30001/48000≤ s.re) (hη : LFunction (η.excludePrimes S hS.prime) s≠0)
    {e : ℝ} (he : 0< e) :
    BoundaryControl (fun z => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection_descB η S s) (slotMultiplier η J T b s) 1 z *
      LFunction (fixedSourcePrincipal S hS.prime) (6*z)) (33/200) (1/6+e) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  apply ProbeMellinBoundary.source_z_boundary W0 W1 a0 b0 ha0 hW0 (∏P∈S,P)
    X Y Z hX hZ (η.excludePrimes S hS.prime) s hη
    (globalClosedCorrection_descB η S s) (slotMultiplier η J T b s)
    (AH := ((3/2)*motiveConst_descB S η*height s.im^motiveDeg_descB S η)*slotBound J T b s.re (1/6+e))
    (AL := zBoxAmplitude (∏P∈S,P) (1/6+e))
    he (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Bridge.DescentBGlobalCont.motiveConst_nonneg S η))
      (pow_nonneg (height_pos _).le _)) (slotBound_nonneg J T b _ _))
    (zBoxAmplitude_nonneg _ _) (motiveDeg_descB S η) 3
  · exact (combined_slot_analytic_z_descB η S hS.tail J T b hT s 1 hs (by norm_num)).continuousOn.mono
      (by intro z hz; change (4/25:ℝ)< z.re; linarith [hz.1])
  · intro x hx t _
    have h := combined_slot_bound_descB η S hS.tail J T b hT s
      1 ((x:ℂ)+t*I) s.re (1/6+e) ⟨hs,le_rfl⟩ (by norm_num) (by simpa using hx)
    have him : s.im+((x:ℂ)+t*I).im=s.im+t := by simp
    rw [him] at h
    have hp : height (s.im+t)^motiveDeg_descB S η≤ height s.im^motiveDeg_descB S η*height t^motiveDeg_descB S η := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (height_pos _).le (Bridge.DescentBGlobalCont.height_add_le _ _) _
    have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
    have hsl := slotBound_nonneg J T b s.re (1/6+e)
    calc _ ≤ _ := h
      _ ≤ ((3/2)*motiveConst_descB S η*(height s.im^motiveDeg_descB S η*height t^motiveDeg_descB S η))*
          slotBound J T b s.re (1/6+e) := by gcongr
      _ = _ := by ring
  · intro x hx t _
    exact fixed_principal_z_box_growth (∏P∈S,P) (1/6+e) x t hx
'''),
    ('Detector/PrincipalContours', 'residue_arithmetic_bound_descB', r'''
lemma residue_arithmetic_bound_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (X Z a ξ C : ℝ) (hX : 0< X) (hZ : 0< Z) (ha : 30001/48000≤ a) (hξ : 33/200≤ξ) (hξ1 : 6*ξ≠1)
    (hC : 0≤ C) (hR : ∀s : ℂ,a≤ s.re→‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) s‖≤ C*(1+|s.im|^2))
    (q : ℝ×ℝ) :
    ‖residueArithmetic_descB η S hS.prime J T b X Z ((a:ℂ)+q.1*I) ((ξ:ℂ)+q.2*I)‖≤
      residueAmplitude S J T b X Z a ξ (C*motiveConst_descB S η)*jointHeight q.1 q.2 0^(5+motiveDeg_descB S η) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  have hr : ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((a:ℂ)+q.1*I)‖≤ C*height q.1^2 := by
    apply (hR _ (by simp)).trans
    simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ hC
    unfold height
    nlinarith [abs_nonneg q.1]
  have hh := combined_slot_bound_descB η S hS.tail J T b hT ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I) a ξ
    (by simpa using ha) (by norm_num) (by simpa using hξ)
  have him : ((a:ℂ)+q.1*I).im+((ξ:ℂ)+q.2*I).im=q.1+q.2 := by simp
  rw [him] at hh
  have hL := fixed_principal_z_bound (∏P∈S,P) ξ ξ q.2 ⟨hξ,le_rfl⟩ hξ1
  have hX0 := (Real.rpow_pos_of_pos hX (1/2-ξ)).le
  have hZ0 := (Real.rpow_pos_of_pos hZ (a+ξ-1)).le
  have hsl := slotBound_nonneg J T b a ξ
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hA := div_nonneg (zBoxAmplitude_nonneg (∏P∈S,P) ξ) (abs_nonneg (6*ξ-1))
  have hq1 := (height_pos q.1).le
  have hq2 := (height_pos q.2).le
  have hq12 := (height_pos (q.1+q.2)).le
  have hqJ := (jointHeight_pos q.1 q.2 0).le
  have hjm := Bridge.DescentBGlobalCont.height_add_le_joint q.1 q.2 0
  calc
    _ = X^(1/2-ξ)*Z^(a+ξ-1)*
        ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((a:ℂ)+q.1*I)‖ *
        ‖globalClosedCorrection_descB η S ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I)*
          slotMultiplier η J T b ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I)‖ *
        ‖LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))‖ := by
      simp only [residueArithmetic_descB,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX,
        Complex.norm_cpow_eq_rpow_re_of_pos hZ]
      norm_num
    _ ≤ X^(1/2-ξ)*Z^(a+ξ-1)*(C*height q.1^2)*
        (((3/2)*motiveConst_descB S η*height (q.1+q.2)^motiveDeg_descB S η)*slotBound J T b a ξ)*
        ((zBoxAmplitude (∏P∈S,P) ξ/|6*ξ-1|)*height q.2^3) := by
      gcongr
      first | positivity | exact hL
    _ ≤ X^(1/2-ξ)*Z^(a+ξ-1)*(C*jointHeight q.1 q.2 0^2)*
        (((3/2)*motiveConst_descB S η*jointHeight q.1 q.2 0^motiveDeg_descB S η)*slotBound J T b a ξ)*
        ((zBoxAmplitude (∏P∈S,P) ξ/|6*ξ-1|)*jointHeight q.1 q.2 0^3) := by
      gcongr <;> first | positivity | exact height_le_joint_s _ _ _ | exact height_le_joint_z _ _ _ | exact hjm
    _ = _ := by unfold residueAmplitude; ring
'''),
    ('Detector/PrincipalContours', 'continued_residue_pair_integrable_descB', r'''
theorem continued_residue_pair_integrable_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξ : ℝ) (hX : 0< X) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hβ : HeckeZeroSupremum.beta< a) (hξ : 33/200≤ξ) (hξ1 : 6*ξ≠1) :
    Integrable (fun q : ℝ×ℝ => continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z
      ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I)*
        LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))) (volume.prod volume) := by
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound (η.excludePrimes S hS.prime) a hβ
  obtain ⟨K,hK,hk⟩ := profile_arithmetic_slices W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    a a ξ ξ 1 1 (by linarith) (5+motiveDeg_descB S η) 0
  have hm := residue_arithmetic_measurable_descB η S hS.prime J T b X Z a ξ hX hZ hβ (by linarith) hξ1
  have hb := residue_arithmetic_bound_descB η S hS J T b hT X Z a ξ C hX hZ ha hξ hξ1 hC hR
  have hCM : 0≤ C*motiveConst_descB S η := mul_nonneg hC (Bridge.DescentBGlobalCont.motiveConst_nonneg S η)
  have hh := (hk a ⟨le_rfl,le_rfl⟩ ξ ⟨le_rfl,le_rfl⟩ 1 ⟨le_rfl,le_rfl⟩ .w 0
    (residueAmplitude S J T b X Z a ξ (C*motiveConst_descB S η))
    (residueAmplitude_nonneg S hS.prime J T b X Z a ξ (C*motiveConst_descB S η) hX.le hZ.le hCM)
    (fun q : ℝ×ℝ => residueArithmetic_descB η S hS.prime J T b X Z ((a:ℂ)+q.1*I) ((ξ:ℂ)+q.2*I))
    hm.aestronglyMeasurable hb).1
  apply hh.congr
  apply Eventually.of_forall
  intro q
  simpa only [sliceMap,onLines,ofReal_one,ofReal_zero,zero_mul,add_zero] using
    residue_profile_eq_source_descB η S hS.prime J T b W0 W1 X Y Z ((a:ℂ)+q.1*I) ((ξ:ℂ)+q.2*I)
'''),
    ('Detector/PrincipalTransport', 'principal_box_majorant_descB', r'''
theorem principal_box_majorant_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξlo : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000≤ a) (hβ : HeckeZeroSupremum.beta< a) (hξlo : 1/6<ξlo) :
    ∃ A : ℝ,0≤ A ∧ ∀σ∈Icc a 3,∀ξ∈Icc ξlo 2,∀p : HeightSpace,
      ‖continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z
        ((σ:ℂ)+p.1.1*I) ((3:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)*
        LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))*
        LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+p.2*I)‖≤
          A*jointEnvelope (8+motiveDeg_descB S η) p := by
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound
    (η.excludePrimes S hS.prime) a hβ
  obtain ⟨D,hD,hd⟩ := ProbeRadialMellin.radial_mellin_strip_decay W0 a0 b0 ha0 hW0 ξlo 2
    (by linarith) (8+motiveDeg_descB S η+2)
  obtain ⟨E,hE,he⟩ := CubicReflectionKernel.compact_source_mellin_strip_decay W1 a1 b1 ha1 hW1
    (W1.smooth ⊤) 3 3 (8+motiveDeg_descB S η+2)
  let A := arithmeticAmplitude S J T b X Y Z a 3 2 3 (C*motiveConst_descB S η) 2 (6*ξlo-1)
  let B := realGaussianBound a 3 ξlo 2*2^(8+motiveDeg_descB S η)*D*E
  have hA : 0≤ A := arithmeticAmplitude_nonneg S hS.prime J T b X Y Z a 3 2 3 (C*motiveConst_descB S η) 2 (6*ξlo-1)
    (by norm_num) (mul_nonneg hC (Bridge.DescentBGlobalCont.motiveConst_nonneg S η)) (by norm_num) (by linarith)
  have hB : 0≤ B := by dsimp [B]; have := (realGaussianBound_pos a 3 ξlo 2).le; positivity
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro σ hσ ξ hξ p
  have hξ' : ξ∈Icc (33/200 : ℝ) 2 := ⟨by linarith [hξ.1],hξ.2⟩
  have hw : (2:ℝ)≤‖((3:ℂ)+p.2*I)-1‖ := by
    convert pole_distance_vertical 1 3 p.2 using 1; norm_num
  have hz : 6*ξlo-1≤‖6*((ξ:ℂ)+p.1.2*I)-1‖ := by
    have h := Complex.abs_re_le_norm (6*((ξ:ℂ)+p.1.2*I)-1)
    have hh : 0≤6*ξ-1 := by linarith [hξ.1]
    simp only [sub_re,mul_re,ofReal_re,ofReal_im,add_re,I_re,I_im,mul_zero,
      zero_mul,sub_zero,add_zero,one_re] at h
    norm_num only [show (6:ℂ).re=6 by norm_num,show (6:ℂ).im=0 by norm_num,zero_mul,sub_zero] at h
    rw [abs_of_nonneg hh] at h
    exact le_trans (by linarith [hξ.1]) h
  have hb := arithmetic_onLines_bound_of_gaps_descB η S hS J T b hT X Y Z a 3 2 3 σ ξ 3 C
    hX hY hZ ha hσ hξ' (by norm_num) (by norm_num) 2 (6*ξlo-1)
    (by norm_num) (by linarith) hC hR p hw hz
  have hp := profile_moment_majorant W0 W1 (8+motiveDeg_descB S η) hσ hξ hD.le hE.le (hd ξ hξ)
    (he 3 ⟨le_rfl,le_rfl⟩) p
  rw [←arithmetic_profile_eq_source_descB,norm_mul]
  calc
    _ ≤ (A*jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η))*‖profile W0 W1
        ((σ:ℂ)+p.1.1*I) ((3:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = A*(jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η)*‖onLines W0 W1 σ ξ 3 p‖) := by
      simp only [onLines,ofReal_ofNat]; ring
    _ ≤ A*(B*jointEnvelope (8+motiveDeg_descB S η) p) := mul_le_mul_of_nonneg_left hp hA
    _ = _ := by ring
'''),
    ('Detector/PrincipalTransport', 'continued_x_shift_descB', r'''
theorem continued_x_shift_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : SourceExclusions_descB S) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξ : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z)
    (ha : 30001/48000< a) (ha3 : a≤3) (hβ : HeckeZeroSupremum.beta< a)
    (hξ : 1/6<ξ) (hξ2 : ξ≤2) (v u : ℝ) :
    verticalIntegral a (fun s => continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z
      s ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+v*I))*
        LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+u*I)) =
    verticalIntegral 3 (fun s => continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z
      s ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+v*I))*
        LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+u*I)) := by
  obtain ⟨A,hA,hb⟩ := principal_box_majorant_descB η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a ξ hX hY hZ ha.le hβ hξ
  have hh := continued_source_differentiable_strip_descB η S hS J T b hT W0 W1 X Y Z hZ
    ((3:ℂ)+u*I) ((ξ:ℂ)+v*I) (by norm_num) (by simpa using (show (4/25:ℝ)≤ξ by linarith)) ha hβ
    (c:=3)
  apply verticalIntegral_eq_of_shifted_gaussian _ (8+motiveDeg_descB S η) v ha3
    ((hh.mul_const _).mul_const _) (A:=A*cauchy v*cauchy u)
  intro σ hσ t
  have h := hb σ hσ ξ ⟨le_rfl,hξ2⟩ ((t,v),u)
  simpa only [jointEnvelope,Prod.fst,Prod.snd,mul_assoc,mul_left_comm,mul_comm] using h
'''),
    ('Detector/PrincipalRemainderBounds', 'window_sharp_bound_descB', r'''
theorem window_sharp_bound_descB {ι : Type*} (η : Character) (S : Finset Id)
    (hS : CorrectionTail_descB S) (J : Finset ι) (c d B ξ : ℝ)
    (hc : 0< c) (hd : c≤ d) (hB : 0≤ B) (hξ : ξ≤1)
    (W : ι→ℝ→ℝ) (hW : ∀j∈J,∀x,0≤ W j x ∧ W j x≤ B)
    (hsupp : ∀j∈J,Function.support (W j)⊆Icc c d)
    (P : ι→ℝ) (hP : ∀j∈J,0< P j)
    (hthreshold : ∀j∈J,480≤ c*P j)
    (hmod : ∀j∈J,(Ideal.absNorm η.modulus:ℝ)< c*P j)
    (T : ι→Finset PrimeIdeal) (s w z : ℂ)
    (hs : 30001/48000≤ s.re) (hw : 19/20≤ w.re) (hz : z.re=ξ) (hzlo : 33/200≤ξ) :
    ‖globalClosedCorrection_descB η S s w z *
      windowMultiplier η J T (fun j x=>(W j x:ℂ)) P s w z‖≤
      slotConstant_descB J c d B ξ *
        ((motiveConst_descB S η*height (s.im+z.im)^motiveDeg_descB S η) * ∏j∈J,(P j)^ξ) := by
  let A (j : ι) := (T j).filter (fun p=> W j ((Ideal.absNorm p.val:ℝ)/P j)≠0)
  have hA (j : ι) (hj : j∈J) (p : PrimeIdeal) (hp : p∈A j) : c*P j≤(Ideal.absNorm p.val:ℝ) :=
    (le_div_iff₀ (hP j hj)).mp ((hsupp j hj) (Finset.mem_filter.mp hp).2).1
  have he : windowMultiplier η J T (fun j x=>(W j x:ℂ)) P s w z =
      slotMultiplier η J A (fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)) s w z := by
    unfold windowMultiplier slotMultiplier
    apply Finset.prod_congr rfl
    intro j hj
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hh : W j ((Ideal.absNorm p.val:ℝ)/P j)=0 := by
      by_contra h; exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [hh]
  rw [he]
  have h := combined_slot_bound_sharp_descB η S hS J A
    (fun j p=> W j ((Ideal.absNorm p.val:ℝ)/P j)) 480 (by norm_num)
    (fun j hj p _=>(hW j hj _).1)
    (fun j hj p hp=>(hthreshold j hj).trans (hA j hj p hp))
    (fun j hj p hp=> PrincipalSignalComparison.idealCoeff_norm_one_of_coprime η p.val p.property.ne_zero
      (PrincipalSignalComparison.prime_coprime_of_norm_gt η p (by
        exact_mod_cast (hmod j hj).trans_le (hA j hj p hp)))) s w z hs hw (by rw [hz];exact hzlo)
  apply h.trans
  simp only [hz]
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hh0 := (height_pos (s.im+z.im)).le
  calc
    _≤((3/2)*motiveConst_descB S η*height (s.im+z.im)^motiveDeg_descB S η)*
        ∏j∈J,(1+1440*(480:ℝ)^(-(23/200 : ℝ)))*((128*d*B*c^(ξ-1))*(P j)^ξ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod₀
      · intro j hj; apply mul_nonneg (by positivity);exact Finset.sum_nonneg (fun p _=> by
          exact mul_nonneg (hW j hj _).1 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      · intro j hj
        exact mul_le_mul_of_nonneg_left (active_prime_sum_bound (A j) (W j) c d B (P j) ξ
          hc hd hB (hP j hj) (hthreshold j hj) hξ (hW j hj) (hsupp j hj)) (by positivity)
    _=_ := by simp only [slotConstant_descB,Finset.prod_mul_distrib]; ring
'''),
    ('Detector/PrincipalRemainderBounds', 'continued_source_sharp_pointwise_descB', r'''
lemma continued_source_sharp_pointwise_descB (t v u : ℝ) :
    ‖continuedSourceMultiplier_descB η S hS.prime J T
      (fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)) W0 W1 X Y Z
      ((a:ℂ)+t*I) ((υ:ℂ)+u*I) ((ξ:ℂ)+v*I)‖ ≤
    scalePower X Y Z a ξ υ*(C*motiveConst_descB S η*slotConstant_descB J c d B ξ)*(∏j∈J,(P j)^ξ)*
      jointHeight t v u^(2+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ ((t,v),u)‖ := by
  have hslot := window_sharp_bound_descB η S hS.tail J c d B ξ hc hd hB hξ W hW hsupp
    P hP hthreshold hmod T ((a:ℂ)+t*I) ((υ:ℂ)+u*I) ((ξ:ℂ)+v*I)
    (by simpa using ha) (by simpa using hυ) (by simp) hzlo
  have him : ((a:ℂ)+t*I).im+((ξ:ℂ)+v*I).im=t+v := by simp
  rw [him] at hslot
  have hr : ‖HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((a:ℂ)+t*I)‖≤ C*jointHeight t v u^2 := by
    apply (hR _ (by simp)).trans
    simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ hC
    have hh := height_le_joint_s t v u
    have hh0 := height_pos t
    unfold height jointHeight at *
    nlinarith [abs_nonneg t,abs_nonneg v,abs_nonneg u]
  have hx : ‖(X:ℂ)^(1/2-((ξ:ℂ)+v*I))‖=X^(1/2-ξ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX];congr 1;simp
  have hz : ‖(Z:ℂ)^(((a:ℂ)+t*I)+((ξ:ℂ)+v*I)-1)‖=Z^(a+ξ-1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ];congr 1;simp
  have hy : ‖(Y:ℂ)^(((υ:ℂ)+u*I)-1)‖=Y^(υ-1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY];congr 1;simp
  have he : continuedSourceMultiplier_descB η S hS.prime J T
      (fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)) W0 W1 X Y Z
      ((a:ℂ)+t*I) ((υ:ℂ)+u*I) ((ξ:ℂ)+v*I) =
      (X:ℂ)^(1/2-((ξ:ℂ)+v*I))*(Z:ℂ)^(((a:ℂ)+t*I)+((ξ:ℂ)+v*I)-1)*
      (Y:ℂ)^(((υ:ℂ)+u*I)-1)*HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) ((a:ℂ)+t*I)*
      (globalClosedCorrection_descB η S ((a:ℂ)+t*I) ((υ:ℂ)+u*I) ((ξ:ℂ)+v*I)*
        windowMultiplier η J T (fun j x=>(W j x:ℂ)) P ((a:ℂ)+t*I) ((υ:ℂ)+u*I) ((ξ:ℂ)+v*I))*
      onLines W0 W1 a ξ υ ((t,v),u) := by
    unfold continuedSourceMultiplier_descB windowMultiplier onLines profile;ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,hx,hz,hy]
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hslotc := slotConstant_nonneg_descB J (ξ:=ξ) hc hd hB
  have hmass : 0≤∏j∈J,(P j)^ξ := Finset.prod_nonneg (fun j hj=> Real.rpow_nonneg (hP j hj).le _)
  have hjm := Bridge.DescentBGlobalCont.height_add_le_joint t v u
  have htv := (height_pos (t+v)).le
  have hJ := (jointHeight_pos t v u).le
  calc
    _≤ X^(1/2-ξ)*Z^(a+ξ-1)*Y^(υ-1)*(C*jointHeight t v u^2)*
      (slotConstant_descB J c d B ξ*((motiveConst_descB S η*height (t+v)^motiveDeg_descB S η)*(∏j∈J,(P j)^ξ)))*
        ‖onLines W0 W1 a ξ υ ((t,v),u)‖ := by
      gcongr
    _≤ X^(1/2-ξ)*Z^(a+ξ-1)*Y^(υ-1)*(C*jointHeight t v u^2)*
      (slotConstant_descB J c d B ξ*((motiveConst_descB S η*jointHeight t v u^motiveDeg_descB S η)*
        (∏j∈J,(P j)^ξ)))*‖onLines W0 W1 a ξ υ ((t,v),u)‖ := by
      gcongr
    _=_ := by unfold scalePower;ring
'''),
    ('Detector/PrincipalRemainderBounds', 'full_sharp_pointwise_descB', r'''
lemma full_sharp_pointwise_descB (hυhi : υ≤2) (hυ1 : υ≠1) (hξ1 : 6*ξ≠1) (p : HeightSpace) :
    ‖continuedSourceMultiplier_descB η S hS.prime J T
      (fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)) W0 W1 X Y Z
      ((a:ℂ)+p.1.1*I) ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)*
      LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))*
      LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)‖ ≤
    (C*motiveConst_descB S η*slotConstant_descB J c d B ξ*(zBoxAmplitude (∏q∈S,q) 1/|6*ξ-1|)*
      (wAmplitude (∏q∈S,q) 2/|υ-1|)) *
      (scalePower X Y Z a ξ υ*(∏j∈J,(P j)^ξ))*
      (jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ p‖) := by
  let : NeZero (∏q∈S,q) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  have h0 := continued_source_sharp_pointwise_descB η S hS J c d B ξ hc hd hB hξ W hW hsupp P hP
    hthreshold hmod T W0 W1 X Y Z a υ C hX hY hZ ha hυ hzlo hC hR p.1.1 p.1.2 p.2
  have hlz := fixed_principal_z_bound (∏q∈S,q) 1 ξ p.1.2 ⟨hzlo,hξ⟩ hξ1
  have hlw := fixed_principal_w_bound (∏q∈S,q) (by norm_num : (1:ℝ)<2) ⟨hυ,hυhi⟩ hυ1 p.2
  have hAZ := div_nonneg (zBoxAmplitude_nonneg (∏q∈S,q) 1) (abs_nonneg (6*ξ-1))
  have hAW := div_nonneg (wAmplitude_pos (∏q∈S,q) (by norm_num : (1:ℝ)<2)).le (abs_nonneg (υ-1))
  have hmass : 0≤∏j∈J,(P j)^ξ := Finset.prod_nonneg (fun j hj=> Real.rpow_nonneg (hP j hj).le _)
  have hslot := slotConstant_nonneg_descB J (ξ:=ξ) hc hd hB
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hs := scalePower_nonneg (a:=a) (ξ:=ξ) (υ:=υ) hX.le hY.le hZ.le
  have ht := (height_pos p.1.1).le
  have hv := (height_pos p.1.2).le
  have hu := (height_pos p.2).le
  have hj := (jointHeight_pos p.1.1 p.1.2 p.2).le
  rw [norm_mul,norm_mul]
  calc
    _≤(scalePower X Y Z a ξ υ*(C*motiveConst_descB S η*slotConstant_descB J c d B ξ)*(∏j∈J,(P j)^ξ)*
      jointHeight p.1.1 p.1.2 p.2^(2+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ p‖)*
      ((zBoxAmplitude (∏q∈S,q) 1/|6*ξ-1|)*height p.1.2^3)*
      ((wAmplitude (∏q∈S,q) 2/|υ-1|)*height p.2^3) := by
      gcongr <;> first | positivity | exact h0 | exact hlz | exact hlw
    _≤(scalePower X Y Z a ξ υ*(C*motiveConst_descB S η*slotConstant_descB J c d B ξ)*(∏j∈J,(P j)^ξ)*
      jointHeight p.1.1 p.1.2 p.2^(2+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ p‖)*
      ((zBoxAmplitude (∏q∈S,q) 1/|6*ξ-1|)*jointHeight p.1.1 p.1.2 p.2^3)*
      ((wAmplitude (∏q∈S,q) 2/|υ-1|)*jointHeight p.1.1 p.1.2 p.2^3) := by
      have hs := scalePower_nonneg (a:=a) (ξ:=ξ) (υ:=υ) hX.le hY.le hZ.le
      gcongr <;> first | positivity | exact height_le_joint_z _ _ _ | exact height_le_joint_w _ _ _
    _=_ := by ring
'''),
    ('Detector/PrincipalRemainderBounds', 'residue_sharp_pointwise_descB', r'''
lemma residue_sharp_pointwise_descB (hξ1 : 6*ξ≠1) (q : ℝ×ℝ) :
    ‖continuedSourceMultiplier_descB η S hS.prime J T
      (fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)) W0 W1 X Y Z
      ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I)*
      LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))‖ ≤
    (C*motiveConst_descB S η*slotConstant_descB J c d B ξ*(zBoxAmplitude (∏p∈S,p) 1/|6*ξ-1|)) *
      (scalePower X Y Z a ξ 1*(∏j∈J,(P j)^ξ))*
      (jointHeight q.1 q.2 0^(5+motiveDeg_descB S η)*‖onLines W0 W1 a ξ 1 ((q.1,q.2),0)‖) := by
  let : NeZero (∏p∈S,p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  have h0 := continued_source_sharp_pointwise_descB η S hS J c d B ξ hc hd hB hξ W hW hsupp P hP
    hthreshold hmod T W0 W1 X Y Z a 1 C hX hY hZ ha (by norm_num) hzlo hC hR q.1 q.2 0
  simp only [ofReal_one,ofReal_zero,zero_mul,add_zero] at h0
  have hlz := fixed_principal_z_bound (∏p∈S,p) 1 ξ q.2 ⟨hzlo,hξ⟩ hξ1
  have hAZ := div_nonneg (zBoxAmplitude_nonneg (∏p∈S,p) 1) (abs_nonneg (6*ξ-1))
  have hmass : 0≤∏j∈J,(P j)^ξ := Finset.prod_nonneg (fun j hj=> Real.rpow_nonneg (hP j hj).le _)
  have hslot := slotConstant_nonneg_descB J (ξ:=ξ) hc hd hB
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hs := scalePower_nonneg (a:=a) (ξ:=ξ) (υ:=1) hX.le hY.le hZ.le
  have hv := (height_pos q.2).le
  have hjq := (jointHeight_pos q.1 q.2 0).le
  rw [norm_mul]
  calc
    _≤(scalePower X Y Z a ξ 1*(C*motiveConst_descB S η*slotConstant_descB J c d B ξ)*(∏j∈J,(P j)^ξ)*
      jointHeight q.1 q.2 0^(2+motiveDeg_descB S η)*‖onLines W0 W1 a ξ 1 ((q.1,q.2),0)‖)*
      ((zBoxAmplitude (∏p∈S,p) 1/|6*ξ-1|)*height q.2^3) := by
      gcongr ; first | positivity | exact h0 | exact hlz
    _≤(scalePower X Y Z a ξ 1*(C*motiveConst_descB S η*slotConstant_descB J c d B ξ)*(∏j∈J,(P j)^ξ)*
      jointHeight q.1 q.2 0^(2+motiveDeg_descB S η)*‖onLines W0 W1 a ξ 1 ((q.1,q.2),0)‖)*
      ((zBoxAmplitude (∏p∈S,p) 1/|6*ξ-1|)*jointHeight q.1 q.2 0^3) := by
      gcongr ; first | positivity | exact height_le_joint_z _ _ _
    _=_ := by ring
'''),
    ('Detector/PrincipalRemainderBounds', 'full_scale_bound_descB', r'''
theorem full_scale_bound_descB (υ : ℝ) (hυ : υ∈Icc (19/20:ℝ) 2) (hυ1 : υ≠1) :
    ∃K : ℝ,0< K ∧ ∀(W : ι→ℝ→ℝ),
    (∀j∈J,∀x,0≤ W j x ∧ W j x≤ B) →
    (∀j∈J,Function.support (W j)⊆Icc c d) → ∀P : ι→ℝ,
    (∀j∈J,0< P j) → (∀j∈J,480≤ c*P j) →
    (∀j∈J,(Ideal.absNorm η.modulus:ℝ)< c*P j) → ∀T : ι→Finset PrimeIdeal,
    (∀j∈J,∀p∈T j,p.val∉S) → ∀X Y Z : ℝ,0< X→0< Y→0< Z→
    let F := fun p : HeightSpace =>
      sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) ((a:ℂ)+p.1.1*I)
        (globalClosedCorrection_descB η S ((a:ℂ)+p.1.1*I))
        (windowMultiplier η J T (fun j x=>(W j x:ℂ)) P ((a:ℂ)+p.1.1*I))
        ((υ:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)*
      LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))*
      LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)
    Integrable F heightMeasure ∧
      (∫p,‖F p‖ ∂heightMeasure)≤ K/(|6*ξ-1| *|υ-1|)*
        (scalePower X Y Z a ξ υ*(∏j∈J,(P j)^ξ)) := by
  let : NeZero (∏q∈S,q) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound (η.excludePrimes S hS.prime) a hβ
  obtain ⟨D,hD,hprofile⟩ := profile_uniform_moments W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (30001/48000) 2 (33/200) 1 (19/20) 2 (by norm_num) (8+motiveDeg_descB S η)
  let K := C*motiveConst_descB S η*slotConstant_descB J c d B ξ*zBoxAmplitude (∏q∈S,q) 1*wAmplitude (∏q∈S,q) 2*D
  have hslot := slotConstant_nonneg_descB J (ξ:=ξ) hc hd hB
  have hZA := zBoxAmplitude_nonneg (∏q∈S,q) 1
  have hWA := (wAmplitude_pos (∏q∈S,q) (by norm_num : (1:ℝ)<2)).le
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hK : 0≤ K := by dsimp [K];positivity
  refine ⟨K+1,by positivity,?_⟩
  intro W hW hsupp P hP hthreshold hmod T hT X Y Z hX hY hZ
  dsimp only
  let b : ι→PrimeIdeal→ℂ := fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)
  have hi := ProbePrincipalContours.continued_source_joint_integrable_descB η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a ξ υ 2 hX hY hZ ha.1 hβ hξ.1 (by norm_num) hυ hξ1 hυ1
  have hae := continued_joint_ae_raw_descB η S hS.prime J T b W0 W1 X Y Z a ξ υ
  have hae' := (hae.mul (EventuallyEq.rfl (f:=fun p : HeightSpace=>
    LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))))).mul
    (EventuallyEq.rfl (f:=fun p : HeightSpace=> LFunction (fixedSourcePrincipal S hS.prime) ((υ:ℂ)+p.2*I)))
  refine ⟨hi.congr hae',?_⟩
  refine (integral_congr_ae (hae'.fun_comp norm)).symm.le.trans ?_
  let A := C*motiveConst_descB S η*slotConstant_descB J c d B ξ*(zBoxAmplitude (∏q∈S,q) 1/|6*ξ-1|)*(wAmplitude (∏q∈S,q) 2/|υ-1|)
  let E := scalePower X Y Z a ξ υ*(∏j∈J,(P j)^ξ)
  have hA : 0≤ A := by dsimp [A];positivity
  have hE : 0≤ E := mul_nonneg (scalePower_nonneg hX.le hY.le hZ.le)
    (Finset.prod_nonneg (fun j hj=> Real.rpow_nonneg (hP j hj).le _))
  have hp := hprofile a ha ξ hξ υ hυ
  calc
    _≤∫p : HeightSpace,A*E*(jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ p‖) ∂heightMeasure := by
      apply integral_mono hi.norm (hp.1.const_mul (A*E))
      intro p
      exact full_sharp_pointwise_descB η S hS J c d B ξ hc hd hB hξ.2 W hW hsupp P hP hthreshold
        hmod T W0 W1 X Y Z a υ C hX hY hZ ha.1 hυ.1 hξ.1 hC hR hυ.2 hυ1 hξ1 p
    _=A*E*(∫p : HeightSpace,jointHeight p.1.1 p.1.2 p.2^(8+motiveDeg_descB S η)*‖onLines W0 W1 a ξ υ p‖ ∂heightMeasure) := integral_const_mul _ _
    _≤ A*E*D := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hA hE)
    _=K/(|6*ξ-1| *|υ-1|)*E := by dsimp [A,K];simp only [div_eq_mul_inv,mul_inv_rev];ring
    _≤(K+1)/(|6*ξ-1| *|υ-1|)*E := by gcongr;linarith
'''),
    ('Detector/PrincipalRemainderBounds', 'residue_scale_bound_descB', r'''
theorem residue_scale_bound_descB :
    ∃K : ℝ,0< K ∧ ∀(W : ι→ℝ→ℝ),
    (∀j∈J,∀x,0≤ W j x ∧ W j x≤ B) →
    (∀j∈J,Function.support (W j)⊆Icc c d) → ∀P : ι→ℝ,
    (∀j∈J,0< P j) → (∀j∈J,480≤ c*P j) →
    (∀j∈J,(Ideal.absNorm η.modulus:ℝ)< c*P j) → ∀T : ι→Finset PrimeIdeal,
    (∀j∈J,∀p∈T j,p.val∉S) → ∀X Y Z : ℝ,0< X→0< Y→0< Z→
    let F := fun q : ℝ×ℝ =>
      sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) ((a:ℂ)+q.1*I)
        (globalClosedCorrection_descB η S ((a:ℂ)+q.1*I))
        (windowMultiplier η J T (fun j x=>(W j x:ℂ)) P ((a:ℂ)+q.1*I))
        1 ((ξ:ℂ)+q.2*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))
    Integrable F (volume.prod volume) ∧
      (∫q,‖F q‖ ∂volume.prod volume)≤ K/|6*ξ-1| *
        (scalePower X Y Z a ξ 1*(∏j∈J,(P j)^ξ)) := by
  let : NeZero (∏p∈S,p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound (η.excludePrimes S hS.prime) a hβ
  obtain ⟨D,hD,hprofile⟩ := profile_uniform_slices W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (30001/48000) 2 (33/200) 1 1 1 (by norm_num) (5+motiveDeg_descB S η) 0
  let K := C*motiveConst_descB S η*slotConstant_descB J c d B ξ*zBoxAmplitude (∏p∈S,p) 1*D
  have hslot := slotConstant_nonneg_descB J (ξ:=ξ) hc hd hB
  have hZA := zBoxAmplitude_nonneg (∏p∈S,p) 1
  have hMc := Bridge.DescentBGlobalCont.motiveConst_nonneg S η
  have hK : 0≤ K := by dsimp [K];positivity
  refine ⟨K+1,by positivity,?_⟩
  intro W hW hsupp P hP hthreshold hmod T hT X Y Z hX hY hZ
  dsimp only
  let b : ι→PrimeIdeal→ℂ := fun j p=>(W j ((Ideal.absNorm p.val:ℝ)/P j):ℂ)
  have hi := ProbePrincipalContours.continued_residue_pair_integrable_descB η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a ξ hX hZ ha.1 hβ hξ.1 hξ1
  have hae : (fun q : ℝ×ℝ => continuedSourceMultiplier_descB η S hS.prime J T b W0 W1 X Y Z
      ((a:ℂ)+q.1*I) 1 ((ξ:ℂ)+q.2*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))) =ᵐ[volume.prod volume]
    (fun q : ℝ×ℝ => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime)
      ((a:ℂ)+q.1*I) (globalClosedCorrection_descB η S ((a:ℂ)+q.1*I))
      (windowMultiplier η J T (fun j x=>(W j x:ℂ)) P ((a:ℂ)+q.1*I)) 1 ((ξ:ℂ)+q.2*I)*
      LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+q.2*I))) := by
    have hh : ∀ᵐq : ℝ×ℝ ∂volume.prod volume,q.1≠0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
    filter_upwards [hh] with q hq
    have h0 : (a:ℂ)+q.1*I≠0 := by intro h;exact hq (by simpa using congrArg Complex.im h)
    have h1 : (a:ℂ)+q.1*I≠1 := by intro h;exact hq (by simpa using congrArg Complex.im h)
    rw [continued_source_eq_raw_descB η S hS.prime J T b W0 W1 X Y Z _ _ _ h0 h1]
    rfl
  refine ⟨hi.congr hae,?_⟩
  refine (integral_congr_ae (hae.fun_comp norm)).symm.le.trans ?_
  let A := C*motiveConst_descB S η*slotConstant_descB J c d B ξ*(zBoxAmplitude (∏p∈S,p) 1/|6*ξ-1|)
  let E := scalePower X Y Z a ξ 1*(∏j∈J,(P j)^ξ)
  have hA : 0≤ A := by dsimp [A];positivity
  have hE : 0≤ E := mul_nonneg (scalePower_nonneg hX.le hY.le hZ.le)
    (Finset.prod_nonneg (fun j hj=> Real.rpow_nonneg (hP j hj).le _))
  have hp := hprofile a ha ξ hξ 1 ⟨le_rfl,le_rfl⟩ .w 0
  simp only [sliceMap,pow_zero,div_one] at hp
  calc
    _≤∫q : ℝ×ℝ,A*E*(jointHeight q.1 q.2 0^(5+motiveDeg_descB S η)*‖onLines W0 W1 a ξ 1 ((q.1,q.2),0)‖) ∂volume.prod volume := by
      apply integral_mono hi.norm (hp.1.const_mul (A*E))
      intro q
      exact residue_sharp_pointwise_descB η S hS J c d B ξ hc hd hB hξ.2 W hW hsupp P hP hthreshold
        hmod T W0 W1 X Y Z a C hX hY hZ ha.1 hξ.1 hC hR hξ1 q
    _=A*E*(∫q : ℝ×ℝ,jointHeight q.1 q.2 0^(5+motiveDeg_descB S η)*‖onLines W0 W1 a ξ 1 ((q.1,q.2),0)‖ ∂volume.prod volume) := integral_const_mul _ _
    _≤ A*E*D := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hA hE)
    _=K/|6*ξ-1| *E := by dsimp [A,K];ring
    _≤(K+1)/|6*ξ-1| *E := by gcongr;linarith
'''),
    ('Hecke/SignalShift', 'quotient_polynomial_bound_descB', r'''
theorem quotient_polynomial_bound_descB (χ : Character) (H : ℂ → ℂ) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000< s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    {a C : ℝ} (n : ℕ) (ha : (30001/48000 : ℝ)< a) (hC : 0 ≤ C)
    (hR : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {s : ℂ} (hs : a ≤ s.re ∧ s.re ≤ 2) :
    ‖quotient χ H s‖ ≤ ((3/2)*((4/3)*AH*C))*(1+|s.im|^(JH+n)) := by
  have hH := hb s (ha.trans_le hs.1)
  have hr := hR s hs.1 hs.2
  have hp := Bridge.DescentBGlobalCont.one_add_pow_mul_le |s.im| (abs_nonneg _) JH n
  unfold quotient
  rw [norm_mul]
  calc
    _ ≤ (AH*(1+|s.im|^JH))*(C*(1+|s.im|^n)) :=
      mul_le_mul hH hr (norm_nonneg _) (by positivity)
    _ = AH*C*((1+|s.im|^JH)*(1+|s.im|^n)) := by ring
    _ ≤ AH*C*(2*(1+|s.im|^(JH+n))) := mul_le_mul_of_nonneg_left hp (mul_nonneg hAH hC)
    _ = _ := by ring
'''),
    ('Hecke/SignalShift', 'contour_shift_left_descB', r'''
theorem contour_shift_left_descB (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 30001/48000< s.re}) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000< s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    (c a C : ℝ) (n : ℕ) (ha : (30001/48000 : ℝ)< a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta < a) (hC : 0 ≤ C)
    (hR : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {x : ℝ} (hx : 1 ≤ x) :
    signal χ H c x = (1/(2*Real.pi) : ℂ)*
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((a : ℂ)+y*I) := by
  have hx0 : 0 < x := by linarith
  rw [signal_eq_contour χ H c hx0]
  congr 1
  apply Eq.symm
  apply vertical_integral_eq_of_polynomial_gaussian_bound _ (JH+n) ha2
    (gaussianContourIntegrand_differentiableOn (quotient_holomorphic_descB χ H hH ha hβ) c hx0)
    (C := x^(2+c)*Real.exp ((2-5/6 : ℝ)^2)*((3/2)*((4/3)*AH*C)))
  intro b hb' y
  rw [norm_gaussianContourIntegrand _ _ _ _ hx0]
  have hxpow : x^(b+c) ≤ x^(2+c) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith [hb'.2])
  have he : Real.exp ((b-5/6)^2) ≤ Real.exp ((2-5/6 : ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hb'.1,hb'.2]
  have hq := quotient_polynomial_bound_descB χ H hAH hb n ha hC hR
    (s := (b : ℂ)+y*I) (by simpa using hb')
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  calc
    _ ≤ (x^(2+c)*Real.exp ((2-5/6 : ℝ)^2)) *
        (((3/2)*((4/3)*AH*C))*(1+|y|^(JH+n)))*Real.exp (-(y^2)) := by gcongr
    _ = _ := by unfold polynomialGaussian; ring
'''),
    ('Hecke/SignalBounds', 'contour_shift_left_descB', r'''
theorem contour_shift_left_descB (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 30001/48000< s.re}) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000< s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    (c a : ℝ) (ha : (30001/48000 : ℝ)< a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta< a) {x : ℝ} (hx : 1≤ x) :
    signal χ H c x = (1/(2*Real.pi) : ℂ)*
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x ((a : ℂ)+y*Complex.I) := by
  obtain ⟨C,hC,hbound⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  exact HeckeSignalShift.contour_shift_left_descB χ H hH hAH hb c a C 2 ha ha2 hβ hC
    (fun s hs _ => hbound s hs) hx
'''),
    ('PrincipalSignalComparison', 'kernel_norm_bound_descB', r'''
theorem kernel_norm_bound_descB (χ : Character) (H : ℂ → ℂ) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000 < s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    {a C Z : ℝ} (ha : 30001/48000 < a) (ha2 : a ≤ 2) (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s : ℂ, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2))
    (t : ℝ) : ‖kernel χ H a Z t‖ ≤ kernelEnvelope a ((4/3)*AH*C) Z * polynomialGaussian (JH+2) t := by
  have hq := HeckeSignalShift.quotient_polynomial_bound_descB χ H hAH hb 2 ha hC
    (fun s hs _ => hR s hs) (s := (a : ℂ)+t*I) (by simpa using And.intro (le_refl a) ha2)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  unfold kernel
  rw [norm_gaussianContourIntegrand _ _ _ _ hZ]
  calc
    _ ≤ (Z^(a+(-11/16))*Real.exp ((a-5/6)^2)) *
        (((3/2)*((4/3)*AH*C))*(1+|t|^(JH+2)))*Real.exp (-(t^2)) := by gcongr
    _ = _ := by unfold kernelEnvelope polynomialGaussian; ring_nf
'''),
    ('PrincipalSignalComparison', 'kernel_integrable_descB', r'''
theorem kernel_integrable_descB (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 30001/48000 < s.re}) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000 < s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    {a C Z : ℝ} (ha : 30001/48000 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s : ℂ, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2)) :
    Integrable (kernel χ H a Z) :=
  ((polynomialGaussian_integrable (JH+2)).const_mul (kernelEnvelope a ((4/3)*AH*C) Z)).mono'
    (kernel_continuous_descB χ H hH ha ha2 hβ hZ).aestronglyMeasurable
    (ae_of_all _ (kernel_norm_bound_descB χ H hAH hb ha ha2 hC hZ hR))
'''),
    ('PrincipalSignalComparison', 'slotResidue_bound_of_reciprocal_bound_descB', r'''
theorem slotResidue_bound_of_reciprocal_bound_descB (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 30001/48000 < s.re}) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000 < s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    {a C : ℝ} (ha : 30001/48000 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hC : 0 ≤ C)
    (hR : ∀ s : ℂ, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2))
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    {P Z : ℝ} (h : SlotBounds_descB S T w Q A η P) (hZ : 1 ≤ Z) :
    Integrable (fun t : ℝ => kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I)) ∧
      ‖slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z‖ ≤
        (HeckeSignalShift.infinityConstant a ((4/3)*AH*C) (JH+2) * slotErrorConstant S) *
          Z^(a-11/16) * P^(-(23/200 : ℝ)) := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith [h.lower]
  have hg := kernel_integrable_descB χ H hH hAH hb ha ha2 hβ hC hZ0 hR
  have hc := slotRatio_continuous_line_descB S T w Q A η h ha.le
  have hbound (t : ℝ) := slotRatio_bound_descB S T w Q A η h
    (s := (a : ℂ)+t*I) (by simpa using ha.le)
  have hint := hg.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hint, ?_⟩
  have herror (t : ℝ) := slotRatio_error_descB S T w Q A η h
    (s := (a : ℂ)+t*I) (by simpa using ha.le)
  have heint := hg.mul_bdd (hc.sub continuous_const).aestronglyMeasurable (ae_of_all _ herror)
  have heq : slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z =
      (1/(2*Real.pi) : ℂ) * ∫ t : ℝ,
        kernel χ H a Z t * (slotRatio S T w Q A η ((a : ℂ)+t*I) - 1) := by
    rw [slotResidue_eq_reciprocal,
      HeckeSignalBounds.contour_shift_left_descB χ H hH hAH hb (-11/16) a ha ha2 hβ hZ,
      ← mul_sub]
    change (1/(2*Real.pi) : ℂ) *
      ((∫ t : ℝ, kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I)) -
        ∫ t : ℝ, kernel χ H a Z t) = _
    rw [← integral_sub hint hg]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    change kernel χ H a Z t * _ - kernel χ H a Z t = _
    ring_nf
  rw [heq, norm_mul]
  have he0 : 0 ≤ slotErrorConstant S * P^(-(23/200 : ℝ)) := by
    unfold slotErrorConstant
    positivity
  have hbnd (t : ℝ) :
      ‖kernel χ H a Z t * (slotRatio S T w Q A η ((a : ℂ)+t*I)-1)‖ ≤
        (kernelEnvelope a ((4/3)*AH*C) Z * (slotErrorConstant S * P^(-(23/200 : ℝ)))) *
          polynomialGaussian (JH+2) t := by
    rw [norm_mul]
    calc
      _ ≤ (kernelEnvelope a ((4/3)*AH*C) Z * polynomialGaussian (JH+2) t) *
          (slotErrorConstant S * P^(-(23/200 : ℝ))) :=
        mul_le_mul (kernel_norm_bound_descB χ H hAH hb ha ha2 hC hZ0 hR t) (herror t)
          (norm_nonneg _) (mul_nonneg (by unfold kernelEnvelope; positivity)
            (polynomialGaussian_nonneg (JH+2) t))
      _ = _ := by ring_nf
  have hn := norm_integral_le_of_norm_le
    ((polynomialGaussian_integrable (JH+2)).const_mul
      (kernelEnvelope a ((4/3)*AH*C) Z * (slotErrorConstant S * P^(-(23/200 : ℝ)))))
    (ae_of_all _ hbnd)
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (1/(2*Real.pi) : ℂ))
  rw [integral_const_mul] at hm
  convert hm using 1
  unfold kernelEnvelope HeckeSignalShift.infinityConstant
  ring_nf
'''),
    ('PrincipalSignalComparison', 'exists_slotResidue_bound_descB', r'''
theorem exists_slotResidue_bound_descB (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 30001/48000 < s.re}) {AH : ℝ} {JH : ℕ} (hAH : 0≤ AH)
    (hb : ∀ s : ℂ, 30001/48000 < s.re → ‖H s‖ ≤ AH*(1+|s.im|^JH))
    {a : ℝ} (ha : 30001/48000 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (S : Finset κ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : κ → Finset ι) (w Q : κ → ι → ℝ)
      (A η : κ → ι → ℂ) (P Z : ℝ), SlotBounds_descB S T w Q A η P → 1 ≤ Z →
      Integrable (fun t : ℝ => kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I)) ∧
        ‖slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z‖ ≤
          D * Z^(a-11/16) * P^(-(23/200 : ℝ)) := by
  obtain ⟨C, hC, hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  refine ⟨HeckeSignalShift.infinityConstant a ((4/3)*AH*C) (JH+2) * slotErrorConstant S, ?_, ?_⟩
  · have hi : 0 ≤ ∫ t : ℝ, polynomialGaussian (JH+2) t :=
      integral_nonneg (polynomialGaussian_nonneg (JH+2))
    unfold HeckeSignalShift.infinityConstant slotErrorConstant
    positivity
  · intro T w Q A η P Z h hZ
    exact slotResidue_bound_of_reciprocal_bound_descB χ H hH hAH hb ha ha2 hβ hC hR S T w Q A η h hZ
'''),
    ('PrincipalSignalComparison', 'exists_normalized_actual_source_bound_descB', r'''
theorem exists_normalized_actual_source_bound_descB (E : Finset (Ideal HeckeFamily.O))
    (hE : SourceExclusions_descB E) (η : Character) {a : ℝ}
    (ha : 30001/48000 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a) (S : Finset κ) :
    letI : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W0 W1 : SchwartzMap ℝ ℂ) (T : κ → Finset PrimeIdeal)
      (w : κ → PrimeIdeal → ℝ) (P Y Z : ℝ) (B : ℂ → ℂ → ℂ → ℂ),
      480 ≤ P → 1440 * P^(-(23/200 : ℝ)) ≤ 1 →
      (∀ j ∈ S, ∀ p ∈ T j, 0 ≤ w j p) →
      (∀ j ∈ S, ∀ p ∈ T j, P ≤ (Ideal.absNorm p.val : ℝ)) →
      (∀ j ∈ S, ∀ p ∈ T j, IsCoprime p.val η.modulus) →
      (∀ j ∈ S, 0 < slotMass T w j) → 1 ≤ Z →
      sourceResidueConstant W0 W1 (∏ p ∈ E, p) ≠ 0 →
      (∀ t : ℝ, B ((a : ℂ)+t*I) 1 (1/6) = slotProduct S T w (fun _ p => Ideal.absNorm p.val)
        (fun _ p => actualAPhase η (primaryGenerator p.val)) (fun _ p => idealCoeff η p.val)
          ((a : ℂ)+t*I)) →
      let normer := sourceResidueConstant W0 W1 (∏ p ∈ E, p) *
        (Probe.principalScalar S Z (1/6) (slotMass T w) : ℂ)
      normer ≠ 0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏ p ∈ E, p) ^ 2 / 6 *
        sourceMultiplier W0 W1 (Z^(17/48 : ℝ)) Y Z (η.excludePrimes E hE.prime)
          ((a : ℂ)+t*I) (globalClosedCorrection_descB η E ((a : ℂ)+t*I)) (B ((a : ℂ)+t*I)) 1 (1/6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
          a (Z^(17/48 : ℝ)) Y Z (globalClosedCorrection_descB η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) (-11/16) Z‖ ≤
        D * Z^(a-11/16) * P^(-(23/200 : ℝ)) := by
  dsimp only
  let : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  have hHd : DifferentiableOn ℂ (fun s => globalClosedCorrection_descB η E s 1 (1/6))
      {s : ℂ | 30001/48000 < s.re} :=
    (globalClosedCorrection_analytic_x_descB η E hE.tail 1 (1/6) (by norm_num) (by norm_num)).differentiableOn
  have hAH : 0 ≤ (3/2)*motiveConst_descB E η*2^motiveDeg_descB E η :=
    mul_nonneg (mul_nonneg (by norm_num) (Bridge.DescentBGlobalCont.motiveConst_nonneg E η)) (by positivity)
  have hHb : ∀ s : ℂ, 30001/48000 < s.re → ‖globalClosedCorrection_descB η E s 1 (1/6)‖ ≤
      ((3/2)*motiveConst_descB E η*2^motiveDeg_descB E η)*(1+|s.im|^motiveDeg_descB E η) :=
    fun s hs => Bridge.DescentBGlobalCont.cont_source_bound hE.tail.norm_four hE.tail.residual_small η s
      (by linarith)
  obtain ⟨D, hD, hb⟩ := exists_slotResidue_bound_descB (ι := PrimeIdeal)
    (η.excludePrimes E hE.prime) (fun s => globalClosedCorrection_descB η E s 1 (1/6)) hHd hAH hHb
    ha ha2 hβ S
  refine ⟨D, hD, ?_⟩
  intro W0 W1 T w P Y Z B hP hsmall hw hnorm hcop hmass hZ hc hB
  have he := sourceResidueIntegral_normalized W0 W1 (∏ p ∈ E, p)
    (η.excludePrimes E hE.prime) a Y Z (by linarith) (globalClosedCorrection_descB η E) B S T w
    (fun _ p => Ideal.absNorm p.val) (fun _ p => actualAPhase η (primaryGenerator p.val))
    (fun _ p => idealCoeff η p.val) hc hmass hB
  have hslots : SlotBounds_descB S T w (fun _ p => (Ideal.absNorm p.val : ℝ))
      (fun _ p => actualAPhase η (primaryGenerator p.val)) (fun _ p => idealCoeff η p.val) P :=
    ⟨hP, hsmall, hw, hnorm, fun _ _ p _ => actualAPhase_norm_le_one η _,
      fun j hj p hp => idealCoeff_norm_one_of_coprime η p.val p.property.ne_zero (hcop j hj p hp), hmass⟩
  have hbnd := hb T w (fun _ p => Ideal.absNorm p.val)
    (fun _ p => actualAPhase η (primaryGenerator p.val)) (fun _ p => idealCoeff η p.val) P Z hslots hZ
  refine ⟨he.1, ?_, ?_⟩
  · exact source_double_residue_integrable W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
      a Y Z (by linarith) (globalClosedCorrection_descB η E) B S T w
      (fun _ p => Ideal.absNorm p.val) (fun _ p => actualAPhase η (primaryGenerator p.val))
      (fun _ p => idealCoeff η p.val) hc hmass hB hbnd.1
  rw [he.2, ← Bridge.DescentBGlobalCont.signal_cont_eq hE.tail.norm_four η (η.excludePrimes E hE.prime) (-11/16)]
  exact hbnd.2
'''),
]

for _pm, _name, _text in _NEW_DECLS:
    PATCHES.append((_pm, _decl_re(_name), (lambda t: (lambda mo: t.strip('\n') + '\n\n'))(_text)))

# The two Euler leaves are no longer used: the step-B chain does not take OpenAI's per-prime bound on its region.
for _leaf in ['unramifiedClosed_open_region_bound_descB', 'unramifiedClosed_second_region_bound_descB']:
    SORRY.pop(_leaf)
SKIP.update({'OAI.SevenEighths.ProbeEuler.unramifiedClosed_open_region_bound',
             'OAI.SevenEighths.ProbeEuler.unramifiedClosed_second_region_bound'})

_STRICT = ('Not used on the path to `DescentBMotive.beta_le_descB`: the step-B principal chain uses the continued '
           'correction `globalClosedCorrection_descB` (`DescentBGlobalCont`) and the motive contract. Only '
           '`actual_source_analytic_descB` (OpenAI\'s strict-clause contract copied to θ_B) uses it. Its factors carry '
           'the motive\'s `(1 − A N𝔭^{3−6s})⁻¹`, so OpenAI\'s product converges absolutely only for `Re s > 2/3`; on '
           '`θ_B < Re s ≤ 2/3` OpenAI\'s `tprod` is not the continuation, so this is not expected to hold.')
SORRY['sourceCorrection_differentiable_descB'] = (
    'OpenAI\'s own correction `sourceCorrection η E = ∏\'_𝔭 idealClosedCorrection η 𝔭 s 1 (1/6)` (not continued) is '
    'analytic on `Re s > θ_B`. ' + _STRICT)
SORRY['sourceCorrection_bound_descB'] = (
    'OpenAI\'s strict Euler clause `‖sourceCorrection η E s − 1‖ ≤ ½` on `Re s > θ_B`, for its own (uncontinued) '
    'correction. ' + _STRICT)

# ---------------------------------------------------------------------------------------------------------------------
# Step B's free-row lines (2026-10-24, after `HalfLines*`): OpenAI's free rows sit on `Re x ≥ θ`, `Re w ≥ ½` and pay the
# Euler tail with `FirstTail (1/4)`, taking the margin `eps = 1/4` in `1 + eps ≤ Re x + Re w`. At θ_B that sum is only
# `≥ θ_B + ½ = 1.125`. The tail bound uses only `min eps (1/50)`, so `FirstTail (1/4)` is also `FirstTail eps` for every
# `eps ≥ 1/50` (OpenAI's `of_ge_one_fiftieth`); the step-B lines take `eps = 1/25` (`1 + 1/25 ≤ 1.125`). OpenAI's
# selected local factors need `Re x ≥ 3/4` for the ramified exponent `max(1 − Re w, 0)`; at θ_B they come from
# `HalfLinesSelected` (OpenAI's bounds on `Re x ≥ ½`, ramified rows `≤ N^{1/2}`, unramified margin `μ = 1/25`).
for _leaf in ['continuedRowOnLines_x_transport_descB', 'continuedRowOnLines_z_transport_descB',
              'calibrated_physical_tuple_sum_descB']:
    SORRY.pop(_leaf)
PATCHES.append(('PrimeRows/SourceTransport', "first_x_integral_eq_descB e (1/4) he he' (by norm_num) S hS",
                "first_x_integral_eq_descB e (1/25) he he' (by norm_num) S hS"))
PATCHES.append(('PrimeRows/WZTransport', 'first_z_integral_eq_descB (1/4) (by norm_num) S hS',
                'first_z_integral_eq_descB (1/25) (by norm_num) S hS'))
PATCHES.append(('PrimeRows/PhysicalBound', '\n\n/-! Boundary copy of',
                '\nimport OAI.NumberTheory.DirichletL.PrimeRows.WZTransport\n\n/-! Boundary copy of'))
PATCHES.append(('PrimeRows/PhysicalBound', 'hG (1/4) S hS hfirst η u T ht Y hY W hWS hWB x w z hx hw hz (by linarith)',
                'hG (1/25) S hS (hfirst.of_ge_one_fiftieth (by norm_num)) η u T ht Y hY W hWS hWB x w z hx hw hz\n'
                '      (by linarith)'))
for _pm in ['PrimeRows/TupleBound', 'PrimeRows/WGrowth']:
    PATCHES.append((_pm, '\n\n/-! Boundary copy of', '\nimport OAI.Bridge.HalfLinesSelected\n\n/-! Boundary copy of'))
PATCHES.append(('PrimeRows/TupleBound',
                'continued_selected_tuple_bound_descB K (δ/2) a b r B (by linarith) ha hb hr hB',
                'continued_selected_tuple_bound_line K (δ/2) a b r B (by linarith) ha hb hr hB'))
PATCHES.append(('PrimeRows/TupleBound', '      exact hmain η u T hT Y hY W hWS hWB x w z hx hw hz\n',
                '      exact hmain η u T hT Y hY W hWS hWB x w z (by linarith) hw hz eps hfirst.positive hxw\n'))
PATCHES.append(('PrimeRows/WGrowth', re.compile(
    r'    apply \(continuedCompensatedLocal_bound_descB η u P\.val _ hQ x w z hx hw hz\)\.trans\n'
    r'    dsimp \[A\]\n    by_cases hp : P\.val\.val∣Ideal\.span \{u\.val\}\n    · rw \[ite_eq_left hp\]\n'
    r'      apply mul_le_mul_of_nonneg_left _ \(by norm_num\)\n      apply \(Real\.rpow_le_rpow_of_exponent_le.*?\n'
    r'.*?\n      linarith\n'), lambda mo: (
    '    apply (continuedCompensatedLocal_bound_line η u P.val _ hQ x w z (by linarith) hw hz (1/25) (by norm_num)\n'
    '      (by linarith)).trans\n'
    '    dsimp [A]\n    by_cases hp : P.val.val∣Ideal.span {u.val}\n    · rw [ite_eq_left hp]\n'
    '      apply mul_le_mul_of_nonneg_left _ (by norm_num)\n      linarith\n')))
SORRY['sourceRowTerm_selected_base_descB'] = SORRY['sourceRowTerm_selected_base_descB'] + (
    ' Not used on the path to `DescentBMotive.beta_le_descB`: the step-B tuple bound and `w`-growth take '
    '`HalfLinesSelected`\'s bounds on `Re x ≥ ½` instead.')
