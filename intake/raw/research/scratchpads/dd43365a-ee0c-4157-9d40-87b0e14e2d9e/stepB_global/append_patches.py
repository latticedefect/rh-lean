import sys
SP = '/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics-openai-math-lean/dd43365a-ee0c-4157-9d40-87b0e14e2d9e/scratchpad'
newdecls = open(SP + '/stepB_global/newdecls.py').read()
header = r'''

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


def _decl_re(name):
    """A whole top-level declaration `name`, up to the next top-level command."""
    return re.compile(r"(?ms)^(?:theorem|lemma|structure|def) " + re.escape(name) + r"(?![\w']).*?(?=^\S|\Z)")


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
'''
footer = r'''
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
'''
p = '/Users/tomblackburn/Developer/new-physics/openai-math/lean/scripts/descB_patches.py'
s = open(p).read()
assert '_G_RENAMES' not in s
s = s + header + newdecls + footer
open(p, 'w').write(s)
print('appended')
