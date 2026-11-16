-- VENDORED from intake/raw/plans_2026-11-16/eisenstein_criterion/GenDoor.lean@ee90ad50 (whole file, sealed as it is; source sha256 891a22ac26eac415abc5703b9b2754a71fb48af9d347adaf30d9b90e1fc71925): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). The one-sided Landau door for `ζ · L(·, χ)`, for any nontrivial Dirichlet character `χ` with
-- real values `c` bounded by `1` and no zero at real points right of `½`: the `ℚ(i)` door (`plans_2026-11-16/qi_criterion/
-- QiDoor.lean`) with the character as a parameter. The reader is the dilation average of `ψ(x) − x + ψ(x, χ)`; its Mellin
-- relation is the sum of the `ζ` relation (`dilReader_rel`, `reader_rel_zero`) and the twisted one (`ChiGen.transform_dilAvgGen`,
-- `transform_psiGen`), and with `Z = zetaReg · L(·, χ)` it is the relation of `ne_zero_of_oneSided_general_Z`.
-- Compile with `test.sh` (against `.lake/intake_build`). Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.ChiGen
import Definitions.Def_PoleReader
import Vendor.Nov15.PoleReader
import Theorems.Thm_RH_OneSided_errP_eq
import Theorems.Thm_RH_OneSided_measurable_floorCast
import Theorems.Thm_RH_OneSided_measurable_errP
import Theorems.Thm_RH_OneSided_frac_nonneg
import Theorems.Thm_RH_OneSided_frac_le_one
import Theorems.Thm_RH_OneSided_intervalIntegrable_of_bound
import Theorems.Thm_RH_OneSided_abs_dilAvgP_sub_le
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvgP
import Definitions.Def_DilationDoor
import Vendor.Nov15.DilationDoor
import Theorems.Thm_RH_OneSided_exists_bound_k
import Theorems.Thm_RH_OneSided_differentiable_dilMult
import Theorems.Thm_RH_OneSided_measurable_dilAvg
import Theorems.Thm_RH_OneSided_abs_dilAvg_le
import Theorems.Thm_RH_OneSided_dilReader_rel
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvg
import Definitions.Def_MertensOneSided
import Vendor.Nov15.MertensOneSided
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_of_bound
import Theorems.Thm_RH_OneSided_measurable_mertens
import Theorems.Thm_RH_OneSided_measurable_mertensReader
import Theorems.Thm_RH_OneSided_abs_mertensReader_le
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_mertensReader
import Theorems.Thm_RH_OneSided_integrableOn_tailFun_mertensReader
import Theorems.Thm_RH_OneSided_mertensReader_rel
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_mertens_exponent
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_mertens
import Vendor.Nov15.OneSidedGeneral
import Theorems.Thm_RH_OneSided_landau_core
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_general
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_inverse
import Vendor.Nov15.OneSidedDoor
import Theorems.Thm_RH_OneSided_cpow_mul_rpow
import Theorems.Thm_RH_OneSided_re_pow_exp
import Theorems.Thm_RH_OneSided_integrableOn_pow
import Theorems.Thm_RH_OneSided_integral_pow
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_real
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided
import Definitions.Def_NonnegativeMellinBoundary
import Vendor.Nov15.NonnegativeMellinBoundary
import Theorems.Thm_DesertTargetAudit_V305_re_tailExp
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_eq_exp'
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_hasDerivAt
import Theorems.Thm_DesertTargetAudit_V305_norm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_dist_ofReal_ofReal
import Theorems.Thm_DesertTargetAudit_V305_aesm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_aesm_logWeight
import Theorems.Thm_DesertTargetAudit_V305_aesm_logPow
import Theorems.Thm_DesertTargetAudit_V305_logPow_zero
import Theorems.Thm_DesertTargetAudit_V305_logPow_succ
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_mono
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_logWeight
import Theorems.Thm_DesertTargetAudit_V305_hint_logPow
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_of_real
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_moment
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailFun
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_differentiableOn_tailMellin_of_integrable
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_eqOn_of_eqOn
import Theorems.Thm_DesertTargetAudit_V305_hasSum_exp_real
import Theorems.Thm_DesertTargetAudit_V305_hasSum_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integral_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_real_of_summable_moments
import Theorems.Thm_DesertTargetAudit_V305_tailMellin_logPow_real
import Theorems.Thm_DesertTargetAudit_V305_taylor_coeff_algebra
import Theorems.Thm_DesertTargetAudit_V305_taylor_step
import Theorems.Thm_DesertTargetAudit_V305_nonnegative_mellin_integrable_of_entire_relation
import Definitions.Def_DilationAverage
import Vendor.Nov15.DilationAverage
import Theorems.Thm_RH_OneSided_err0_eq_neg_one
import Theorems.Thm_RH_OneSided_tailFun_reader_zero
import Theorems.Thm_RH_OneSided_integrableOn_gfun
import Theorems.Thm_RH_OneSided_tailMellin_reader_zero
import Theorems.Thm_RH_OneSided_dilate_transform
import Vendor.Nov15.RieszDoor
import Theorems.Thm_RH_OneSided_tailMellin_reader
import Theorems.Thm_RH_OneSided_tailMellin_reader_succ
import Theorems.Thm_RH_OneSided_reader_rel
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_riesz
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_exponent
import Theorems.Thm_RH_OneSided_errK_one_eq
import Vendor.Nov15.TailPrimitive
import Theorems.Thm_RH_OneSided_tail_primitive
import Definitions.Def_RieszReader
import Vendor.Nov15.RieszReader
import Theorems.Thm_RH_OneSided_errK_succ
import Theorems.Thm_RH_OneSided_abs_term_le
import Theorems.Thm_RH_OneSided_abs_err0_le
import Theorems.Thm_RH_OneSided_err0_cast
import Theorems.Thm_RH_OneSided_err0_eq_re
import Theorems.Thm_RH_OneSided_measurable_err0
import Theorems.Thm_RH_OneSided_locallyIntegrable_err0
import Theorems.Thm_RH_OneSided_intervalIntegrable_of_loc
import Theorems.Thm_RH_OneSided_locallyIntegrable_errK
import Theorems.Thm_RH_OneSided_measurable_errK
import Theorems.Thm_RH_OneSided_abs_errK_le
import Theorems.Thm_RH_OneSided_abs_reader_le
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_reader
import Theorems.Thm_RH_OneSided_tailFun_reader
import Theorems.Thm_RH_OneSided_integrableOn_tailFun_reader
import Theorems.Thm_RH_OneSided_differentiable_Dk
import Theorems.Thm_RH_OneSided_Dk_real_ne_zero
import Theorems.Thm_RH_OneSided_reader_rel_zero
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_of_rel
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp
import Vendor.Nov15.OneSidedZ
import Theorems.Thm_RH_OneSided_landau_core_Z
import Theorems.Thm_RH_OneSided_ne_zero_of_oneSided_general_Z

set_option autoImplicit false
noncomputable section

namespace RH.ChiGen

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided

variable {N : ℕ} [NeZero N]

/-! ### The reader and its Mellin transform -/

/-- The reader of the `ℚ(i)` far pairing in the Mellin normalisation: the dilation average of
`ψ(x) − ⌊x⌋ + ψ(x, χ)`, divided by `√x`. -/
def readerG (c : ℕ → ℝ) (k : ℝ → ℝ) (w x : ℝ) : ℝ := (dilAvg k w x + dilAvgGen c k w x) * x ^ (-(1 / 2 : ℝ))

lemma tailFun_halfG (f : ℝ → ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    tailFun (fun y => f y * y ^ (-(1 / 2 : ℝ))) z x = (x : ℂ) ^ (-(z + 1)) * ((f x : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  show (x : ℂ) ^ (-z - (1 / 2 : ℂ)) * ((f x * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le, mul_comm ((f x : ℝ) : ℂ), ← mul_assoc,
    ← Complex.cpow_add _ _ hx']
  congr 2
  push_cast
  ring

lemma integrableOn_halfG {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x : ℝ, 1 ≤ x → |f x| ≤ B * x ^ 2)
    {z : ℂ} (hz : 2 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(z + 1)) * ((f x : ℝ) : ℂ)) (Ioi 1) := by
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := 1 - z.re) (by linarith) one_pos).const_mul B)
    ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp hf)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hre : (-(z + 1)).re = -z.re - 1 := by simp; ring
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs, hre]
  have hpw : x ^ (1 - z.re) = x ^ (-z.re - 1) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  calc x ^ (-z.re - 1) * |f x| ≤ x ^ (-z.re - 1) * (B * x ^ 2) :=
        mul_le_mul_of_nonneg_left (hB x hx1.le) (Real.rpow_pos_of_pos hx0 _).le
    _ = B * x ^ (1 - z.re) := by rw [hpw]; ring

/-- The transform of the reader is the sum of the transforms of its two halves. -/
lemma tailMellin_readerG (c : ℕ → ℝ) (hc1 : ∀ n : ℕ, |c n| ≤ 1) (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {z : ℂ}
    (hz : 2 < z.re) :
    tailMellin (readerG c k w) z = tailMellin (dilReader k w) z
      + ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(z + 1)) * ((dilAvgGen c k w x : ℝ) : ℂ) := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  have hA : ∀ x : ℝ, 1 ≤ x → |dilAvg k w x| ≤ 4 * Kb * x ^ 2 := fun x hx =>
    abs_dilAvg_le k w hw1 hw2 hKb hKb0 hx
  have hL : ∀ x : ℝ, 1 ≤ x → |dilAvgGen c k w x| ≤ 4 * Kb * x ^ 2 := fun x hx =>
    abs_dilAvgGen_le c hc1 k w hw1 hw2 hKb hKb0 hx
  have h1 := integrableOn_halfG (measurable_dilAvg k hk w hw1) hA hz
  have h2 := integrableOn_halfG (measurable_dilAvgGen c k hk w hw1) hL hz
  have e1 : tailMellin (readerG c k w) z
      = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(z + 1)) * ((dilAvg k w x + dilAvgGen c k w x : ℝ) : ℂ) := by
    unfold tailMellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    exact tailFun_halfG (fun y => dilAvg k w y + dilAvgGen c k w y) z (lt_trans one_pos hx)
  have e2 : tailMellin (dilReader k w) z = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(z + 1)) * ((dilAvg k w x : ℝ) : ℂ) := by
    unfold tailMellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    exact tailFun_halfG (dilAvg k w) z (lt_trans one_pos hx)
  rw [e1, e2, ← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  push_cast
  ring

/-! ### The door -/

/-- **The one-sided door for `ζ · L(·, χ)`.** For a nontrivial character `χ` with real values `c`, `|c| ≤ 1`, and no zero
of `L(·, χ)` at real points right of `½`; a continuous weight `k` on `[1, w]`, `1 < w < 2`; one sign `σ` and one exponent
`e > 0`: if `σ · (dilAvg k w x + dilAvgGen c k w x) ≤ C · x^(½ + e)` for all large `x`, then `ζ(s) · L(s, χ) ≠ 0` at
every `s` with `Re s > ½ + e` and `dilMult k w s ≠ 0`.
Proof path: Landau's theorem for `Z = zetaReg · L(·, χ)`; the reader of the far pairing of the form of `ζ · L(·, χ)`. -/
theorem ne_zero_of_oneSided_dilAvgGenZ (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, ((c n : ℝ) : ℂ) = χ (n : ZMod N)) (hc1 : ∀ n : ℕ, |c n| ≤ 1)
    (hreal : ∀ t : ℝ, 1 / 2 < t → DirichletCharacter.LFunction χ (t : ℂ) ≠ 0)
    (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (dilAvg k w x + dilAvgGen c k w x) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) :
    riemannZeta s * DirichletCharacter.LFunction χ s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1)
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hLd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  set Z : ℂ → ℂ := fun z => zetaReg z * DirichletCharacter.LFunction χ z with hZdef
  have hZd : Differentiable ℂ Z := differentiable_zetaReg.mul hLd
  have hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0 := fun t ht =>
    mul_ne_zero (zetaReg_ne_zero_of_real ht) (hreal t ht)
  -- size of the reader
  have hsize : ∀ x : ℝ, 1 ≤ x → |readerG c k w x| ≤ 8 * Kb * x ^ (3 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    unfold readerG
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hsum : |dilAvg k w x + dilAvgGen c k w x| ≤ 8 * Kb * x ^ 2 := by
      have := abs_add_le (dilAvg k w x) (dilAvgGen c k w x)
      have hA := abs_dilAvg_le k w hw1 hw2 hKb hKb0 hx
      have hL := abs_dilAvgGen_le c hc1 k w hw1 hw2 hKb hKb0 hx
      linarith
    calc |dilAvg k w x + dilAvgGen c k w x| * x ^ (-(1 / 2 : ℝ)) ≤ (8 * Kb * x ^ 2) * x ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_pos_of_pos hx0 _).le
      _ = 8 * Kb * x ^ (3 / 2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]
          norm_num
  have hmeas : Measurable (readerG c k w) :=
    ((measurable_dilAvg k hk w hw1).add (measurable_dilAvgGen c k hk w hw1)).mul (measurable_id.pow_const _)
  have hloc : LocallyIntegrableOn (readerG c k w) (Ioi 1) := by
    refine locallyIntegrableOn_of_bound hmeas (fun x => 8 * Kb * (max x 1) ^ (3 / 2 : ℝ)) ?_ ?_
    · intro a b hab
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_trans zero_le_one (le_max_right _ _)) (max_le_max hab le_rfl) (by norm_num))
        (by positivity)
    · intro x hx
      rw [max_eq_left hx.le]
      exact hsize x hx.le
  have hinit : IntegrableOn (tailFun (readerG c k w) ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul (8 * Kb))
      (aesm_tailFun _ hloc.aestronglyMeasurable _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    rw [norm_tailFun _ _ hx0, Complex.ofReal_re]
    calc x ^ (-(3 : ℝ) - 1 / 2) * |readerG c k w x|
        ≤ x ^ (-(3 : ℝ) - 1 / 2) * (8 * Kb * x ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsize x hx1.le) (Real.rpow_pos_of_pos hx0 _).le
      _ = 8 * Kb * x ^ (-2 : ℝ) := by
          rw [mul_comm (x ^ (-(3 : ℝ) - 1 / 2)), mul_assoc, ← Real.rpow_add hx0]
          norm_num
  -- the bound for every `x > 1`
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := 8 * Kb * X1 ^ (3 / 2 : ℝ) with hK'
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ X1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hone : ∀ x : ℝ, 1 < x → σ * readerG c k w x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hC x hX
      have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * readerG c k w x = (σ * (dilAvg k w x + dilAvgGen c k w x)) * x ^ (-(1 / 2 : ℝ)) := by
            unfold readerG; ring
        _ ≤ (C * x ^ (1 / 2 + e)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ e := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * readerG c k w x ≤ |σ * readerG c k w x| := le_abs_self _
        _ = |readerG c k w x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 8 * Kb * x ^ (3 / 2 : ℝ) := hsize x hx.le
        _ ≤ K := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxX1 (by norm_num)) (by positivity)
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  -- the relation in the door's form
  have hNd : Differentiable ℂ (dilMult k w) := differentiable_dilMult k hk w hw1
  have hEd : Differentiable ℂ
      (fun z => -(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0) :=
    (((hNd.mul differentiable_zetaSing).neg).add hNd).sub (differentiable_const _)
  have hrel : ∀ z : ℂ, (3 : ℝ) < z.re →
      z * Z z * tailMellin (readerG c k w) z
        = -(dilMult k w z * deriv Z z)
          + (-(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0) * Z z := by
    intro z hz
    have hz1 : 1 ≤ z.re := by linarith
    have hLz : DirichletCharacter.LFunction χ z ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz1
    have hA := dilReader_rel k hk w hw1 hw2 hz
    have hB : z * zetaReg z * tailMellin (reader 0) z = -deriv zetaReg z - zetaSing z * zetaReg z :=
      reader_rel_zero (by linarith)
    have hC' := transform_dilAvgGen c hc1 k hk w hw1 hw2 hz
    have hKz : (∫ u in (1 : ℝ)..w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ z) = dilMult k w z := rfl
    rw [hKz] at hC'
    have hD0 := transform_psiGen χ c hc hc1 (s := z) (by linarith)
    have hD : z * (∫ v in Ioi (1 : ℝ), gfunGen c z v) * DirichletCharacter.LFunction χ z
        = -deriv (DirichletCharacter.LFunction χ) z := by
      rw [hD0]
      field_simp
    have hderiv : deriv Z z = deriv zetaReg z * DirichletCharacter.LFunction χ z
        + zetaReg z * deriv (DirichletCharacter.LFunction χ) z := by
      show deriv (fun y => zetaReg y * DirichletCharacter.LFunction χ y) z = _
      exact deriv_mul (differentiable_zetaReg z) (hLd z)
    rw [tailMellin_readerG c hc1 k hk w hw1 hw2 (by linarith), hderiv, hC']
    simp only [hZdef]
    linear_combination (zetaReg z * DirichletCharacter.LFunction χ z) * hA
      + (dilMult k w z * DirichletCharacter.LFunction χ z) * hB + (dilMult k w z * zetaReg z) * hD
  have hz := ne_zero_of_oneSided_general_Z Z hZd hZreal (readerG c k w) (fun z => z) (dilMult k w)
    (fun z => -(dilMult k w z * zetaSing z) + dilMult k w z - dilMult k w 0)
    differentiable_id hNd hEd (fun t ht => Complex.ofReal_ne_zero.mpr (by linarith)) hloc 3 hinit hrel
    σ hσ e (max C K) he hone s hs hK
  simp only [hZdef] at hz
  rw [zetaReg_of_ne hs1] at hz
  exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hz)) (right_ne_zero_of_mul hz)

/-- **The same door for the pole-compensated reader** `ψ(x) − x + ψ(x, χ)`, the one a far pairing reads.
Proof path: `ne_zero_of_oneSided_dilAvgGenZ`; the two dilation averages of the untwisted error differ by a bounded term. -/
theorem ne_zero_of_oneSided_dilAvgPGenZ (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, ((c n : ℝ) : ℂ) = χ (n : ZMod N)) (hc1 : ∀ n : ℕ, |c n| ≤ 1)
    (hreal : ∀ t : ℝ, 1 / 2 < t → DirichletCharacter.LFunction χ (t : ℂ) ≠ 0)
    (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (dilAvgP k w x + dilAvgGen c k w x) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) :
    riemannZeta s * DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  refine ne_zero_of_oneSided_dilAvgGenZ χ hχ c hc hc1 hreal k hk w hw1 hw2 σ hσ e he
    ⟨C + Kb, max X0 1, fun x hx => ?_⟩ s hs hK
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hd := abs_dilAvgP_sub_le k hk w hw1 hw2 hKb hKb0 hx1
  have hpow : 1 ≤ x ^ (1 / 2 + e) := Real.one_le_rpow hx1 (by linarith)
  have h1 : σ * (dilAvg k w x - dilAvgP k w x) ≤ Kb := by
    calc σ * (dilAvg k w x - dilAvgP k w x) ≤ |σ * (dilAvg k w x - dilAvgP k w x)| := le_abs_self _
      _ = |dilAvgP k w x - dilAvg k w x| := by rw [abs_mul, habsσ, one_mul, abs_sub_comm]
      _ ≤ Kb := hd
  calc σ * (dilAvg k w x + dilAvgGen c k w x)
      = σ * (dilAvgP k w x + dilAvgGen c k w x) + σ * (dilAvg k w x - dilAvgP k w x) := by ring
    _ ≤ C * x ^ (1 / 2 + e) + Kb := add_le_add (hC x hX0) h1
    _ ≤ C * x ^ (1 / 2 + e) + Kb * x ^ (1 / 2 + e) := by
        have := mul_le_mul_of_nonneg_left hpow hKb0
        linarith
    _ = (C + Kb) * x ^ (1 / 2 + e) := by ring

end RH.ChiGen

#print axioms RH.ChiGen.tailMellin_readerG
#print axioms RH.ChiGen.ne_zero_of_oneSided_dilAvgGenZ
#print axioms RH.ChiGen.ne_zero_of_oneSided_dilAvgPGenZ
