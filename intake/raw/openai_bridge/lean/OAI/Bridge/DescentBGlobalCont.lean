import OAI.Bridge.DescentBGlobal
import OAI.Bridge.MotiveGrowth
import OAI.NumberTheory.DirichletL.Detector.GlobalCorrection
import OAI.NumberTheory.DirichletL.Detector.MellinBoundary
import OAI.NumberTheory.DirichletL.Detector.GlobalHolomorphic

/-!
# The descent's step B: OpenAI's global Euler correction, continued (2026-10-24)

At the descent's step B (`θ_B = 30001/48000`) OpenAI's global correction
`globalClosedCorrection η S x w z = ∏'_{𝔭 ∉ S} idealClosedCorrection η 𝔭 x w z` is not absolutely convergent on the
step-B region `Re x ≥ θ_B`, `Re w ≥ 9/10`, `Re z ≥ 4/25`: each factor carries the motive's Euler factor `(1 − R)⁻¹`,
`R = A Q^{4 − 6x − 6z}`, which is `Q^{−0.71}` there (`DescentBGlobal`). This file continues it.

* `globalClosedCorrection_descB η S x w z = motiveL S η (x + z − 1/6) · ∏'_{𝔭 ∉ S} residualClosed(…)`: the entire
  motive L-function (`MotiveHecke.motiveL`, Hecke's continuation) times the residual product, whose defect is
  `20 Q^{−37/25}` (`DescentBGlobal.residualClosed_global_bound`).
* `cont_hasProd` (**proved**): wherever `Re x ≥ 5/8`, `Re w ≥ 9/10`, `Re z ≥ 4/25` and `Re(x + z) > 5/6` (so the
  motive's Euler product converges), OpenAI's local factors multiply to it. So it **is** OpenAI's correction there
  (`cont_eq_global`), in particular on OpenAI's region and at large real parts.
* `cont_analytic_x`, `cont_analytic_w`, `cont_analytic_z` (**proved**): analytic on the step-B region.
* `resProduct_bound` (**proved**): the residual product is within `½` of `1` once the residual tail
  `∑_{𝔭 ∉ S} 20 N𝔭^{−37/25} ≤ 1/6`.
* `motiveL_bound` (**proved**, from `MotiveGrowth.primL_strip_growth`): the motive factor is polynomial in height on
  `Re s ≥ ½`, `‖motiveL S η s‖ ≤ motiveConst_descB S η · (1 + |Im s|)^{motiveDeg_descB S η}`.
* `cont_norm_le` (**proved**): `‖globalClosedCorrection_descB‖ ≤ (3/2) · motiveConst · (1 + |Im(x + z)|)^{motiveDeg}`
  on the step-B region: OpenAI's `‖G‖ ≤ 3/2` with the polynomial motive factor.
* The local factors on the step-B region: `local_lower` (`‖U_𝔭‖ ≥ ½` under the residual tail) and
  `unramifiedClosed_defect_half` (`‖U − 1‖ ≤ ½` for `Q ≥ 480`, which is all OpenAI's slot chains use of its
  second-region bound).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators
open Complex

namespace Bridge.DescentBGlobalCont
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical SevenEighths.HeckeFamily
open SevenEighths.ProbeMellinBoundary
open Bridge.LowContour Bridge.DescentBGlobal Bridge.MotiveHecke Bridge.EulerHalf
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O
local instance : Countable ActualEisensteinCubic.O :=
  ActualEisensteinCubic.latticeCoordEquiv.injective.countable
local instance : Countable Id := ConcretePrimeRowBridge.idealGenerator_injective.countable

/-! ## 1. The residual product -/

/-- The residual factor at a prime: OpenAI's local factor with the motive's Euler factor removed. -/
def resFactor (η : Character) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  residualClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z

/-- The residual product over the primes outside `S`. -/
def resProduct (η : Character) (S : Finset Id) (x w z : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val ∉ S}, resFactor η P.val x w z

/-- The residual's per-prime defect `20 N𝔭^{−37/25}`. -/
def resDefect (P : PrimeIdeal) : ℝ := 20 * nrm P ^ (-(37 / 25 : ℝ))

lemma resDefect_nonneg (P : PrimeIdeal) : 0 ≤ resDefect P := by
  unfold resDefect nrm
  positivity

lemma resDefect_summable : Summable resDefect :=
  ((primeNorm_summable (a := 37 / 25) (by norm_num)).mul_left 20).congr (fun _ => rfl)

lemma resDefect_le_sixth {S : Finset Id}
    (hsmall : (∑' P : {P : PrimeIdeal // P.val ∉ S}, resDefect P.val) ≤ 1 / 6)
    (P : {P : PrimeIdeal // P.val ∉ S}) : resDefect P.val ≤ 1 / 6 :=
  (Summable.le_tsum (resDefect_summable.subtype _) P (fun Q _ => resDefect_nonneg Q.val)).trans hsmall

lemma resFactor_bound (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖resFactor η P x w z - 1‖ ≤ resDefect P :=
  residualClosed_global_bound (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z hP (aph_norm_le η P)
    (idealCoeff_norm_le_one η P.val) (by simp) hx hw hz

/-- The residual's tail budget: `∑_{𝔭 ∉ S} 20 N𝔭^{−37/25} ≤ 1/6`. -/
abbrev ResidualSmall (S : Finset Id) : Prop :=
  (∑' P : {P : PrimeIdeal // P.val ∉ S}, resDefect P.val) ≤ 1 / 6

lemma resFactor_summable {S : Finset Id} (hS : NormFour S) (η : Character) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    Summable (fun P : {P : PrimeIdeal // P.val ∉ S} => ‖resFactor η P.val x w z - 1‖) :=
  (resDefect_summable.subtype _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun P => resFactor_bound η P.val (hS.real P) x w z hx hw hz)

/-- **The residual product is within `½` of `1`** under the residual tail. -/
theorem resProduct_bound {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖resProduct η S x w z - 1‖ ≤ 1 / 2 :=
  product_defect_le _ _ (resDefect_summable.subtype _)
    (fun P => resFactor_bound η P.val (hS.real P) x w z hx hw hz)
    (fun P => (resDefect_le_sixth hsmall P).trans (by norm_num)) hsmall

theorem resProduct_norm_le {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖resProduct η S x w z‖ ≤ 3 / 2 := by
  have h := resProduct_bound hS hsmall η x w z hx hw hz
  have hn := norm_add_le (resProduct η S x w z - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hn
  linarith

/-- A summable nonnegative per-prime budget has tail `≤ 1/6` once all primes of norm `≤ N` are excluded
(OpenAI's `exists_uniform_global_cutoff`, for any budget). -/
theorem exists_tail_cutoff (b : PrimeIdeal → ℝ) (hb0 : ∀ P, 0 ≤ b P) (hb : Summable b) :
    ∃ N : ℕ, ∀ S : Finset Id, (∀ P : PrimeIdeal, Ideal.absNorm P.val ≤ N → P.val ∈ S) →
      (∑' P : {P : PrimeIdeal // P.val ∉ S}, b P.val) ≤ 1 / 6 := by
  have ht := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero b)).2 (1 / 6) (by norm_num)
  obtain ⟨F, hF⟩ := ht.exists
  refine ⟨F.sup (fun P => Ideal.absNorm P.val), ?_⟩
  intro S hS
  let T := {P : PrimeIdeal // P.val ∉ S}
  have hnot (P : T) : P.val ∉ F := by
    intro hm
    exact P.property (hS P.val (Finset.le_sup (f := fun P : PrimeIdeal => Ideal.absNorm P.val) hm))
  let inc : T → {P : PrimeIdeal // P ∉ F} := fun P => ⟨P.val, hnot P⟩
  have hi : Function.Injective inc := by
    intro P Q h
    exact Subtype.ext (congrArg (fun P : {P : PrimeIdeal // P ∉ F} => P.val) h)
  apply le_trans ?_ hF.le
  exact Summable.tsum_le_tsum_of_inj inc hi (fun P _ => hb0 P.val) (fun _ => le_rfl)
    (hb.subtype _) (hb.subtype _)

/-! ### Analyticity of the residual factor and product -/

lemma resFactor_one_sub_D (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) : 1 - coordD (nrm P) (idealCoeff η P.val) 1 x ≠ 0 :=
  one_sub_coordD_ne (nrm P) hP _ _ x (idealCoeff_norm_le_one η P.val) (by simp) (by linarith)

lemma resFactor_differentiableAt_x (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) : DifferentiableAt ℂ (fun x => resFactor η P x w z) x := by
  have hQc : (nrm P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < nrm P).ne'
  have hD := resFactor_one_sub_D η P hP x hx
  unfold resFactor residualClosed coordV coordR coordW coordD coordK at *
  simp only [] at *
  fun_prop (disch := first | exact Or.inl hQc | exact hD)

lemma resFactor_differentiableAt_w (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) : DifferentiableAt ℂ (fun w => resFactor η P x w z) w := by
  have hQc : (nrm P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < nrm P).ne'
  have hD := resFactor_one_sub_D η P hP x hx
  unfold resFactor residualClosed coordV coordR coordW coordD coordK at *
  simp only [] at *
  fun_prop (disch := first | exact Or.inl hQc | exact hD)

lemma resFactor_differentiableAt_z (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) : DifferentiableAt ℂ (fun z => resFactor η P x w z) z := by
  have hQc : (nrm P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < nrm P).ne'
  have hD := resFactor_one_sub_D η P hP x hx
  unfold resFactor residualClosed coordV coordR coordW coordD coordK at *
  simp only [] at *
  fun_prop (disch := first | exact Or.inl hQc | exact hD)

lemma resFactor_analytic_x (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (w z : ℂ) {θ : ℝ}
    (hθ : 5 / 8 ≤ θ) : AnalyticOnNhd ℂ (fun x => resFactor η P x w z) {x : ℂ | θ < x.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro x hx
  exact (resFactor_differentiableAt_x η P hP x w z
    (by have : θ < x.re := hx; linarith)).differentiableWithinAt

lemma resFactor_analytic_w (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (U : Set ℂ) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun w => resFactor η P x w z) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro w _
  exact (resFactor_differentiableAt_w η P hP x w z hx).differentiableWithinAt

lemma resFactor_analytic_z (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (U : Set ℂ) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun z => resFactor η P x w z) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z _
  exact (resFactor_differentiableAt_z η P hP x w z hx).differentiableWithinAt

theorem resProduct_analytic_x {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (w z : ℂ) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) {θ : ℝ} (hθ : 5 / 8 ≤ θ) :
    AnalyticOnNhd ℂ (fun x => resProduct η S x w z) {x : ℂ | θ < x.re} :=
  normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) (resDefect_summable.subtype _)
    (fun P => resFactor_analytic_x η P.val (hS.real P) w z hθ)
    (fun P x hx => resFactor_bound η P.val (hS.real P) x w z
      (by have : θ < x.re := hx; linarith) hw hz)
    (fun P => (resDefect_le_sixth hsmall P).trans (by norm_num))

theorem resProduct_analytic_w {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    AnalyticOnNhd ℂ (fun w => resProduct η S x w z) {w : ℂ | 9 / 10 < w.re} :=
  normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) (resDefect_summable.subtype _)
    (fun P => resFactor_analytic_w η P.val (hS.real P) x z hx _ (Complex.isOpen_re_gt _))
    (fun P w hw => resFactor_bound η P.val (hS.real P) x w z hx (le_of_lt hw) hz)
    (fun P => (resDefect_le_sixth hsmall P).trans (by norm_num))

theorem resProduct_analytic_z {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x w : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) :
    AnalyticOnNhd ℂ (fun z => resProduct η S x w z) {z : ℂ | 4 / 25 < z.re} :=
  normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) (resDefect_summable.subtype _)
    (fun P => resFactor_analytic_z η P.val (hS.real P) x w hx _ (Complex.isOpen_re_gt _))
    (fun P z hz => resFactor_bound η P.val (hS.real P) x w z hx hw (le_of_lt hz))
    (fun P => (resDefect_le_sixth hsmall P).trans (by norm_num))

/-! ## 2. The motive factor grows polynomially -/

/-- `primL η` is bounded on `Re w ≥ 2` by its absolutely convergent series. -/
lemma primL_bound_right (η : Character) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 2 ≤ w.re → ‖primL η w‖ ≤ B := by
  refine ⟨∑' I : Ideal O, ‖CubicEisenstein.fullIdealWeight 2 I‖,
    tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro w hw
  have hs := IdealEuler.weighted_summable_norm (psiO (primData η)) (psiO_norm_le _) w (by linarith)
  rw [primL_eq η (by linarith)]
  unfold IdealEuler.series
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine Summable.tsum_le_tsum (fun I => ?_) hs
    (CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num))
  change ‖psiO (primData η) I * CubicEisenstein.fullIdealWeight w I‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (psiO_norm_le _ I)).trans ?_
  unfold CubicEisenstein.fullIdealWeight
  split_ifs with h
  · simp
  · have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h)
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.norm_natCast_cpow_of_pos hpos]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos)
    simp only [Complex.neg_re]
    norm_num
    linarith

/-- The exceptional Euler polynomial is at most `2^{#}` on `Re s ≥ ½`. -/
lemma excFactor_norm_le (S : Finset Id) (η : Character) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖excFactor S η s‖ ≤ 2 ^ (excPrimes S η).card := by
  unfold excFactor
  refine (Finset.norm_prod_le _ _).trans ?_
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro P _
  have hpos : 0 < Ideal.absNorm P.val :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have h1 : ‖(Ideal.absNorm P.val : ℂ) ^ (-(6 * s - 3))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hpos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpos)
    simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re]
    norm_num
    linarith
  have h2 := psiO_norm_le (primData η) P.val
  nlinarith [norm_nonneg (psiO (primData η) P.val),
    norm_nonneg ((Ideal.absNorm P.val : ℂ) ^ (-(6 * s - 3)))]

/-- **The motive's L-function grows polynomially on `Re s ≥ ½`.** -/
theorem motiveL_growth (S : Finset Id) (η : Character) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖motiveL S η s‖ ≤ C * height s.im ^ n := by
  obtain ⟨C1, n, hC1, hgrowth⟩ := MotiveGrowth.primL_strip_growth η 1
  obtain ⟨B, hB, hright⟩ := primL_bound_right η
  refine ⟨(C1 * 6 ^ n + B) * 2 ^ (excPrimes S η).card, n, by positivity, ?_⟩
  intro s hs
  have ht : 1 ≤ height s.im := height_one_le _
  have hpow : 1 ≤ height s.im ^ n := one_le_pow₀ ht
  have hP : ‖primL η (6 * s - 3)‖ ≤ (C1 * 6 ^ n + B) * height s.im ^ n := by
    set w := 6 * s - 3 with hwdef
    have hwre : w.re = 6 * s.re - 3 := by simp [hwdef]
    have hwim : w.im = 6 * s.im := by simp [hwdef]
    rcases le_or_gt w.re 2 with h2 | h2
    · have hw : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      have hg := hgrowth w.re ⟨by rw [hwre]; push_cast; linarith, h2⟩ w.im
      rw [hw] at hg
      have hh : 1 + |w.im| ≤ 6 * height s.im := by
        rw [hwim, abs_mul]; unfold height; norm_num; linarith [abs_nonneg s.im]
      have hp : (1 + |w.im|) ^ n ≤ 6 ^ n * height s.im ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hh n
      calc ‖primL η w‖ ≤ C1 * (1 + |w.im|) ^ n := hg
        _ ≤ C1 * (6 ^ n * height s.im ^ n) := mul_le_mul_of_nonneg_left hp hC1
        _ ≤ (C1 * 6 ^ n + B) * height s.im ^ n := by nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 6) n]
    · calc ‖primL η w‖ ≤ B := hright w h2.le
        _ ≤ B * height s.im ^ n := le_mul_of_one_le_right hB hpow
        _ ≤ (C1 * 6 ^ n + B) * height s.im ^ n := by
          have : 0 ≤ C1 * 6 ^ n := by positivity
          nlinarith
  have hE := excFactor_norm_le S η hs
  unfold motiveL
  rw [norm_mul]
  calc ‖primL η (6 * s - 3)‖ * ‖excFactor S η s‖
      ≤ ((C1 * 6 ^ n + B) * height s.im ^ n) * 2 ^ (excPrimes S η).card :=
        mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = (C1 * 6 ^ n + B) * 2 ^ (excPrimes S η).card * height s.im ^ n := by ring

end Bridge.DescentBGlobalCont

namespace SevenEighths.ProbePhysical

/-- The motive's growth constant at step B (`DescentBGlobalCont.motiveL_growth`). -/
def motiveConst_descB (S : Finset (Ideal ActualEisensteinCubic.O)) (η : HeckeFamily.Character) : ℝ :=
  Classical.choose (Bridge.DescentBGlobalCont.motiveL_growth S η)

/-- The motive's growth degree at step B (`DescentBGlobalCont.motiveL_growth`). -/
def motiveDeg_descB (S : Finset (Ideal ActualEisensteinCubic.O)) (η : HeckeFamily.Character) : ℕ :=
  Classical.choose (Classical.choose_spec (Bridge.DescentBGlobalCont.motiveL_growth S η))

/-- **OpenAI's global Euler correction, continued to the descent's step B**: the entire motive factor
`motiveL S η (x + z − 1/6) = L_S(λ̄η⁶, 6x + 6z − 4)` times the absolutely convergent residual product. -/
def globalClosedCorrection_descB (η : HeckeFamily.Character) (S : Finset (Ideal ActualEisensteinCubic.O))
    (x w z : ℂ) : ℂ :=
  Bridge.MotiveHecke.motiveL S η (x + z - 1 / 6) * Bridge.DescentBGlobalCont.resProduct η S x w z

end SevenEighths.ProbePhysical

namespace Bridge.DescentBGlobalCont
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical SevenEighths.HeckeFamily
open SevenEighths.ProbeMellinBoundary
open Bridge.LowContour Bridge.DescentBGlobal Bridge.MotiveHecke Bridge.EulerHalf
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O
local instance : Countable ActualEisensteinCubic.O :=
  ActualEisensteinCubic.latticeCoordEquiv.injective.countable
local instance : Countable Id := ConcretePrimeRowBridge.idealGenerator_injective.countable

lemma motiveConst_nonneg (S : Finset Id) (η : Character) : 0 ≤ motiveConst_descB S η :=
  (Classical.choose_spec (Classical.choose_spec (motiveL_growth S η))).1

/-- **The motive factor is polynomial in height** on `Re s ≥ ½`. -/
theorem motiveL_bound (S : Finset Id) (η : Character) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖motiveL S η s‖ ≤ motiveConst_descB S η * height s.im ^ motiveDeg_descB S η :=
  (Classical.choose_spec (Classical.choose_spec (motiveL_growth S η))).2 s hs

/-! ## 3. The continued correction is OpenAI's where OpenAI's converges -/

/-- OpenAI's local factor is the motive's Euler factor at `x + z − 1/6` times the residual factor. -/
lemma idealClosed_eq_motive_mul_res (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    idealClosedCorrection η P x w z = EulerHalf.motiveFactor η P (x + z - 1 / 6) * resFactor η P x w z := by
  have h := unramifiedClosed_eq_residual_div (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z hP
    (aph_norm_le η P) (idealCoeff_norm_le_one η P.val) (by simp) hx hz
  change unramifiedClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z = _
  rw [h]
  unfold EulerHalf.motiveFactor resFactor coordR
  have he : (3 : ℂ) - 6 * (x + z - 1 / 6) = 4 - 6 * x - 6 * z := by ring
  rw [he, div_eq_mul_inv, mul_comm]

/-- **OpenAI's local factors multiply to the continued correction** wherever the motive's Euler product converges. -/
theorem cont_hasProd {S : Finset Id} (hS : NormFour S) (η : Character) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re)
    (hxz : 5 / 6 < x.re + z.re) :
    HasProd (fun P : {P : PrimeIdeal // P.val ∉ S} => idealClosedCorrection η P.val x w z)
      (globalClosedCorrection_descB η S x w z) := by
  have hs' : 2 / 3 < (x + z - 1 / 6).re := by
    simp only [Complex.sub_re, Complex.add_re]; norm_num; linarith
  have hm := multipliable_of_defect (motiveFactor_summable hS η hs' le_rfl)
  have hr := multipliable_of_defect (resFactor_summable hS η x w z hx hw hz)
  have he := hm.hasProd.mul hr.hasProd
  convert he using 1
  · funext P
    exact idealClosed_eq_motive_mul_res η P.val (hS.real P) x w z hx hz
  · unfold globalClosedCorrection_descB resProduct
    rw [motiveL_eq S η hs']
    rfl

/-- **The continued correction is OpenAI's** wherever OpenAI's Euler product converges absolutely in the motive. -/
theorem cont_eq_global {S : Finset Id} (hS : NormFour S) (η : Character) (x w z : ℂ)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re)
    (hxz : 5 / 6 < x.re + z.re) :
    globalClosedCorrection_descB η S x w z = globalClosedCorrection η S x w z :=
  ((cont_hasProd hS η x w z hx hw hz hxz).tprod_eq).symm

/-- On OpenAI's own region the continued correction is OpenAI's. -/
theorem cont_eq_global_openai {S : Finset Id} (hS : NormFour S) (η : Character) (x w z : ℂ)
    (hx : (41999 / 48000 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    globalClosedCorrection_descB η S x w z = globalClosedCorrection η S x w z :=
  cont_eq_global hS η x w z (by linarith) hw hz (by linarith)

/-- `signal` reads the correction only on `Re s = 2`, where the continued correction is OpenAI's. -/
theorem signal_cont_eq {S : Finset Id} (hS : NormFour S) (η : Character) (χ : Character) (c : ℝ) :
    HeckeSignal.signal χ (fun s => globalClosedCorrection_descB η S s 1 (1 / 6)) c =
      HeckeSignal.signal χ (PrincipalSignalComparison.sourceCorrection η S) c :=
  signal_congr χ (fun s hs => cont_eq_global hS η s 1 (1 / 6) (by rw [hs]; norm_num) (by norm_num)
    (by norm_num) (by rw [hs]; norm_num)) c

/-! ## 4. Analyticity and size on the step-B region -/

theorem cont_analytic_x {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (w z : ℂ) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) {θ : ℝ} (hθ : 5 / 8 ≤ θ) :
    AnalyticOnNhd ℂ (fun x => globalClosedCorrection_descB η S x w z) {x : ℂ | θ < x.re} := by
  have hM : AnalyticOnNhd ℂ (fun x => motiveL S η (x + z - 1 / 6)) {x : ℂ | θ < x.re} := by
    apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
    exact ((motiveL_differentiable S η).comp ((differentiable_id.add_const z).sub_const _)).differentiableOn
  exact hM.mul (resProduct_analytic_x hS hsmall η w z hw hz hθ)

theorem cont_analytic_w {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    AnalyticOnNhd ℂ (fun w => globalClosedCorrection_descB η S x w z) {w : ℂ | 9 / 10 < w.re} :=
  analyticOnNhd_const.mul (resProduct_analytic_w hS hsmall η x z hx hz)

theorem cont_analytic_z {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x w : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) :
    AnalyticOnNhd ℂ (fun z => globalClosedCorrection_descB η S x w z) {z : ℂ | 4 / 25 < z.re} := by
  have hM : AnalyticOnNhd ℂ (fun z => motiveL S η (x + z - 1 / 6)) {z : ℂ | 4 / 25 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
    exact ((motiveL_differentiable S η).comp ((differentiable_id.const_add x).sub_const _)).differentiableOn
  exact hM.mul (resProduct_analytic_z hS hsmall η x w hx hw)

/-- **The continued correction is polynomial in height on the step-B region**: OpenAI's `‖G‖ ≤ 3/2`, times the
motive factor's growth. -/
theorem cont_norm_le {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖globalClosedCorrection_descB η S x w z‖ ≤
      (3 / 2) * motiveConst_descB S η * height (x.im + z.im) ^ motiveDeg_descB S η := by
  have hs : 1 / 2 ≤ (x + z - 1 / 6).re := by
    simp only [Complex.sub_re, Complex.add_re]; norm_num; linarith
  have him : (x + z - 1 / 6).im = x.im + z.im := by simp
  have hM := motiveL_bound S η hs
  rw [him] at hM
  have hR := resProduct_norm_le hS hsmall η x w z hx hw hz
  unfold globalClosedCorrection_descB
  rw [norm_mul]
  have h0 : 0 ≤ motiveConst_descB S η * height (x.im + z.im) ^ motiveDeg_descB S η :=
    mul_nonneg (motiveConst_nonneg S η) (pow_nonneg (height_pos _).le _)
  calc ‖motiveL S η (x + z - 1 / 6)‖ * ‖resProduct η S x w z‖
      ≤ (motiveConst_descB S η * height (x.im + z.im) ^ motiveDeg_descB S η) * (3 / 2) :=
        mul_le_mul hM hR (norm_nonneg _) h0
    _ = _ := by ring

/-! ### Height bookkeeping for the contours -/

lemma height_add_le (a b : ℝ) : height (a + b) ≤ height a * height b := by
  unfold height
  have := abs_add_le a b
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma height_add_le_joint (t v u : ℝ) : height (t + v) ≤ jointHeight t v u := by
  unfold height jointHeight
  have := abs_add_le t v
  linarith [abs_nonneg u]

lemma height_pow_le (t : ℝ) (n : ℕ) : height t ^ n ≤ 2 ^ n * (1 + |t| ^ n) := by
  unfold height
  rcases le_total |t| 1 with h | h
  · have h1 : (1 + |t|) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    nlinarith [pow_nonneg (abs_nonneg t) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  · have h1 : (1 + |t|) ^ n ≤ (2 * |t|) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    rw [mul_pow] at h1
    nlinarith [pow_nonneg (abs_nonneg t) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

lemma one_add_pow_mul_le (y : ℝ) (hy : 0 ≤ y) (a b : ℕ) :
    (1 + y ^ a) * (1 + y ^ b) ≤ 2 * (1 + y ^ (a + b)) := by
  rw [pow_add]
  rcases le_total y 1 with h | h
  · have ha : y ^ a ≤ 1 := pow_le_one₀ hy h
    have hb : y ^ b ≤ 1 := pow_le_one₀ hy h
    nlinarith [pow_nonneg hy a, pow_nonneg hy b]
  · have ha : 1 ≤ y ^ a := one_le_pow₀ h
    have hb : 1 ≤ y ^ b := one_le_pow₀ h
    nlinarith

/-- The continued correction at OpenAI's residue point `(s, 1, 1/6)`, in OpenAI's reciprocal-growth form
`A (1 + |Im s|^J)`. -/
theorem cont_source_bound {S : Finset Id} (hS : NormFour S) (hsmall : ResidualSmall S) (η : Character)
    (s : ℂ) (hs : (5 / 8 : ℝ) ≤ s.re) :
    ‖globalClosedCorrection_descB η S s 1 (1 / 6)‖ ≤
      ((3 / 2) * motiveConst_descB S η * 2 ^ motiveDeg_descB S η) * (1 + |s.im| ^ motiveDeg_descB S η) := by
  have h := cont_norm_le hS hsmall η s 1 (1 / 6) hs (by norm_num) (by norm_num)
  have him : s.im + (1 / 6 : ℂ).im = s.im := by simp
  rw [him] at h
  have hp := height_pow_le s.im (motiveDeg_descB S η)
  have h0 : 0 ≤ (3 / 2) * motiveConst_descB S η := mul_nonneg (by norm_num) (motiveConst_nonneg S η)
  calc _ ≤ (3 / 2) * motiveConst_descB S η * height s.im ^ motiveDeg_descB S η := h
    _ ≤ (3 / 2) * motiveConst_descB S η * (2 ^ motiveDeg_descB S η * (1 + |s.im| ^ motiveDeg_descB S η)) :=
        mul_le_mul_of_nonneg_left hp h0
    _ = _ := by ring

/-! ## 5. Measurability -/

lemma resFactor_measurable {α : Type*} [MeasurableSpace α] (η : Character) (P : PrimeIdeal)
    (x w z : α → ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable (fun t => resFactor η P (x t) (w t) (z t)) := by
  have hQ : 0 < nrm P := by
    unfold nrm
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  have hc : ∀ f : α → ℂ, Measurable f → Measurable (fun t => (nrm P : ℂ) ^ f t) := by
    intro f hf
    have hn : (nrm P : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    exact ((differentiable_id.const_cpow (Or.inl hn)).continuous.measurable).comp hf
  have h1 := hc (fun t => -6 * z t) (by fun_prop)
  have h2 := hc (fun t => 4 - 6 * x t - 6 * z t) (by fun_prop)
  have h3 := hc (fun t => -w t) (by fun_prop)
  have h4 := hc (fun t => -x t) (by fun_prop)
  have h5 := hc (fun t => -x t - w t) (by fun_prop)
  unfold resFactor residualClosed coordV coordR coordW coordD coordK
  simp only []
  fun_prop

theorem cont_measurable {α : Type*} [MeasurableSpace α] (η : Character) (S : Finset Id)
    (x w z : α → ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable (fun t => globalClosedCorrection_descB η S (x t) (w t) (z t)) := by
  unfold globalClosedCorrection_descB resProduct
  have hM : Measurable (fun t => motiveL S η (x t + z t - 1 / 6)) :=
    (motiveL_differentiable S η).continuous.measurable.comp ((hx.add hz).sub_const _)
  exact hM.mul (Measurable.tprod (fun P => resFactor_measurable η P.val x w z hx hw hz))

/-! ## 6. The local factors on the step-B region -/

/-- **OpenAI's local factor is at least `½`** on the step-B region, once its residual defect is at most `1/6`. -/
theorem local_lower (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (hd : resDefect P ≤ 1 / 6)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    1 / 2 ≤ ‖idealClosedCorrection η P x w z‖ := by
  have h := unramifiedClosed_eq_residual_div (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z hP
    (aph_norm_le η P) (idealCoeff_norm_le_one η P.val) (by simp) hx hz
  change 1 / 2 ≤ ‖unramifiedClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z‖
  rw [h, norm_div]
  have hres := (resFactor_bound η P hP x w z hx hw hz).trans hd
  have hR : ‖coordR (nrm P) (aph η P) x z‖ ≤ 1 / 2 :=
    (coordR_global_bound (nrm P) hP (aph η P) x z (aph_norm_le η P) hx hz).trans
      (rpow_le_half _ _ hP (by norm_num))
  have hnum : 5 / 6 ≤ ‖residualClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z‖ := by
    have hn := norm_sub_norm_le (1 : ℂ) (residualClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z)
    rw [norm_one, norm_sub_rev] at hn
    change ‖residualClosed (nrm P) (aph η P) (idealCoeff η P.val) 1 x w z - 1‖ ≤ 1 / 6 at hres
    linarith
  have hden : ‖1 - coordR (nrm P) (aph η P) x z‖ ≤ 3 / 2 := by
    have := norm_sub_le (1 : ℂ) (coordR (nrm P) (aph η P) x z)
    rw [norm_one] at this
    linarith
  have hden0 : 0 < ‖1 - coordR (nrm P) (aph η P) x z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (coordR (nrm P) (aph η P) x z)
    rw [norm_one] at this
    linarith
  rw [le_div_iff₀ hden0]
  nlinarith

theorem local_ne_zero (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (hd : resDefect P ≤ 1 / 6)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    idealClosedCorrection η P x w z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (local_lower η P hP hd x w z hx hw hz))

theorem local_inverse_le (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) (hd : resDefect P ≤ 1 / 6)
    (x w z : ℂ) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖(idealClosedCorrection η P x w z)⁻¹‖ ≤ 2 := by
  have hh := local_lower η P hP hd x w z hx hw hz
  rw [norm_inv, inv_eq_one_div]
  exact (div_le_iff₀ (by linarith : 0 < ‖idealClosedCorrection η P x w z‖)).mpr (by linarith)

/-- **OpenAI's local factor is within `½` of `1` for `Q ≥ 480`** on the step-B region. This is all that OpenAI's
slot chains take from its second-region bound `‖U − 1‖ ≤ 240 Q^{−18149/10000}` (which needs `Re x ≥ 41999/48000`). -/
theorem unramifiedClosed_defect_half (Q : ℝ) (A eta x w z : ℂ) (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1)
    (heta : ‖eta‖ ≤ 1) (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖unramifiedClosed Q A eta 1 x w z - 1‖ ≤ 1 / 2 := by
  have hQ4 : 4 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  rw [unramifiedClosed_eq_residual_div Q A eta 1 x w z hQ4 hA heta (by simp) hx hz]
  set Res := residualClosed Q A eta 1 x w z with hResdef
  set R := coordR Q A x z with hRdef
  have hres : ‖Res - 1‖ ≤ 1 / 24 := by
    have h := residualClosed_global_bound Q A eta 1 x w z hQ4 hA heta (by simp) hx hw hz
    have hp : Q ^ (-(37 / 25 : ℝ)) ≤ Q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    rw [Real.rpow_neg_one] at hp
    have hq : Q⁻¹ ≤ 1 / 480 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hQ
    linarith
  have hRn : ‖R‖ ≤ 1 / 20 := by
    have h := coordR_global_bound Q hQ4 A x z hA hx hz
    have hp : Q ^ (-(71 / 100 : ℝ)) ≤ Q ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hs : Q ^ (-(1 / 2 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg hQ0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (20 : ℝ) = Real.sqrt 400 by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hden : 19 / 20 ≤ ‖1 - R‖ := by
    have := norm_sub_norm_le (1 : ℂ) R
    rw [norm_one] at this
    linarith
  have hR1 : 1 - R ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; linarith
  have he : Res / (1 - R) - 1 = ((Res - 1) + R) / (1 - R) := by field_simp; ring
  rw [he, norm_div, div_le_iff₀ (by linarith)]
  have := norm_add_le (Res - 1) R
  nlinarith

end Bridge.DescentBGlobalCont

end

end OAI

#print axioms OAI.Bridge.DescentBGlobalCont.cont_hasProd
#print axioms OAI.Bridge.DescentBGlobalCont.cont_norm_le
#print axioms OAI.Bridge.DescentBGlobalCont.cont_analytic_x
#print axioms OAI.Bridge.DescentBGlobalCont.unramifiedClosed_defect_half
