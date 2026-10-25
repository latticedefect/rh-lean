import OAI.NumberTheory.DirichletL.Detector.SourceExclusions
import OAI.NumberTheory.DirichletL.PrimeRows.MarkedExclusions
import OAI.NumberTheory.DirichletL.PrincipalSignalComparison

/-!
# The Euler-correction clause of the forced contract, below 7/8 (2026-10-20)

OpenAI's Euler correction `H = sourceCorrection η S = globalClosedCorrection η S · 1 (1/6)` is proved analytic with
`‖H − 1‖ ≤ ½` only on `Re s > 7/8` (`globalClosedCorrection_bound`, `_analytic_x`, via the per-prime bound
`240·N(P)^{−17/10}` of `unramifiedClosed_open_region_bound`). At the principal point `w = 1`, `z = 1/6` the
coordinates are `V = Q⁻¹`, `W = Q⁻¹`, `D, K = O(Q^{−x})`, `R = O(Q^{3−6x})`, so the defect decays like
`Q^{−γ(θ)}`, `γ(θ) = min(6θ − 3, 1 + θ)`, which is summable exactly when `θ > 2/3`.

This file proves the per-prime bound `240·Q^{−γ(θ)}` for every `2/3 < θ ≤ 1` and `Re x ≥ θ`, and from it the
Euler clause of `ForceHalf.UniformCommonProbeAt θ c` — `H` analytic with `‖H − 1‖ ≤ ½` on `Re s > θ` — for any
exclusion set whose tail satisfies the `θ`-budget (`TailTheta`). Below `2/3` the linear `R` term
(`ForceHalf.marked_plus_D_eq`) stops absolute convergence.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.EulerClauseTheta
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical ActualEisensteinCubic CompletedGauss
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- Decay exponent of the local defect at boundary `θ`. -/
def gam (θ : ℝ) : ℝ := min (6 * θ - 3) (1 + θ)

lemma gam_gt_one {θ : ℝ} (hθ : 2 / 3 < θ) : 1 < gam θ := lt_min (by linarith) (by linarith)

lemma gam_le_six (θ : ℝ) : gam θ ≤ 6 * θ - 3 := min_le_left _ _

lemma gam_le_one_add (θ : ℝ) : gam θ ≤ 1 + θ := min_le_right _ _

/-- **The local defect at the principal point, for every `2/3 < θ ≤ 1`.** -/
theorem unramifiedClosed_theta_bound (θ : ℝ) (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1) (Q : ℝ) (A eta x : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hx : θ ≤ x.re) :
    ‖unramifiedClosed Q A eta 1 x 1 (1 / 6) - 1‖ ≤ 240 * Q ^ (-(gam θ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hg6 := gam_le_six θ
  have hg1 := gam_le_one_add θ
  have hv1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  let V := coordV Q (1 / 6)
  let R := coordR Q A x (1 / 6)
  let W := coordW Q 1 1
  let D := coordD Q eta 1 x
  let K := coordK Q eta x 1
  have hV : ‖V‖ ≤ Q ^ (-(1 : ℝ)) := by
    rw [show V = coordV Q (1 / 6) from rfl, coordV_norm Q hQ0]
    apply le_of_eq
    congr 1
    norm_num
  have hR : ‖R‖ ≤ Q ^ (3 - 6 * θ) :=
    (coordR_norm_le Q hQ0 A x (1 / 6) hA).trans
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num; linarith))
  have hW : ‖W‖ ≤ Q ^ (-(1 : ℝ)) :=
    (coordW_norm_le Q hQ0 1 1 hv1).trans (le_of_eq (by norm_num))
  have hD : ‖D‖ ≤ Q ^ (-θ) :=
    (coordD_norm_le Q hQ0 eta 1 x heta hv1).trans
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))
  have hK : ‖K‖ ≤ Q ^ (-θ) :=
    (coordK_norm_le Q hQ1 eta x 1 heta).trans
      (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num; linarith))
  have hVh : ‖V‖ ≤ 1 / 2 := hV.trans (rpow_le_half Q _ hQ (by norm_num))
  have hRh : ‖R‖ ≤ 1 / 2 := hR.trans (rpow_le_half Q _ hQ (by linarith))
  have hDh : ‖D‖ ≤ 1 / 2 := hD.trans (rpow_le_half Q _ hQ (by linarith))
  have hWh : ‖W‖ ≤ 1 :=
    hW.trans ((Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : -(1 : ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero Q))
  have hqi : ‖(Q : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, ← one_div]
    exact (div_le_one hQ0).mpr hQ1
  let T := Q ^ (-(gam θ))
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hRT : ‖R‖ ≤ T := hR.trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))
  have hprod (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (haa : a ≤ Q ^ a') (hbb : b ≤ Q ^ b') (he : a' + b' ≤ -(gam θ)) : a * b ≤ T := by
    calc
      a * b ≤ Q ^ a' * Q ^ b' := mul_le_mul haa hbb hb (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (a' + b') := (Real.rpow_add hQ0 _ _).symm
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hQ1 he
  have hKV : ‖K‖ * ‖V‖ ≤ T :=
    hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hK hV (by linarith)
  have hDV : ‖D‖ * ‖V‖ ≤ T :=
    hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hV (by linarith)
  have hDW : ‖D‖ * ‖W‖ ≤ T :=
    hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hD hW (by linarith)
  have hVW : ‖V‖ * ‖W‖ ≤ T :=
    hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hV hW (by linarith)
  have hDVW : ‖D‖ * ‖V‖ * ‖W‖ ≤ T :=
    (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hWh).trans hDV
  let P := markedFactor R V (Q : ℂ)⁻¹ K (-D + W * R) 1
  have hE : ‖P + D‖ ≤ 28 * T := by
    have h := ProbeLocal.unramified_marked_error_bound R V (Q : ℂ)⁻¹ K W D hRh hVh hqi hDh
    have hrw : ‖R‖ * (1 + ‖W‖) ≤ 2 * T := by
      calc
        _ ≤ ‖R‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ _ := by nlinarith
    dsimp only [P]
    nlinarith
  have h := ProbeLocal.continuedCorrection_defect_bound V W D P hVh hDh
  change ‖ProbeLocal.continuedCorrection V W D P - 1‖ ≤ 240 * T
  have hWE : (1 + ‖W‖) * ‖P + D‖ ≤ 56 * T := by
    calc
      _ ≤ 2 * (28 * T) := mul_le_mul (by linarith) hE (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  nlinarith

/-! ## The global correction on `Re s > θ` -/

/-- Per-prime defect budget at boundary `θ`. -/
def defectTheta (θ : ℝ) (P : PrimeIdeal) : ℝ := 240 * (Ideal.absNorm P.val : ℝ) ^ (-(gam θ))

lemma defectTheta_nonneg (θ : ℝ) (P : PrimeIdeal) : 0 ≤ defectTheta θ P := by
  unfold defectTheta
  positivity

lemma defectTheta_summable {θ : ℝ} (hθ : 2 / 3 < θ) : Summable (defectTheta θ) := by
  have hg : 1 < (((gam θ : ℝ) : ℂ)).re := by simpa using gam_gt_one hθ
  have h := (CubicEisenstein.fullIdealWeight_summable_norm ((gam θ : ℝ) : ℂ) hg).comp_injective
    (Subtype.val_injective : Function.Injective (fun P : PrimeIdeal => P.val))
  apply (h.mul_left 240).congr
  intro P
  change 240 * ‖CubicEisenstein.fullIdealWeight ((gam θ : ℝ) : ℂ) P.val‖ = defectTheta θ P
  unfold defectTheta CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero, ite_false]
  rw [Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero))]
  simp

/-- An exclusion set whose tail meets the `θ` budget. -/
structure TailTheta (θ : ℝ) (S : Finset Id) : Prop where
  norm_four : ∀ P : PrimeIdeal, P.val ∉ S → 4 ≤ Ideal.absNorm P.val
  small : (∑' P : {P : PrimeIdeal // P.val ∉ S}, defectTheta θ P.val) ≤ 1 / 6

lemma TailTheta.summable {θ : ℝ} (hθ : 2 / 3 < θ) {S : Finset Id} (_h : TailTheta θ S) :
    Summable (fun P : {P : PrimeIdeal // P.val ∉ S} => defectTheta θ P.val) :=
  (defectTheta_summable hθ).subtype _

lemma TailTheta.half {θ : ℝ} (hθ : 2 / 3 < θ) {S : Finset Id} (h : TailTheta θ S)
    (P : {P : PrimeIdeal // P.val ∉ S}) : defectTheta θ P.val ≤ 1 / 2 := by
  have hh := Summable.le_tsum (h.summable hθ) P (fun Q _ => defectTheta_nonneg θ Q.val)
  linarith [h.small]

lemma idealClosed_theta_bound {θ : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    (η : HeckeFamily.Character) (P : PrimeIdeal) (hP : 4 ≤ Ideal.absNorm P.val)
    (x : ℂ) (hx : θ ≤ x.re) :
    ‖idealClosedCorrection η P x 1 (1 / 6) - 1‖ ≤ defectTheta θ P := by
  unfold idealClosedCorrection defectTheta
  exact unramifiedClosed_theta_bound θ hθ hθ1 _ _ _ x (by exact_mod_cast hP)
    (actualAPhase_norm_le_one η _) (HeckeFamily.idealCoeff_norm_le_one η P.val) hx

/-- **The Euler contraction on `Re s ≥ θ`.** -/
theorem globalCorrection_theta_bound {θ : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {S : Finset Id} (hS : TailTheta θ S) (η : HeckeFamily.Character) (x : ℂ) (hx : θ ≤ x.re) :
    ‖globalClosedCorrection η S x 1 (1 / 6) - 1‖ ≤ 1 / 2 :=
  ProbeEuler.product_defect_le _ _ (hS.summable hθ)
    (fun P => idealClosed_theta_bound hθ hθ1 η P.val (hS.norm_four P.val P.property) x hx)
    (hS.half hθ) hS.small

lemma denominators_theta {θ : ℝ} (hθ : 2 / 3 < θ) (Q : ℝ) (A eta x : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hx : θ ≤ x.re) :
    1 - coordR Q A x (1 / 6) ≠ 0 ∧ 1 - coordV Q (1 / 6) ≠ 0 ∧ 1 - coordD Q eta 1 x ≠ 0 := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  refine ⟨ProbeLocal.one_sub_ne_zero_of_norm_le_half _ ?_,
    ProbeLocal.one_sub_ne_zero_of_norm_le_half _ ?_, ProbeLocal.one_sub_ne_zero_of_norm_le_half _ ?_⟩
  · apply (coordR_norm_le Q hQ0 A x (1 / 6) hA).trans
    apply rpow_le_half Q _ hQ
    norm_num
    linarith
  · rw [coordV_norm Q hQ0]
    apply rpow_le_half Q _ hQ
    norm_num
  · apply (coordD_norm_le Q hQ0 eta 1 x heta (by simp)).trans
    apply rpow_le_half Q _ hQ
    linarith

/-- **The Euler correction is analytic on `Re s > θ`.** -/
theorem globalCorrection_theta_analytic {θ : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1)
    {S : Finset Id} (hS : TailTheta θ S) (η : HeckeFamily.Character) :
    AnalyticOnNhd ℂ (fun x => globalClosedCorrection η S x 1 (1 / 6)) {x : ℂ | θ < x.re} := by
  apply ProbeEuler.normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) (hS.summable hθ)
  · intro P
    apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
    intro x hx
    have hQ : (4 : ℝ) ≤ Ideal.absNorm P.val.val := by exact_mod_cast hS.norm_four P.val P.property
    have hd := denominators_theta hθ _ (actualAPhase η (primaryGenerator P.val.val))
      (HeckeFamily.idealCoeff η P.val.val) x hQ (actualAPhase_norm_le_one η _)
      (HeckeFamily.idealCoeff_norm_le_one η _) (le_of_lt hx)
    exact (unramifiedClosed_differentiableAt _ (by linarith) _ _ 1 x 1 (1 / 6)
      hd.1 hd.2.1 hd.2.2).differentiableWithinAt
  · intro P x hx
    exact idealClosed_theta_bound hθ hθ1 η P.val (hS.norm_four P.val P.property) x (le_of_lt hx)
  · exact hS.half hθ

/-! ## A `θ`-budget exclusion set exists, compatible with OpenAI's own -/

theorem exists_theta_cutoff {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ S : Finset Id,
      (∀ P : PrimeIdeal, Ideal.absNorm P.val ≤ N → P.val ∈ S) → TailTheta θ S := by
  have ht := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (defectTheta θ))).2 (1 / 6) (by norm_num)
  obtain ⟨F, hF⟩ := ht.exists
  let N := max 4 (F.sup (fun P => Ideal.absNorm P.val))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro S hS
  let T := {P : PrimeIdeal // P.val ∉ S}
  have hnot (P : T) : P.val ∉ F := by
    intro hm
    exact P.property (hS P.val ((Finset.le_sup (f := fun P : PrimeIdeal => Ideal.absNorm P.val) hm).trans
      (le_max_right _ _)))
  let inc : T → {P : PrimeIdeal // P ∉ F} := fun P => ⟨P.val, hnot P⟩
  have hi : Function.Injective inc := by
    intro P Q h
    exact Subtype.ext (congrArg (fun P : {P : PrimeIdeal // P ∉ F} => P.val) h)
  constructor
  · intro P hP
    have hn : ¬ Ideal.absNorm P.val ≤ N := fun hn => hP (hS P hn)
    exact (le_max_left _ _).trans (Nat.le_of_lt (Nat.lt_of_not_ge hn))
  · apply le_trans ?_ hF.le
    exact Summable.tsum_le_tsum_of_inj inc hi
      (fun P _ => defectTheta_nonneg θ P.val) (fun _ => le_rfl)
      ((defectTheta_summable hθ).subtype _) ((defectTheta_summable hθ).subtype _)

/-- **The Euler clause of the forced contract, filled for every `2/3 < θ ≤ 1`.** Enlarging any of OpenAI's
exclusion sets by the small primes keeps it a `SourceExclusions` set, and on it OpenAI's own Euler correction is
analytic with `‖H − 1‖ ≤ ½` on `Re s > θ`. -/
theorem euler_clause_theta {θ : ℝ} (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1) {S' : Finset Id}
    (hS' : SourceExclusions S') :
    ∃ S : Finset Id, S' ⊆ S ∧ SourceExclusions S ∧ ∀ η : HeckeFamily.Character,
      AnalyticOnNhd ℂ (PrincipalSignalComparison.sourceCorrection η S) {s : ℂ | θ < s.re} ∧
      ∀ s : ℂ, θ < s.re → ‖PrincipalSignalComparison.sourceCorrection η S s - 1‖ ≤ 1 / 2 := by
  obtain ⟨N, _hN, hcut⟩ := exists_theta_cutoff hθ
  refine ⟨S' ∪ smallPrimeSet N, Finset.subset_union_left, ?_, ?_⟩
  · refine ⟨?_, hS'.bad.trans Finset.subset_union_left,
      SevenEighths.ProbeHighRowFamily.correctionTail_mono hS'.tail Finset.subset_union_left⟩
    intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact hS'.prime P hP
    · exact (Finset.mem_filter.mp hP).2
  · have hT : TailTheta θ (S' ∪ smallPrimeSet N) := by
      apply hcut
      intro P hP
      exact Finset.mem_union_right _ ((mem_smallPrimeSet N P).mpr hP)
    intro η
    exact ⟨globalCorrection_theta_analytic hθ hθ1 hT η,
      fun s hs => globalCorrection_theta_bound hθ hθ1 hT η s (le_of_lt hs)⟩

end Bridge.EulerClauseTheta

end

end OAI

#print axioms OAI.Bridge.EulerClauseTheta.unramifiedClosed_theta_bound
#print axioms OAI.Bridge.EulerClauseTheta.globalCorrection_theta_bound
#print axioms OAI.Bridge.EulerClauseTheta.globalCorrection_theta_analytic
#print axioms OAI.Bridge.EulerClauseTheta.euler_clause_theta
