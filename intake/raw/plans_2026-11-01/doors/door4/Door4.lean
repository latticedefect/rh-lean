import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Matrix.PosDef
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Thesis_GraphCasimir_rh_iff_casimir_ge_quarter
import Theorems.Thm_RH_Thesis_MoebiusDoor_rh_of_mertensSqrt
import Theorems.Thm_RH_Thesis_CasimirMoments_det_hankel_mem_cone_of_rh
import Vendor.Nov01.GraphCasimir
import Vendor.Nov01.CasimirMoments
import Vendor.Nov01.Hadamard
import Vendor.Nov01.Xi
import Vendor.Nov01.Reflection

/-!
# Door 4: the Casimir transfer, plus reflection / Hankel / Mertens (intake, 2026-11-01)
Skeleton `Door4.lean`; ledger `LEDGER.md`. Intake: `sorry` allowed (two remain, both named in the ledger); nothing else forbidden is used.
-/

namespace RH.Door4

open Complex Filter Topology Matrix
open RH.Thesis.GraphCasimir (casimir)

/-! ## A. The reduction layer (proved) -/

/-- The thesis's RH implies Mathlib's. -/
theorem rh_of_thesisRH (h : RH.Thesis.RiemannHypothesis) : _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero ?_
  intro s hs hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have := h s ⟨hz, by linarith, by linarith⟩
    linarith

theorem casimir_re (s : ℂ) : (casimir s).re = s.re - s.re ^ 2 + s.im ^ 2 := by
  simp [casimir, Complex.mul_re]; ring

theorem casimir_im (s : ℂ) : (casimir s).im = s.im * (1 - 2 * s.re) := by
  simp [casimir, Complex.mul_im]; ring

/-- The floor `C ∈ ℝ, C ≥ 1/4` is the critical line (copied from `paths/Casimir.lean`). -/
theorem casimir_floor_iff (s : ℂ) :
    ((casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re) ↔ s.re = 1 / 2 := by
  rw [casimir_re, casimir_im]
  constructor
  · rintro ⟨him, hre⟩
    rcases mul_eq_zero.mp him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg (s.re - 1 / 2)]
    · linarith
  · intro h
    refine ⟨by rw [h]; ring, by rw [h]; nlinarith [sq_nonneg s.im]⟩

/-- **The Casimir transfer** (nontrivial zeros of the thesis form): every nontrivial zero is a limit, in the
Casimir coordinate, of floor points. -/
def CasimirTransfer : Prop :=
  ∀ s : ℂ, RH.Thesis.IsNontrivialZero s →
    ∃ t : ℕ → ℂ, (∀ k, (casimir (t k)).im = 0 ∧ 1 / 4 ≤ (casimir (t k)).re) ∧
      Tendsto (fun k => casimir (t k)) atTop (𝓝 (casimir s))

/-- The floor is closed, so a Casimir transfer gives RH. -/
theorem rh_of_casimirTransfer (h : CasimirTransfer) : RH.Thesis.RiemannHypothesis := by
  rw [RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter]
  intro s hs
  obtain ⟨t, hfloor, hlim⟩ := h s hs
  have hre : Tendsto (fun k => (casimir (t k)).re) atTop (𝓝 (casimir s).re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have him : Tendsto (fun k => (casimir (t k)).im) atTop (𝓝 (casimir s).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  refine ⟨?_, ge_of_tendsto hre (Eventually.of_forall fun k => (hfloor k).2)⟩
  have h0 : (fun k => (casimir (t k)).im) = fun _ => (0 : ℝ) := funext fun k => (hfloor k).1
  rw [h0] at him
  exact (tendsto_nhds_unique tendsto_const_nhds him).symm

/-- **The converse is trivial: the Casimir transfer is not a reason, it IS RH.** Take the constant sequence. -/
theorem casimirTransfer_of_rh (h : RH.Thesis.RiemannHypothesis) : CasimirTransfer := by
  intro s hs
  exact ⟨fun _ => s, fun _ => (RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter.mp h) s hs,
    tendsto_const_nhds⟩

theorem casimirTransfer_iff_rh : CasimirTransfer ↔ RH.Thesis.RiemannHypothesis :=
  ⟨rh_of_casimirTransfer, casimirTransfer_of_rh⟩

theorem rh_of_casimirTransfer_mathlib (h : CasimirTransfer) : _root_.RiemannHypothesis :=
  rh_of_thesisRH (rh_of_casimirTransfer h)

/-! ## B. The graph floor for any Ramanujan spectrum (generalises `casimir_floor_167`, `casimir_floor_41`) -/

/-- `u = 2^{-s}` is an Ihara root of a `3`-regular graph (`q = 2`) with adjacency eigenvalue `lam`. -/
def IharaRoot (lam : ℝ) (s : ℂ) : Prop :=
  2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0

/-- Ramanujan: `lam^2 ≤ 8` forces `|u|^2 = 1/2` for every root of `2u^2 - lam u + 1`. -/
theorem normSq_of_ihara_quadratic {lam : ℝ} (hl : lam ^ 2 ≤ 8) {u : ℂ}
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  rw [Complex.normSq_apply]
  by_cases hy : u.im = 0
  · rw [hy] at hre ⊢
    have h1 : lam * u.re = 2 * u.re ^ 2 + 1 := by nlinarith
    have h2 : (2 * u.re ^ 2 - 1) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (lam * u.re), sq_nonneg u.re, mul_nonneg (sq_nonneg u.re) (by linarith : (0:ℝ) ≤ 8 - lam ^ 2)]
    have h3 : 2 * u.re ^ 2 - 1 = 0 := by nlinarith [sq_nonneg (2 * u.re ^ 2 - 1)]
    nlinarith
  · have h4 : lam = 4 * u.re := by
      have : u.im * (4 * u.re - lam) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · linarith
    rw [h4] at hre
    nlinarith

theorem re_half_of_normSq (s : ℂ) (h : Complex.normSq ((2 : ℂ) ^ (-s)) = 1 / 2) : s.re = 1 / 2 := by
  rw [Complex.normSq_eq_norm_sq] at h
  have h2 : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s).re := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)
    simpa using this
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
  have h3 : (2 : ℝ) ^ ((-s).re * ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [h]; norm_num
  rw [Real.rpow_right_inj (by norm_num) (by norm_num)] at h3
  simp at h3
  linarith

/-- **Any Ramanujan eigenvalue puts its Ihara roots on the floor.** -/
theorem casimir_floor_of_ramanujan {lam : ℝ} (hl : lam ^ 2 ≤ 8) {s : ℂ} (hs : IharaRoot lam s) :
    (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re :=
  (casimir_floor_iff s).mpr (re_half_of_normSq s (normSq_of_ihara_quadratic hl hs))


/-! ## E. The explicit formula for the Casimir moments (zero side = prime side) -/

section Explicit

open RH.Thesis RH.Thesis.Xi RH.Thesis.CasimirMoments

/-- For real `s` outside `[0,1]` the Hadamard terms `m_ρ (1/(s-ρ) + 1/ρ)` are summable. -/
lemma summable_hadamard_term (s : ℝ) (hs : s < 0 ∨ 1 < s) :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / ((s : ℂ) - u.val) + 1 / u.val)) := by
  obtain ⟨d, hd, hds⟩ : ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < 1 → d ≤ |s - x| := by
    rcases hs with h | h
    · exact ⟨-s, by linarith, fun x hx _ => by rw [abs_of_neg (by linarith)]; linarith⟩
    · exact ⟨s - 1, by linarith, fun x _ hx => by rw [abs_of_pos (by linarith)]; linarith⟩
  have hK := (xiZeros_summable_divisor_inv_sq_vendored).mul_left (|s| * (1 + |s| / d))
  refine Summable.of_norm_bounded hK fun u => ?_
  have hu := re_pos_lt_one_of_xiZero u.property
  have hu0 : u.val ≠ 0 := xiZero_ne_zero u
  have hsu : d ≤ ‖(s : ℂ) - u.val‖ := by
    calc d ≤ |s - u.val.re| := hds _ hu.1 hu.2
      _ = |((s : ℂ) - u.val).re| := by simp
      _ ≤ ‖(s : ℂ) - u.val‖ := Complex.abs_re_le_norm _
  have hsu0 : (s : ℂ) - u.val ≠ 0 := by
    intro h; rw [h, norm_zero] at hsu; linarith
  have hnu : 0 < ‖u.val‖ := norm_pos_iff.mpr hu0
  have hnsu : 0 < ‖(s : ℂ) - u.val‖ := lt_of_lt_of_le hd hsu
  have hle : ‖u.val‖ ≤ (1 + |s| / d) * ‖(s : ℂ) - u.val‖ := by
    have h1 : ‖u.val‖ ≤ ‖(s : ℂ) - u.val‖ + ‖(s : ℂ)‖ := by
      calc ‖u.val‖ = ‖(s : ℂ) - ((s : ℂ) - u.val)‖ := by ring_nf
        _ ≤ ‖(s : ℂ)‖ + ‖(s : ℂ) - u.val‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h2 : ‖(s : ℂ)‖ ≤ |s| / d * ‖(s : ℂ) - u.val‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [abs_nonneg s]
    nlinarith
  have hd0 : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) := xiDivisor_nonneg u.val
  have hform : (1 / ((s : ℂ) - u.val) + 1 / u.val) = (s : ℂ) / (u.val * ((s : ℂ) - u.val)) := by
    field_simp
    ring
  rw [hform, norm_mul, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hm : |(xiDivisor u.val : ℝ)| = (xiDivisor u.val : ℝ) := abs_of_nonneg hd0
  have key : |s| / (‖u.val‖ * ‖(s : ℂ) - u.val‖) ≤ |s| * (1 + |s| / d) / ‖u.val‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg s) hnu.le)
    nlinarith
  rw [hm]
  calc (xiDivisor u.val : ℝ) * (|s| / (‖u.val‖ * ‖(s : ℂ) - u.val‖))
      ≤ (xiDivisor u.val : ℝ) * (|s| * (1 + |s| / d) / ‖u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left key hd0
    _ = |s| * (1 + |s| / d) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring

/-- `ξ` has no zero on the real axis outside `[0,1]`. -/
lemma xi_ne_zero_real (s : ℝ) (hs : s < 0 ∨ 1 < s) : xi (s : ℂ) ≠ 0 := by
  intro h
  have h1 := (xi_zero_iff_vendored _).mp h
  have h2 := h1.2
  simp only [Complex.ofReal_re] at h2
  rcases hs with hs | hs <;> linarith [h2.1, h2.2]

/-- The reflection on the log-derivative: `ξ'/ξ (1 - s) = - ξ'/ξ (s)`. -/
lemma logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by
  have hfun : (xi ∘ fun z : ℂ => 1 - z) = xi := funext fun z => by
    simp [RH.Thesis.Reflection.xi_one_sub_vendored]
  have h := logDeriv_comp (f := xi) (g := fun z : ℂ => 1 - z) (x := s)
    (xi_differentiable_vendored.differentiableAt) (by fun_prop)
  rw [hfun] at h
  simp at h
  linear_combination h

/-- **The zero-moment of the Casimir atoms is the log-derivative of `ξ`** (explicit formula, Hadamard form):
for `C₀ = a(1-a) < 0` (`a > 1`), `m_0(C₀) = ½ ∑_ρ m_ρ/(C(ρ) - C₀) = (ξ'/ξ)(a)/(2a-1)`. -/
theorem moment_zero_eq_logDeriv (a : ℝ) (ha : 1 < a) :
    moment (a * (1 - a)) 0 = logDeriv xi (a : ℂ) / (2 * (a : ℂ) - 1) := by
  obtain ⟨B, hB⟩ := logDeriv_xi_eq_add_tsum_vendored
  have hb : (1 - a) < 0 := by linarith
  have sa := summable_hadamard_term a (Or.inr ha)
  have sb := summable_hadamard_term (1 - a) (Or.inl hb)
  have hLa := hB (a : ℂ) (xi_ne_zero_real a (Or.inr ha))
  have hLb := hB ((1 - a : ℝ) : ℂ) (xi_ne_zero_real (1 - a) (Or.inl hb))
  have hrefl : logDeriv xi ((1 - a : ℝ) : ℂ) = - logDeriv xi (a : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]; exact logDeriv_xi_one_sub _
  have hdiff : logDeriv xi (a : ℂ) - logDeriv xi ((1 - a : ℝ) : ℂ) =
      ∑' u : XiZeros, ((xiDivisor u.val : ℂ) * (1 / ((a : ℂ) - u.val) + 1 / u.val)
        - (xiDivisor u.val : ℂ) * (1 / (((1 - a : ℝ) : ℂ) - u.val) + 1 / u.val)) := by
    rw [Summable.tsum_sub sa sb, hLa, hLb]; ring
  have h2a : (2 * (a : ℂ) - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpt : ∀ u : XiZeros, momentTerm (a * (1 - a)) 0 u = (1 / (2 * (a : ℂ) - 1)) *
      ((xiDivisor u.val : ℂ) * (1 / ((a : ℂ) - u.val) + 1 / u.val)
        - (xiDivisor u.val : ℂ) * (1 / (((1 - a : ℝ) : ℂ) - u.val) + 1 / u.val)) := by
    intro u
    have hu := re_pos_lt_one_of_xiZero u.property
    have hu0 : u.val ≠ 0 := xiZero_ne_zero u
    have hua : (a : ℂ) - u.val ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hu.2]
    have hub : ((1 - a : ℝ) : ℂ) - u.val ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [hu.1]
    have hcas : casimir u.val - ((a * (1 - a) : ℝ) : ℂ)
        = -(((a : ℂ) - u.val) * (((1 - a : ℝ) : ℂ) - u.val)) := by
      simp only [casimir, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have alg : ∀ (x y m w : ℂ), x ≠ 0 → y ≠ 0 → x - y ≠ 0 →
        m * (-(x * y))⁻¹ ^ (0 + 1) = 1 / (x - y) * (m * (1 / x + w) - m * (1 / y + w)) := by
      intro x y m w hx hy hxy
      have hxy' : x * y ≠ 0 := mul_ne_zero hx hy
      rw [zero_add, pow_one, inv_neg]
      have e1 : (1 / x + w) - (1 / y + w) = -(x - y) / (x * y) := by
        field_simp
        ring
      rw [← mul_sub, e1]
      field_simp
    unfold momentTerm atom
    rw [hcas, show (2 * (a : ℂ) - 1) = ((a : ℂ) - u.val) - (((1 - a : ℝ) : ℂ) - u.val) by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring]
    exact alg _ _ _ _ hua hub (by rw [← show (2 * (a : ℂ) - 1) = ((a : ℂ) - u.val) - (((1 - a : ℝ) : ℂ) - u.val) by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring]; exact h2a)
  unfold moment
  rw [tsum_congr hpt, tsum_mul_left, ← hdiff, hrefl]
  field_simp
  ring

/-- The archimedean factor: `ξ(s) = A(s) ζ(s)` with `A(s) = s(s-1)/2 · π^{-s/2} Γ(s/2)` for `s ≠ 0, 1`. -/
noncomputable def archFactor (s : ℂ) : ℂ := s * (s - 1) / 2 * Complex.Gammaℝ s

lemma xi_eq_archFactor_mul {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hre : 0 < s.re) :
    xi s = archFactor s * riemannZeta s := by
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  unfold xi archFactor
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  field_simp
  ring

lemma archFactor_differentiableAt {s : ℂ} (hre : 0 < s.re) : DifferentiableAt ℂ archFactor s := by
  unfold archFactor Complex.Gammaℝ
  have hs2 : ∀ n : ℕ, s / 2 ≠ -n := fun n h => by
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s := by
    refine DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hG : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs2).comp s (by fun_prop)
  fun_prop

lemma archFactor_ne_zero {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hre : 0 < s.re) : archFactor s ≠ 0 := by
  unfold archFactor
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  exact mul_ne_zero (by simp [h0, h1'']) (Complex.Gammaℝ_ne_zero_of_re_pos hre)

/-- **The log-derivative of `ξ` splits into the archimedean part and `ζ'/ζ`** at real `a > 1`. -/
theorem logDeriv_xi_real (a : ℝ) (ha : 1 < a) :
    logDeriv xi (a : ℂ) = logDeriv archFactor (a : ℂ) + logDeriv riemannZeta (a : ℂ) := by
  have hre : 0 < (a : ℂ).re := by simp; linarith
  have h0 : (a : ℂ) ≠ 0 := fun h => by simp [h] at hre
  have h1 : (a : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hev : xi =ᶠ[𝓝 (a : ℂ)] fun s => archFactor s * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (a : ℂ).re by simpa using ha)] with s hs
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    exact xi_eq_archFactor_mul hs0 hs1 (by linarith)
  have hz : riemannZeta (a : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using ha.le)
  have hzd : DifferentiableAt ℂ riemannZeta (a : ℂ) := differentiableAt_riemannZeta h1
  have h2 : logDeriv xi (a : ℂ) = logDeriv (fun s => archFactor s * riemannZeta s) (a : ℂ) := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [h2]
  exact logDeriv_mul (a : ℂ) (archFactor_ne_zero h0 h1 hre) hz (archFactor_differentiableAt hre) hzd

/-- **The explicit formula for the zero Casimir moment (zero side = archimedean part + prime side).**
For `C₀ = a(1-a) < 0`, `m_0(C₀) = ½ ∑_ρ m_ρ/(C(ρ) - C₀) = (A'/A(a) - ∑_n Λ(n) n^{-a}) / (2a - 1)`.
The prime side is the von Mangoldt function; no Brandt datum appears. -/
theorem moment_zero_explicit (a : ℝ) (ha : 1 < a) :
    moment (a * (1 - a)) 0 = (logDeriv archFactor (a : ℂ) -
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (a : ℂ)) / (2 * (a : ℂ) - 1) := by
  rw [moment_zero_eq_logDeriv a ha, logDeriv_xi_real a ha]
  have hvm := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (a : ℂ)) (by simpa using ha)
  have hzl : logDeriv riemannZeta (a : ℂ) =
      - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (a : ℂ) := by
    rw [logDeriv_apply]
    have : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (a : ℂ) =
        - deriv riemannZeta (a : ℂ) / riemannZeta (a : ℂ) := hvm
    rw [this]; ring
  rw [hzl]
  ring

end Explicit

/-! ## C. The Hankel route: finite-level positivity, limit, and the (open) converse -/

section Hankel

open RH.Thesis RH.Thesis.Xi RH.Thesis.CasimirMoments
open scoped ComplexOrder

/-- **Positive atoms give a PSD Hankel matrix** (at every finite level this is what Ramanujan buys). -/
theorem hankel_posSemidef_of_atoms {ι : Type} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ℕ) :
    (hankel (fun k => ∑ i, (w i : ℂ) * (x i : ℂ) ^ k) h).PosSemidef := by
  have hmat : hankel (fun k => ∑ i, (w i : ℂ) * (x i : ℂ) ^ k) h =
      ∑ i, (w i : ℂ) • Matrix.vecMulVec (fun j : Fin h => (x i : ℂ) ^ (j : ℕ))
        (star fun j : Fin h => (x i : ℂ) ^ (j : ℕ)) := by
    ext p q
    simp [hankel, Matrix.sum_apply, Matrix.vecMulVec_apply, pow_add]
  rw [hmat]
  refine Matrix.posSemidef_sum _ (fun i _ => ?_)
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hw i)

/-- The set of PSD matrices is closed. -/
theorem isClosed_posSemidef (h : ℕ) : IsClosed {M : Matrix (Fin h) (Fin h) ℂ | M.PosSemidef} := by
  have hset : {M : Matrix (Fin h) (Fin h) ℂ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ x : Fin h → ℂ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  refine (isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id).inter
    (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const
    (Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const))

/-- Limits of PSD Hankel matrices (moment-wise, along any nontrivial filter) are PSD. -/
theorem hankel_posSemidef_of_tendsto {J : Type*} {l : Filter J} [l.NeBot] (m : J → ℕ → ℂ) (m' : ℕ → ℂ)
    (hlim : ∀ k, Tendsto (fun j => m j k) l (𝓝 (m' k)))
    (hpsd : ∀ j h, (hankel (m j) h).PosSemidef) (h : ℕ) : (hankel m' h).PosSemidef := by
  have hm : Tendsto (fun j => hankel (m j) h) l (𝓝 (hankel m' h)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa [hankel] using hlim ((i : ℕ) + (j : ℕ))
  exact (isClosed_posSemidef h).mem_of_tendsto hm (Eventually.of_forall fun j => hpsd j h)

/-- **RH makes the full Casimir Hankel matrices PSD** (strengthens the sealed `det_hankel_mem_cone_of_rh`
from determinants to positive semidefiniteness). -/
theorem hankel_moment_posSemidef_of_rh (hRH : RH.Thesis.RiemannHypothesis) (C₀ : ℝ) (hC : C₀ < 0)
    (h : ℕ) : (hankel (moment C₀) h).PosSemidef := by
  have hatom := atom_mem_cone_of_rh hRH C₀ hC
  refine hankel_posSemidef_of_tendsto (l := (atTop : Filter (Finset XiZeros)))
    (fun S k => finiteMoment C₀ S k) (moment C₀) (fun k => tendsto_finiteMoment C₀ hC k)
    (fun S h' => ?_) h
  have key : (fun k => finiteMoment C₀ S k) = fun k => ∑ u : S,
      (((1 / 2 : ℝ) * (xiDivisor u.1.val : ℝ) * (atom C₀ u.1).re : ℝ) : ℂ) *
        (((atom C₀ u.1).re : ℝ) : ℂ) ^ k := by
    funext k
    unfold finiteMoment momentTerm
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu : atom C₀ u.1 = (((atom C₀ u.1).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [(hatom u.1).1])
    conv_lhs => rw [pow_succ, hu]
    push_cast
    ring
  rw [key]
  have hw : ∀ u : S, 0 ≤ (1 / 2 : ℝ) * (xiDivisor u.1.val : ℝ) * (atom C₀ u.1).re := fun u =>
    mul_nonneg (mul_nonneg (by norm_num) (xiDivisor_nonneg u.1.val)) (hatom u.1).2.le
  exact hankel_posSemidef_of_atoms (ι := S)
    (fun u => (1 / 2 : ℝ) * (xiDivisor u.1.val : ℝ) * (atom C₀ u.1).re)
    (fun u => (atom C₀ u.1).re) hw h'

/-- **The converse, the one open lemma of the Hankel route (TRUE, RH-strength).** If the Casimir moment
sequence of the zeros has all Hankel matrices PSD (at a single `C₀ < 0`), then RH.
Proof sketch (not formalised): test with `p(x)` vanishing at all atoms of modulus `≥ ε` except a non-real pair
`r₀, r̄₀`; the quadratic form is `½ ∑ m_ρ r_ρ p(r_ρ)²`, the pair contributes `Re(r₀ p(r₀)²)` which a real linear factor
can make negative, the tail is `O(∑_{|r_ρ|<ε} m_ρ |r_ρ|) → 0`. -/
theorem rh_of_hankel_moment_posSemidef (C₀ : ℝ) (hC : C₀ < 0)
    (hpsd : ∀ h, (hankel (moment C₀) h).PosSemidef) : RH.Thesis.RiemannHypothesis := by
  sorry

/-- **The Hankel route is exactly RH.** -/
theorem hankel_psd_iff_rh (C₀ : ℝ) (hC : C₀ < 0) :
    (∀ h, (hankel (moment C₀) h).PosSemidef) ↔ RH.Thesis.RiemannHypothesis :=
  ⟨rh_of_hankel_moment_posSemidef C₀ hC, fun hRH h => hankel_moment_posSemidef_of_rh hRH C₀ hC h⟩

end Hankel

/-! ## D. The tower: finite-level Casimir atoms from Ramanujan spectra, and the (open) limit statement -/

section Tower

open RH.Thesis RH.Thesis.Xi RH.Thesis.CasimirMoments
open scoped ComplexOrder

/-- Finite-level Casimir data: floor values `c_i ≥ 1/4` with nonnegative weights. At level `j` of a Brandt tower these
are `Re C(s)` for the lifts `s` of the Ihara roots of the photon-free eigenvalues (the lift is a choice in the
period lattice `2πi/log 2`; this is where the data stops determining anything). -/
structure LevelAtoms where
  n : ℕ
  c : Fin n → ℝ
  w : Fin n → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  floor : ∀ i, 1 / 4 ≤ c i

/-- The level-`j` Casimir resolvent moment `∑ w_i r_i^{k+1}`, `r_i = 1/(c_i - C₀)` (same normal form as
`CasimirMoments.moment`). -/
noncomputable def LevelAtoms.moment (L : LevelAtoms) (C₀ : ℝ) (k : ℕ) : ℂ :=
  ∑ i, ((L.w i : ℝ) : ℂ) * ((((L.c i - C₀)⁻¹ : ℝ)) : ℂ) ^ (k + 1)

/-- **Level atoms from a Ramanujan spectrum**: each photon-free eigenvalue `lam_i` with `lam_i^2 ≤ 8` and any Ihara
root `s_i` of it gives a floor point (sealed Ramanujan certificates at 167, 41, 83 supply the hypothesis `hl`). -/
noncomputable def LevelAtoms.ofIhara {n : ℕ} (lam : Fin n → ℝ) (hl : ∀ i, lam i ^ 2 ≤ 8) (s : Fin n → ℂ)
    (hs : ∀ i, IharaRoot (lam i) (s i)) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : LevelAtoms where
  n := n
  c := fun i => (casimir (s i)).re
  w := w
  w_nonneg := hw
  floor := fun i => (casimir_floor_of_ramanujan (hl i) (hs i)).2

/-- **At every finite level the Casimir Hankel matrices are PSD** (positive atoms): this is the whole of what
Ramanujan gives. -/
theorem LevelAtoms.hankel_posSemidef (L : LevelAtoms) {C₀ : ℝ} (hC : C₀ < 0) (h : ℕ) :
    (hankel (L.moment C₀) h).PosSemidef := by
  have hr : ∀ i, 0 < (L.c i - C₀)⁻¹ := fun i => inv_pos.mpr (by linarith [L.floor i])
  have key : L.moment C₀ = fun k => ∑ i, (((L.w i * (L.c i - C₀)⁻¹ : ℝ)) : ℂ) *
      (((L.c i - C₀)⁻¹ : ℝ) : ℂ) ^ k := by
    funext k
    unfold LevelAtoms.moment
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [key]
  exact hankel_posSemidef_of_atoms (ι := Fin L.n) (fun i => L.w i * (L.c i - C₀)⁻¹)
    (fun i => (L.c i - C₀)⁻¹) (fun i => mul_nonneg (L.w_nonneg i) (hr i).le) h

/-- The limit statement: the zeros' Casimir moments are limits of finite-level moments. -/
def HankelLimit (C₀ : ℝ) : Prop :=
  ∃ T : ℕ → LevelAtoms, ∀ k, Tendsto (fun j => (T j).moment C₀ k) atTop (𝓝 (moment C₀ k))

/-- PSD passes to the limit. -/
theorem hankel_psd_of_hankelLimit {C₀ : ℝ} (hC : C₀ < 0) (hL : HankelLimit C₀) (h : ℕ) :
    (hankel (moment C₀) h).PosSemidef := by
  obtain ⟨T, hT⟩ := hL
  exact hankel_posSemidef_of_tendsto (fun j k => (T j).moment C₀ k) (moment C₀) hT
    (fun j h' => (T j).hankel_posSemidef hC h') h

/-- **The tower route reduces RH to the limit statement `HankelLimit`** (sorry only through
`rh_of_hankel_moment_posSemidef`). -/
theorem rh_of_hankelLimit {C₀ : ℝ} (hC : C₀ < 0) (hL : HankelLimit C₀) : RH.Thesis.RiemannHypothesis :=
  rh_of_hankel_moment_posSemidef C₀ hC (hankel_psd_of_hankelLimit hC hL)

/-- Mathlib form. -/
theorem rh_of_hankelLimit_mathlib {C₀ : ℝ} (hC : C₀ < 0) (hL : HankelLimit C₀) : _root_.RiemannHypothesis :=
  rh_of_thesisRH (rh_of_hankelLimit hC hL)

/-- **The limit statement is no weaker than RH (and no stronger):** under RH the finite exhaustions of the zero
set are towers (positive atoms `C(ρ)`, weights `½ m_ρ`). Not formalised: bookkeeping of an exhaustion
`S_j ↑ XiZeros` and `S_j ≃ Fin n_j`; the content is `tendsto_finiteMoment`. -/
theorem hankelLimit_of_rh (hRH : RH.Thesis.RiemannHypothesis) {C₀ : ℝ} (hC : C₀ < 0) : HankelLimit C₀ := by
  have : Countable XiZeros := xiZeroSet_countable.to_subtype
  obtain ⟨S, hS⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset XiZeros))
  have hfl : ∀ u : XiZeros, (casimir u.val).im = 0 ∧ 1 / 4 ≤ (casimir u.val).re := fun u =>
    (RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter.mp hRH) u.val ((xi_zero_iff_vendored u.val).mp u.property)
  refine ⟨fun j => ⟨(S j).card, fun i => (casimir ((S j).equivFin.symm i).1.val).re,
    fun i => (1 / 2 : ℝ) * (xiDivisor ((S j).equivFin.symm i).1.val : ℝ),
    fun i => mul_nonneg (by norm_num) (xiDivisor_nonneg _), fun i => (hfl _).2⟩, fun k => ?_⟩
  have heq : (fun j => (⟨(S j).card, fun i => (casimir ((S j).equivFin.symm i).1.val).re,
      fun i => (1 / 2 : ℝ) * (xiDivisor ((S j).equivFin.symm i).1.val : ℝ),
      fun i => mul_nonneg (by norm_num) (xiDivisor_nonneg _), fun i => (hfl _).2⟩ : LevelAtoms).moment C₀ k)
      = fun j => finiteMoment C₀ (S j) k := by
    funext j
    unfold LevelAtoms.moment finiteMoment
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (S j)]
    rw [← Equiv.sum_comp (S j).equivFin.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold momentTerm atom
    have hc : casimir ((S j).equivFin.symm i).1.val = (((casimir ((S j).equivFin.symm i).1.val).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [(hfl _).1])
    rw [hc]
    push_cast
    ring
  rw [heq]
  exact (tendsto_finiteMoment C₀ hC k).comp hS

/-- **THE WALL (RH-strength as written).** A tower of Ramanujan spectra (each `lam` with `lam^2 ≤ 8`, lifted along
`IharaRoot`, arbitrary nonnegative weights) whose resolvent moments converge to the zero moments. By `rh_of_hankelLimit`
any proof of this is a proof of RH; conversely under RH it holds (take the levels to be exhaustions of the zero set,
`lam = 2√2 cos(γ log 2)`, `s = ρ`; not formalised), so it is not stronger. NOTE the quantifier: `lam j` is an arbitrary
Ramanujan spectrum, NOT the photon-free spectrum of an actual Brandt matrix `B₂(p_j)`. Tying `lam j` to the actual
Brandt spectra (with the uniform weights) makes the statement FALSE: by Serre's equidistribution the limit
measure is the absolutely continuous `2`-adic Plancherel measure while the zero measure is atomic, and both are
determinate on a compact interval. -/
def BrandtZeroTrace (C₀ : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (lam : ∀ j, Fin (n j) → ℝ) (hl : ∀ j i, lam j i ^ 2 ≤ 8) (s : ∀ j, Fin (n j) → ℂ)
    (hs : ∀ j i, IharaRoot (lam j i) (s j i)) (w : ∀ j, Fin (n j) → ℝ) (hw : ∀ j i, 0 ≤ w j i),
    ∀ k, Tendsto (fun j => (LevelAtoms.ofIhara (lam j) (hl j) (s j) (hs j) (w j) (hw j)).moment C₀ k)
      atTop (𝓝 (moment C₀ k))

theorem hankelLimit_of_brandtZeroTrace {C₀ : ℝ} (h : BrandtZeroTrace C₀) : HankelLimit C₀ := by
  obtain ⟨n, lam, hl, s, hs, w, hw, hlim⟩ := h
  exact ⟨fun j => LevelAtoms.ofIhara (lam j) (hl j) (s j) (hs j) (w j) (hw j), hlim⟩

/-- **The Brandt tower route gives Mathlib's RH** (all content in `BrandtZeroTrace` and the Hankel converse). -/
theorem rh_of_brandtZeroTrace {C₀ : ℝ} (hC : C₀ < 0) (h : BrandtZeroTrace C₀) : _root_.RiemannHypothesis :=
  rh_of_hankelLimit_mathlib hC (hankelLimit_of_brandtZeroTrace h)

end Tower

/-! ## F. The Mertens door -/

section Mertens

open RH.Thesis.MoebiusDoor

theorem rh_of_mertensSqrt_mathlib (h : MertensSqrt) : _root_.RiemannHypothesis :=
  rh_of_thesisRH (RH.Thesis.MoebiusDoor.rh_of_mertensSqrt h)

/-- Classical (Littlewood 1912, Titchmarsh 14.27): RH implies `M(x) = O(x^{1/2+ε})`. TRUE, not in Mathlib,
needs Perron's formula and zero-density; with the sealed converse it makes the Mertens door an equivalence, so it
adds no independent content. -/
theorem mertensSqrt_of_rh (h : RH.Thesis.RiemannHypothesis) : MertensSqrt := by
  sorry

end Mertens

end RH.Door4
