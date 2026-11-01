import Plans.Nov01.GraphCasimir
import Plans.Nov01.Andreief
import Plans.Nov01.Hadamard
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Casimir resolvent moments of the zeta zeros, and their Hankel determinants

For `C₀ < 0` each zero `ρ` of `ξ` gives the atom `r_ρ = 1/(casimir ρ − C₀)`, and the moments are
`m_k = ½ ∑_ρ m_ρ r_ρ^{k+1}` (`m_ρ` the multiplicity `xiDivisor ρ`). They are the Taylor coefficients at
`C₀` of `½ ∑_ρ m_ρ /(casimir ρ − C)`; at `C₀ = −20` the atom is `CasimirMomentPair.casimirPole`.

Proved here:
* `re_casimir_sub_ge`: for a zero `ρ`, `Re(casimir ρ − C₀) ≥ (Im ρ)² − C₀` (the zeros lie in `0 < Re < 1`);
* `norm_casimir_sub_ge`: `‖casimir ρ − C₀‖ ≥ min 1 (−C₀) · ‖ρ‖²`, so the atoms are `O(1/‖ρ‖²)`;
* `summable_momentTerm`: every moment series converges absolutely (from
  `Hadamard.xiZeros_summable_divisor_inv_sq`);
* `factorial_mul_det_finiteHankel`: for any finite set `S` of zeros, `h!` times the `h × h` Hankel
  determinant of the truncated moments is `∑_{x : Fin h → S} ∏ᵢ c(xᵢ) · (∏_{i<j} (r_{x j} − r_{x i}))²`
  with `c = ½ m_ρ r_ρ` (Andréief, `RHClose.Andreief.andreief_finite`, and `Matrix.det_vandermonde`).

A conjugate pair `r, r̄` in one tuple contributes `(r̄ − r)² = −4 (Im r)²`, the mechanism of
`CasimirMomentPair`. This file does not assert the sign of any full Hankel determinant.

Corpus: `RiemannHypothesis/Hadamard.lean` (`XiZeros`, `xiDivisor`, `xiDivisor_nonneg`,
`xiZeros_summable_divisor_inv_sq`), `RiemannHypothesis/Xi.lean` (`xi_zero_iff`),
`RHClose/GraphCasimir.lean` (`casimir`), `RHClose/Andreief.lean`, Mathlib `Matrix.det_vandermonde`.
-/

namespace RHClose.CasimirMoments

open RiemannHypothesis RiemannHypothesis.Xi RHClose.GraphCasimir

noncomputable section

/-- The zeros of `ξ` lie in the open critical strip. -/
theorem re_pos_lt_one_of_xiZero {u : ℂ} (hu : xi u = 0) : 0 < u.re ∧ u.re < 1 := by
  have h := (xi_zero_iff u).mp hu
  exact ⟨h.2.1, h.2.2⟩

/-- `Re(casimir ρ − C₀) = Re ρ (1 − Re ρ) + (Im ρ)² − C₀ ≥ (Im ρ)² − C₀` on the zeros. -/
theorem re_casimir_sub_ge {u : ℂ} (hu : xi u = 0) (C₀ : ℝ) :
    u.im ^ 2 - C₀ ≤ (casimir u - C₀).re := by
  obtain ⟨h0, h1⟩ := re_pos_lt_one_of_xiZero hu
  have : (casimir u - C₀).re = u.re * (1 - u.re) + u.im ^ 2 - C₀ := by
    simp [casimir, Complex.mul_re, Complex.sub_re]
    ring
  rw [this]
  nlinarith [mul_pos h0 (sub_pos.mpr h1)]

/-- For `C₀ < 0` the Casimir distance grows like `‖ρ‖²`. -/
theorem norm_casimir_sub_ge {u : ℂ} (hu : xi u = 0) {C₀ : ℝ} (hC : C₀ < 0) :
    min 1 (-C₀) * ‖u‖ ^ 2 ≤ ‖casimir u - C₀‖ := by
  obtain ⟨h0, h1⟩ := re_pos_lt_one_of_xiZero hu
  have hre := re_casimir_sub_ge hu C₀
  have hnorm : ‖u‖ ^ 2 ≤ 1 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hm1 : min 1 (-C₀) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (-C₀) ≤ -C₀ := min_le_right _ _
  have hm0 : 0 < min 1 (-C₀) := lt_min one_pos (by linarith)
  calc min 1 (-C₀) * ‖u‖ ^ 2 ≤ min 1 (-C₀) * (1 + u.im ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm hm0.le
    _ ≤ u.im ^ 2 - C₀ := by nlinarith [sq_nonneg u.im]
    _ ≤ (casimir u - C₀).re := hre
    _ ≤ ‖casimir u - C₀‖ := Complex.re_le_norm _

theorem casimir_sub_ne_zero {u : ℂ} (hu : xi u = 0) {C₀ : ℝ} (hC : C₀ < 0) :
    casimir u - C₀ ≠ 0 := by
  intro h
  have hre := re_casimir_sub_ge hu C₀
  rw [h, Complex.zero_re] at hre
  nlinarith [sq_nonneg u.im]

/-- The atom of a zero. -/
def atom (C₀ : ℝ) (u : XiZeros) : ℂ := (casimir u.val - C₀)⁻¹

theorem norm_atom_le_inv (C₀ : ℝ) (hC : C₀ < 0) (u : XiZeros) :
    ‖atom C₀ u‖ ≤ 1 / (-C₀) := by
  have hre := re_casimir_sub_ge u.property C₀
  have hpos : 0 < -C₀ := by linarith
  have hle : -C₀ ≤ ‖casimir u.val - C₀‖ :=
    le_trans (by nlinarith [sq_nonneg u.val.im]) (hre.trans (Complex.re_le_norm _))
  unfold atom
  rw [norm_inv, one_div]
  exact inv_anti₀ hpos hle

theorem norm_atom_le (C₀ : ℝ) (hC : C₀ < 0) (u : XiZeros) :
    ‖atom C₀ u‖ ≤ (1 / min 1 (-C₀)) * (1 / ‖u.val‖ ^ 2) := by
  have hm0 : 0 < min 1 (-C₀) := lt_min one_pos (by linarith)
  have hu0 : 0 < ‖u.val‖ := by
    have := (re_pos_lt_one_of_xiZero u.property).1
    exact norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this)
  have hlow := norm_casimir_sub_ge u.property hC
  have hpos : 0 < min 1 (-C₀) * ‖u.val‖ ^ 2 := mul_pos hm0 (pow_pos hu0 2)
  unfold atom
  rw [norm_inv]
  calc ‖casimir u.val - C₀‖⁻¹ ≤ (min 1 (-C₀) * ‖u.val‖ ^ 2)⁻¹ := inv_anti₀ hpos hlow
    _ = (1 / min 1 (-C₀)) * (1 / ‖u.val‖ ^ 2) := by rw [mul_inv, one_div, one_div]

/-- The `k`-th moment term of a zero. -/
def momentTerm (C₀ : ℝ) (k : ℕ) (u : XiZeros) : ℂ :=
  (xiDivisor u.val : ℂ) * atom C₀ u ^ (k + 1)

theorem summable_momentTerm (C₀ : ℝ) (hC : C₀ < 0) (k : ℕ) :
    Summable (momentTerm C₀ k) := by
  have hm0 : 0 < min 1 (-C₀) := lt_min one_pos (by linarith)
  have hs := (xiZeros_summable_divisor_inv_sq).mul_left ((1 / (-C₀)) ^ k * (1 / min 1 (-C₀)))
  refine Summable.of_norm_bounded hs fun u => ?_
  have hd : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) := xiDivisor_nonneg u.val
  have h1 := norm_atom_le_inv C₀ hC u
  have h2 := norm_atom_le C₀ hC u
  have hk : ‖atom C₀ u‖ ^ k ≤ (1 / (-C₀)) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
  have hc : 0 ≤ 1 / (-C₀) := by rw [one_div]; exact inv_nonneg.mpr (by linarith)
  unfold momentTerm
  rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hd, norm_pow, pow_succ]
  calc (xiDivisor u.val : ℝ) * (‖atom C₀ u‖ ^ k * ‖atom C₀ u‖)
      ≤ (xiDivisor u.val : ℝ) * ((1 / (-C₀)) ^ k * ((1 / min 1 (-C₀)) * (1 / ‖u.val‖ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hd
        exact mul_le_mul hk h2 (norm_nonneg _) (pow_nonneg hc k)
    _ = (1 / (-C₀)) ^ k * (1 / min 1 (-C₀)) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
        ring

/-- The Casimir resolvent moment `m_k = ½ ∑_ρ m_ρ r_ρ^{k+1}`. -/
def moment (C₀ : ℝ) (k : ℕ) : ℂ := (1 / 2 : ℂ) * ∑' u : XiZeros, momentTerm C₀ k u

/-- Moments truncated to a finite set of zeros. -/
def finiteMoment (C₀ : ℝ) (S : Finset XiZeros) (k : ℕ) : ℂ :=
  (1 / 2 : ℂ) * ∑ u ∈ S, momentTerm C₀ k u

/-- The `h × h` Hankel matrix of a moment sequence. -/
def hankel (m : ℕ → ℂ) (h : ℕ) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j => m ((i : ℕ) + (j : ℕ))

/-- **Andréief for the truncated Casimir moments.** `h!` times the Hankel determinant is a sum over
`h`-tuples of zeros of the weights times a squared Vandermonde of the atoms. -/
theorem factorial_mul_det_finiteHankel (C₀ : ℝ) (S : Finset XiZeros) (h : ℕ) :
    (h.factorial : ℂ) * (hankel (finiteMoment C₀ S) h).det =
      ∑ x : Fin h → S, (∏ i, ((1 / 2 : ℂ) * (xiDivisor (x i).1.val : ℂ) * atom C₀ (x i).1)) *
        (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (atom C₀ (x j).1 - atom C₀ (x i).1)) ^ 2 := by
  have hA := RHClose.Andreief.andreief_finite (R := ℂ) (κ := S) (n := h)
    (fun u => (1 / 2 : ℂ) * (xiDivisor u.1.val : ℂ) * atom C₀ u.1)
    (fun i u => atom C₀ u.1 ^ (i : ℕ)) (fun i u => atom C₀ u.1 ^ (i : ℕ))
  have hM : (Matrix.of fun i j : Fin h => ∑ k : S,
        (1 / 2 : ℂ) * (xiDivisor k.1.val : ℂ) * atom C₀ k.1 * atom C₀ k.1 ^ (i : ℕ) *
          atom C₀ k.1 ^ (j : ℕ)) = hankel (finiteMoment C₀ S) h := by
    ext i j
    simp only [Matrix.of_apply, hankel, finiteMoment, momentTerm]
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hV : ∀ x : Fin h → S,
      (Matrix.of fun i j : Fin h => atom C₀ (x j).1 ^ (i : ℕ)).det =
        ∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (atom C₀ (x j).1 - atom C₀ (x i).1) := by
    intro x
    have := Matrix.det_vandermonde (fun j : Fin h => atom C₀ (x j).1)
    rw [← Matrix.det_transpose] at this
    convert this using 2
    ext i j; simp [Matrix.vandermonde_apply]
  rw [← hM, hA]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hV x, sq, mul_assoc]

open Filter Topology

/-- The truncated moments converge to the moments along finite sets of zeros. -/
theorem tendsto_finiteMoment (C₀ : ℝ) (hC : C₀ < 0) (k : ℕ) :
    Tendsto (fun S : Finset XiZeros => finiteMoment C₀ S k) atTop (𝓝 (moment C₀ k)) := by
  have h := (summable_momentTerm C₀ hC k).hasSum
  have h' : Tendsto (fun S : Finset XiZeros => ∑ u ∈ S, momentTerm C₀ k u) atTop
      (𝓝 (∑' u, momentTerm C₀ k u)) := by simpa [HasSum] using h
  exact tendsto_const_nhds.mul h'

/-- The Hankel determinants of the truncated moments converge to the full one. -/
theorem tendsto_det_finiteHankel (C₀ : ℝ) (hC : C₀ < 0) (h : ℕ) :
    Tendsto (fun S : Finset XiZeros => (hankel (finiteMoment C₀ S) h).det) atTop
      (𝓝 (hankel (moment C₀) h).det) := by
  have hm : Tendsto (fun S : Finset XiZeros => hankel (finiteMoment C₀ S) h) atTop
      (𝓝 (hankel (moment C₀) h)) := by
    refine tendsto_pi_nhds.mpr ?_; intro i
    refine tendsto_pi_nhds.mpr ?_; intro j
    simpa [hankel] using tendsto_finiteMoment C₀ hC ((i : ℕ) + (j : ℕ))
  exact ((continuous_id.matrix_det).tendsto _).comp hm

/-- The closed cone of nonnegative reals inside `ℂ`. -/
def cone : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}

theorem isClosed_cone : IsClosed cone :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

theorem cone_mul {a b : ℂ} (ha : a ∈ cone) (hb : b ∈ cone) : a * b ∈ cone := by
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩
  · simp [Complex.mul_im, ha1, hb1]
  · simp only [Complex.mul_re, ha1, hb1, mul_zero, sub_zero]; exact mul_nonneg ha2 hb2

theorem cone_add {a b : ℂ} (ha : a ∈ cone) (hb : b ∈ cone) : a + b ∈ cone :=
  ⟨by simp [ha.1, hb.1], by simp only [Complex.add_re]; exact add_nonneg ha.2 hb.2⟩

theorem one_mem_cone : (1 : ℂ) ∈ cone := ⟨by simp, by simp⟩

theorem sq_mem_cone_of_im_zero {v : ℂ} (hv : v.im = 0) : v ^ 2 ∈ cone :=
  ⟨by simp [sq, Complex.mul_im, hv], by simp [sq, Complex.mul_re, hv]; exact mul_self_nonneg _⟩

/-- Under RH every atom is a positive real. -/
theorem atom_mem_cone_of_rh (hRH : RiemannHypothesis.RiemannHypothesis) (C₀ : ℝ) (hC : C₀ < 0)
    (u : XiZeros) : (atom C₀ u).im = 0 ∧ 0 < (atom C₀ u).re := by
  have hnt : IsNontrivialZero u.val := (xi_zero_iff u.val).mp u.property
  have h := (rh_iff_casimir_ge_quarter.mp hRH) u.val hnt
  have hzim : (casimir u.val - C₀).im = 0 := by simp [h.1]
  have hzre : 0 < (casimir u.val - C₀).re := by simp; linarith [h.2]
  have hns : 0 < Complex.normSq (casimir u.val - C₀) := by
    rw [Complex.normSq_apply, hzim, mul_zero, add_zero]; exact mul_pos hzre hzre
  unfold atom
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_im, hzim, neg_zero, zero_div]
  · rw [Complex.inv_re]; exact div_pos hzre hns

/-- **RH makes every Casimir Hankel determinant a nonnegative real.** -/
theorem det_hankel_mem_cone_of_rh (hRH : RiemannHypothesis.RiemannHypothesis) (C₀ : ℝ)
    (hC : C₀ < 0) (h : ℕ) : (hankel (moment C₀) h).det ∈ cone := by
  have hatom := atom_mem_cone_of_rh hRH C₀ hC
  have hfin : ∀ S : Finset XiZeros, (hankel (finiteMoment C₀ S) h).det ∈ cone := by
    intro S
    have hsum : (h.factorial : ℂ) * (hankel (finiteMoment C₀ S) h).det ∈ cone := by
      rw [factorial_mul_det_finiteHankel]
      refine Finset.sum_induction _ (· ∈ cone) (fun a b ha hb => cone_add ha hb)
        ⟨by simp, by simp⟩ fun x _ => cone_mul ?_ ?_
      · refine Finset.prod_induction _ (· ∈ cone) (fun a b ha hb => cone_mul ha hb)
          one_mem_cone fun i _ => ?_
        have hd : (0 : ℝ) ≤ (xiDivisor (x i).1.val : ℝ) := xiDivisor_nonneg _
        refine cone_mul (cone_mul ⟨by simp, by norm_num⟩ ⟨by simp, by exact_mod_cast hd⟩)
          ⟨(hatom (x i).1).1, (hatom (x i).1).2.le⟩
      · apply sq_mem_cone_of_im_zero
        refine Finset.prod_induction _ (fun z : ℂ => z.im = 0)
          (fun a b ha hb => by simp [Complex.mul_im, ha, hb]) (by simp) fun i _ => ?_
        refine Finset.prod_induction _ (fun z : ℂ => z.im = 0)
          (fun a b ha hb => by simp [Complex.mul_im, ha, hb]) (by simp) fun j _ => ?_
        simp [(hatom (x j).1).1, (hatom (x i).1).1]
    have hf : (h.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos h).ne'
    have heq : (hankel (finiteMoment C₀ S) h).det =
        (1 / (h.factorial : ℂ)) * ((h.factorial : ℂ) * (hankel (finiteMoment C₀ S) h).det) := by
      field_simp
    rw [heq]
    refine cone_mul ⟨?_, ?_⟩ hsum
    · simp
    · simp only [one_div, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast]
      positivity
  exact isClosed_cone.mem_of_tendsto (tendsto_det_finiteHankel C₀ hC h)
    (Eventually.of_forall hfin)

end
end RHClose.CasimirMoments

#print axioms RHClose.CasimirMoments.norm_casimir_sub_ge
#print axioms RHClose.CasimirMoments.summable_momentTerm
#print axioms RHClose.CasimirMoments.factorial_mul_det_finiteHankel
#print axioms RHClose.CasimirMoments.tendsto_det_finiteHankel
#print axioms RHClose.CasimirMoments.det_hankel_mem_cone_of_rh
