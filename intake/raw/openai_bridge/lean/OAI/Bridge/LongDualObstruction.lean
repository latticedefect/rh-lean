import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Removing one line cannot shorten a long dual sum (2026-10-20)

OpenAI's long-dual loss is the dual term of the quadratic large sieve in `lem:hybrid-energy`
(the `NG/C²` of eq. `hybrid-after-quadratic-reduction`): for rows `k` and squarefree dual indices
`j`, `∑_k |∑_j c_j χ_k(j)³|² ≤ (K + J)‖c‖²`. Tom's photon split (`BrandtVPhotonSplit`) removes one
common eigenline exactly: energy = photon (rank one) + cusp. This file shows that removing any one
line from a row family cannot give a bound of the form `(K + J^{1-η})‖c‖²` once `J > K`.

Write the energy with row functionals: `energy c = ∑_k ‖⟪w k, c⟫‖²`. For a matrix `A`, `w k` is the
conjugated `k`-th row, so `⟪w k, c⟫ = (A c)_k`.

* `row_test_after_line`: if the energy is at most `C‖c‖²` on the orthogonal complement of a unit
  vector `v`, then `‖w k‖² − ‖⟪v, w k⟫‖² ≤ C` for every row `k`.
* `line_removal_floor`: if every row has `‖w k‖² = J` (unimodular entries, `J` columns) and the full
  energy of `v` is at most `D`, then `J − D/K ≤ C`.

With the large sieve `D ≲ (K + J)Z^ε`, this forces `C ≥ J − (1 + J/K)Z^ε`, essentially `J`, for
`K ≥ Z^{2ε}`. So no rank-one (photon) removal turns `J` into `J^{1−η}` for general dual
coefficients. A saving at the long-dual dyads must use the specific coefficients `d(μ)` (the cubic
theta coefficients), not an operator bound.
-/

namespace OAI.Bridge.LongDualObstruction

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The energy of a family of row functionals. -/
noncomputable def energy {K : ℕ} (w : Fin K → E) (c : E) : ℝ := ∑ k, ‖⟪w k, c⟫_ℂ‖ ^ 2

/-- **Row test after removing one line.** -/
theorem row_test_after_line {K : ℕ} (w : Fin K → E) (v : E) (hv : ‖v‖ = 1) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ c : E, ⟪v, c⟫_ℂ = 0 → energy w c ≤ C * ‖c‖ ^ 2) (k₀ : Fin K) :
    ‖w k₀‖ ^ 2 - ‖⟪v, w k₀⟫_ℂ‖ ^ 2 ≤ C := by
  set a : ℂ := ⟪v, w k₀⟫_ℂ with ha
  set c : E := w k₀ - a • v with hc
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have horth : ⟪v, c⟫_ℂ = 0 := by
    rw [hc, inner_sub_right, inner_smul_right, hvv, ← ha]; ring
  -- `⟪w k₀, c⟫ = ⟪c, c⟫` because `w k₀ = c + a • v` and `c ⊥ v`
  have hwc : ⟪w k₀, c⟫_ℂ = ⟪c, c⟫_ℂ := by
    have hw : w k₀ = c + a • v := by rw [hc]; abel
    rw [hw, inner_add_left, inner_smul_left]
    have : ⟪v, c⟫_ℂ = 0 := horth
    rw [this]; simp
  have hcc : ⟪c, c⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  -- `‖c‖² = ‖w k₀‖² − |a|²` (Pythagoras)
  have hpyth : ‖c‖ ^ 2 = ‖w k₀‖ ^ 2 - ‖a‖ ^ 2 := by
    have hw : w k₀ = c + a • v := by rw [hc]; abel
    have horth' : ⟪c, a • v⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, horth]; simp
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c (a • v) horth'
    rw [← hw, norm_smul, hv, mul_one] at h
    linarith
  set s : ℝ := ‖c‖ ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  -- the row `k₀` alone already carries energy `s²`
  have hrow : s ^ 2 ≤ energy w c := by
    have hk : ‖⟪w k₀, c⟫_ℂ‖ ^ 2 = s ^ 2 := by
      rw [hwc, hcc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    unfold energy
    rw [← hk]
    exact Finset.single_le_sum (f := fun k => ‖⟪w k, c⟫_ℂ‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k₀)
  have hbound := (hrow.trans (hC c horth))
  rw [← hpyth]
  rcases hs0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; exact hC0

/-- **Removing one line leaves the dual length.** If every row has squared norm `J` and the full
energy of the removed unit vector is at most `D`, any bound on its orthogonal complement is at least
`J − D/K`. -/
theorem line_removal_floor {K : ℕ} (hK : 0 < K) (w : Fin K → E) (J D : ℝ)
    (hJ : ∀ k, ‖w k‖ ^ 2 = J) (v : E) (hv : ‖v‖ = 1) (hD : energy w v ≤ D) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ c : E, ⟪v, c⟫_ℂ = 0 → energy w c ≤ C * ‖c‖ ^ 2) :
    J - D / K ≤ C := by
  have hrow := fun k => row_test_after_line w v hv C hC0 hC k
  have hsum : ∑ k : Fin K, (J - ‖⟪v, w k⟫_ℂ‖ ^ 2) ≤ ∑ _k : Fin K, C :=
    Finset.sum_le_sum (fun k _ => by rw [← hJ k]; exact hrow k)
  have hsym : ∀ k, ‖⟪v, w k⟫_ℂ‖ = ‖⟪w k, v⟫_ℂ‖ := fun k => by
    rw [← inner_conj_symm, Complex.norm_conj]
  have he : ∑ k : Fin K, ‖⟪v, w k⟫_ℂ‖ ^ 2 = energy w v := by
    unfold energy; exact Finset.sum_congr rfl (fun k _ => by rw [hsym k])
  rw [Finset.sum_sub_distrib, he] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hrw : J - D / K = (K * J - D) / K := by field_simp
  rw [hrw, div_le_iff₀ hKpos]
  nlinarith

end OAI.Bridge.LongDualObstruction

#print axioms OAI.Bridge.LongDualObstruction.row_test_after_line
#print axioms OAI.Bridge.LongDualObstruction.line_removal_floor
