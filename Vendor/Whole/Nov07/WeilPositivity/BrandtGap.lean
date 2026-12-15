-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/BrandtGap.lean@b75b7a677 (whole file, raw).
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib

/-!
Scratch (work_weil/pos): the shape of the positivity the `ramanujan` field of `RH.BrandtTower`
needs, in genus `g`, matching the genus-one proof in `HasseElliptic.lean`.

Genus one: for `π` with dual `π'`, `π + π' = t`, `π π' = q`, the norm of `-t + 2 π` is `4 q - t²`,
and positivity of the degree form gives `t² ≤ 4 q`.  Genus `g`: for `F` with `F F† = F† F = ℓ`
and `T = F + F†`, `4 ℓ - T² = (F - F†)(F - F†)†`, and positivity of that operator on the cusp space
is the Ramanujan bound.  Below: the identity in any star ring, and two reductions of the field's
statement (`RamanujanAt`) to positivity inputs.
-/

namespace WeilPos.Brandt

open RH.BrandtTower Matrix

/-- The statement of the `ramanujan` field of `RH.BrandtTower` at one prime `ℓ`. -/
def RamanujanAt (H : ℕ) (Tℓ : Matrix (Fin H) (Fin H) ℂ) (weight : Fin H → ℝ) (ℓ : ℕ) : Prop :=
  ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 →
    ‖eip weight w (Tℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (eip weight w w).re

/-- `RamanujanAt` is the field's statement verbatim. -/
example {p : ℕ} (B : RH.BrandtTower p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hc : Nat.Coprime ℓ p) :
    RamanujanAt B.H (B.T ℓ) B.weight ℓ :=
  B.ramanujan ℓ hℓ hc

/-- **The positivity identity.**  If `F F† = F† F = c`, then
`4 c - (F + F†)² = (F - F†)(F - F†)†`. -/
theorem four_mul_sub_sq_eq {R : Type*} [Ring R] [StarRing R] (F c : R)
    (h1 : F * star F = c) (h2 : star F * F = c) :
    4 * c - (F + star F) ^ 2 = (F - star F) * star (F - star F) := by
  rw [star_sub, star_star]
  have e1 : (F + star F) ^ 2 = F * F + F * star F + star F * F + star F * star F := by
    noncomm_ring
  have e2 : (F - star F) * (star F - F) = F * star F - F * F - star F * star F + star F * F := by
    noncomm_ring
  rw [e1, e2, h1, h2]
  have : (4 : R) * c = c + c + c + c := by
    rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num]; noncomm_ring
  rw [this]; abel

/-- Cauchy–Schwarz for the Eichler inner product. -/
theorem norm_eip_le {H : ℕ} {weight : Fin H → ℝ} (hw : ∀ i, 0 < weight i) (u v : Fin H → ℂ) :
    ‖eip weight u v‖ ≤ Real.sqrt (eip weight u u).re * Real.sqrt (eip weight v v).re := by
  have hre : ∀ x : Fin H → ℂ, (eip weight x x).re = ∑ i, ‖x i‖ ^ 2 / weight i := by
    intro x
    simp only [eip, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (starRingEnd ℂ) (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    rw [← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
  rw [hre u, hre v]
  calc ‖eip weight u v‖
      ≤ ∑ i, ‖(starRingEnd ℂ) (u i) * v i * (((weight i)⁻¹ : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i, (‖u i‖ / Real.sqrt (weight i)) * (‖v i‖ / Real.sqrt (weight i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs : Real.sqrt (weight i) * Real.sqrt (weight i) = weight i :=
          Real.mul_self_sqrt (hw i).le
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (hw i)), div_mul_div_comm, hs, div_eq_mul_inv]
    _ ≤ Real.sqrt (∑ i, (‖u i‖ / Real.sqrt (weight i)) ^ 2) *
          Real.sqrt (∑ i, (‖v i‖ / Real.sqrt (weight i)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ i, ‖u i‖ ^ 2 / weight i) * Real.sqrt (∑ i, ‖v i‖ ^ 2 / weight i) := by
        congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
          rw [div_pow, Real.sq_sqrt (hw i).le]

/-- **Reduction 1 (operator positivity).**  If `4 ℓ - T_ℓ† T_ℓ ≥ 0` on the cusp space for the
Eichler form, i.e. `⟪T w, T w⟫ ≤ 4 ℓ ⟪w, w⟫` for `w ⊥ photon`, the Ramanujan field holds at `ℓ`. -/
theorem ramanujanAt_of_norm_sq_le {H : ℕ} {Tℓ : Matrix (Fin H) (Fin H) ℂ} {weight : Fin H → ℝ}
    (hw : ∀ i, 0 < weight i) {ℓ : ℕ}
    (hpos : ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 →
      (eip weight (Tℓ *ᵥ w) (Tℓ *ᵥ w)).re ≤ 4 * ℓ * (eip weight w w).re) :
    RamanujanAt H Tℓ weight ℓ := by
  intro w hw0
  have hnn : 0 ≤ (eip weight w w).re := by
    have := norm_eip_le hw w w
    exact le_trans (norm_nonneg _) (this.trans (le_of_eq (Real.mul_self_sqrt (by
      simp only [eip, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [show (starRingEnd ℂ) (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hw i).le)))))
  calc ‖eip weight w (Tℓ *ᵥ w)‖
      ≤ Real.sqrt (eip weight w w).re * Real.sqrt (eip weight (Tℓ *ᵥ w) (Tℓ *ᵥ w)).re :=
        norm_eip_le hw _ _
    _ ≤ Real.sqrt (eip weight w w).re * Real.sqrt (4 * ℓ * (eip weight w w).re) := by
        gcongr; exact hpos w hw0
    _ = 2 * Real.sqrt ℓ * (eip weight w w).re := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        linear_combination (2 * Real.sqrt ℓ) * Real.mul_self_sqrt hnn

/-- **Reduction 2 (Weil's form).**  A complex Hilbert space `E` with `F`, `‖F x‖ = √ℓ ‖x‖`, and a
map `ι` of the cusp space, isometric for the Eichler form and carrying `⟪w, T w⟫` to
`⟪ι w, (F + F†) ι w⟫`, gives the Ramanujan field at `ℓ`. -/
theorem ramanujanAt_of_weil {H : ℕ} {Tℓ : Matrix (Fin H) (Fin H) ℂ} {weight : Fin H → ℝ} {ℓ : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] E) (hF : ∀ x, ‖F x‖ = Real.sqrt ℓ * ‖x‖) (ι : (Fin H → ℂ) → E)
    (hι : ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 →
      ‖ι w‖ ^ 2 = (eip weight w w).re ∧
        eip weight w (Tℓ *ᵥ w) = inner ℂ (ι w) ((F + ContinuousLinearMap.adjoint F) (ι w))) :
    RamanujanAt H Tℓ weight ℓ := by
  intro w hw0
  obtain ⟨hn, hT⟩ := hι w hw0
  rw [hT, ← hn]
  -- the Weil step (work_weil/L2.lean)
  set x := ι w
  have h1 : inner ℂ x ((ContinuousLinearMap.adjoint F) x) = starRingEnd ℂ (inner ℂ x (F x)) := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [_root_.add_apply, inner_add_right, h1]
  calc ‖inner ℂ x (F x) + starRingEnd ℂ (inner ℂ x (F x))‖
      ≤ ‖inner ℂ x (F x)‖ + ‖starRingEnd ℂ (inner ℂ x (F x))‖ := norm_add_le _ _
    _ = 2 * ‖inner ℂ x (F x)‖ := by rw [RCLike.norm_conj]; ring
    _ ≤ 2 * (‖x‖ * ‖F x‖) := by gcongr; exact norm_inner_le_norm x (F x)
    _ = 2 * Real.sqrt ℓ * ‖x‖ ^ 2 := by rw [hF]; ring

end WeilPos.Brandt

#print axioms WeilPos.Brandt.four_mul_sub_sq_eq
#print axioms WeilPos.Brandt.norm_eip_le
#print axioms WeilPos.Brandt.ramanujanAt_of_norm_sq_le
#print axioms WeilPos.Brandt.ramanujanAt_of_weil
