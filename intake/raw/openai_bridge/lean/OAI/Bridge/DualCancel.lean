import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Which characters a CM vector can carry with its dual cancelled; ζ lives in the photon (2026-10-20)

`G` is the class group `Pic(O_c)` (written additively), and the CM points form a `G`-torsor. A vector on
the CM orbit is `c : G → ℂ`. On the CM window, `#Hom_n(E_x, E_y) = R(y − x)` depends only on the class
difference, with `R(−g) = R(g)`. Frobenius (the Atkin–Lehner `W`) acts on the CM points by `x ↦ −x`. So
the level's main and dual coefficients on the window are
`S = Σ_{x,y} c̄(x) c(y) R(y − x)` and `D = Σ_{x,y} c̄(x) c(−y) R(y − x)`.

* `mainCoeff_eq`, `dualCoeff_eq`: `S = Σ_g A(g) R(g)` and `D = Σ_g B(g) R(g)`, where
  `A(g) = Σ_x c̄(x) c(x + g)` and `B(g) = Σ_x c̄(x) c(−(x + g))`.
* `dualCoeff_eq_zero_of_antisymm`: if `B` is odd, the dual vanishes for every symmetric `R`.
* **The real-character obstruction** (`sum_mul_char_eq_zero_of_antisymm`,
  `main_weight_real_char_eq_zero`). If the dual cancels, then `Σ_x c(x) χ(x) = 0` for every real
  character `χ`, so `S` carries no weight on `χ`. For the trivial character, `Σ_x c(x) = 0`. A CM vector
  with cancelled dual therefore cannot reach `ζ_K` or any real-character L-function. `ζ` has to come
  from outside the CM cusp vectors: from the photon (Eisenstein) sector, whose L-function is `ζ(s)ζ(s−1)`.
* **The complex characters cancel** (`B_char_eq_zero`, `dualCoeff_char_eq_zero`, `mainCoeff_char`). For
  `c = ψ` a character with `ψ² ≠ 1`, `B ≡ 0` and `S = |G| Σ_g ψ(g) R(g)`. This is the cubic ring class
  case, measured exactly (`D(n) = 0` on the window at `p = 5003, 20021, 50021`).
-/

namespace OAI.Bridge.DualCancel

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The level's main coefficient on the window. -/
def mainCoeff (c R : G → ℂ) : ℂ := ∑ x, ∑ y, conj (c x) * c y * R (y - x)

/-- The level's dual coefficient on the window (`W` acts by `x ↦ −x`). -/
def dualCoeff (c R : G → ℂ) : ℂ := ∑ x, ∑ y, conj (c x) * c (-y) * R (y - x)

/-- The autocorrelation `A(g) = Σ_x c̄(x) c(x + g)`. -/
def A (c : G → ℂ) (g : G) : ℂ := ∑ x, conj (c x) * c (x + g)

/-- The dual correlation `B(g) = Σ_x c̄(x) c(−(x + g))`. -/
def B (c : G → ℂ) (g : G) : ℂ := ∑ x, conj (c x) * c (-(x + g))

theorem mainCoeff_eq (c R : G → ℂ) : mainCoeff c R = ∑ g, A c g * R g := by
  unfold mainCoeff A
  calc ∑ x, ∑ y, conj (c x) * c y * R (y - x)
      = ∑ x, ∑ g, conj (c x) * c (x + g) * R g := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => by simp)).symm
    _ = ∑ g, ∑ x, conj (c x) * c (x + g) * R g := Finset.sum_comm
    _ = ∑ g, (∑ x, conj (c x) * c (x + g)) * R g := by simp [Finset.sum_mul]

theorem dualCoeff_eq (c R : G → ℂ) : dualCoeff c R = ∑ g, B c g * R g := by
  unfold dualCoeff B
  calc ∑ x, ∑ y, conj (c x) * c (-y) * R (y - x)
      = ∑ x, ∑ g, conj (c x) * c (-(x + g)) * R g := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => by simp)).symm
    _ = ∑ g, ∑ x, conj (c x) * c (-(x + g)) * R g := Finset.sum_comm
    _ = ∑ g, (∑ x, conj (c x) * c (-(x + g))) * R g := by simp [Finset.sum_mul]

/-- **Dual cancellation:** an odd `B` kills the dual for every symmetric kernel `R`. -/
theorem dualCoeff_eq_zero_of_antisymm (c R : G → ℂ) (hR : ∀ g, R (-g) = R g)
    (hB : ∀ g, B c (-g) = -B c g) : dualCoeff c R = 0 := by
  rw [dualCoeff_eq]
  have h : ∑ g, B c g * R g = ∑ g, B c (-g) * R (-g) :=
    (Fintype.sum_equiv (Equiv.neg G) _ _ (fun g => by simp)).symm
  have h2 : ∑ g, B c (-g) * R (-g) = -∑ g, B c g * R g := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun g _ => by rw [hB, hR]; ring)
  have : ∑ g, B c g * R g = -∑ g, B c g * R g := h.trans h2
  linear_combination this / 2

/-- For an even (real) character, `Σ_g B(g) χ(g) = |Σ_x c(x) χ(x)|²`. -/
theorem sum_B_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, B c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
  have hconj : ∀ x, conj (χ x) = χ x := fun x => by
    rw [← AddChar.map_neg_eq_conj, hχ]
  unfold B
  calc ∑ g, (∑ x, conj (c x) * c (-(x + g))) * χ g
      = ∑ x, ∑ g, conj (c x) * c (-(x + g)) * χ g := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ x, ∑ y, conj (c x) * c y * (χ y * χ x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.neg G)) _ _ (fun g => ?_)
        simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply]
        congr 1
        have : g = -(-(x + g)) + -x := by abel
        conv_lhs => rw [this]
        rw [AddChar.map_add_eq_mul, hχ (-(x + g)), hχ x]
    _ = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [map_mul, hconj]
        ring

/-- **The real-character obstruction.** If the dual cancels, the vector has no component on any real
character: `Σ_x c(x) χ(x) = 0`. -/
theorem sum_mul_char_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ x, c x * χ x = 0 := by
  have hzero : ∑ g, B c g * χ g = 0 := by
    have h : ∑ g, B c g * χ g = ∑ g, B c (-g) * χ (-g) :=
      (Fintype.sum_equiv (Equiv.neg G) _ _ (fun g => by simp)).symm
    have h2 : ∑ g, B c (-g) * χ (-g) = -∑ g, B c g * χ g := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun g _ => by rw [hB, hχ]; ring)
    have : ∑ g, B c g * χ g = -∑ g, B c g * χ g := h.trans h2
    linear_combination this / 2
  rw [sum_B_mul_char c χ hχ] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact (map_eq_zero (starRingEnd ℂ)).mp h
  · exact h

/-- In particular the trivial character: a dual-cancelling CM vector has `Σ_x c(x) = 0`, so it carries
no `ζ_K` component. -/
theorem sum_eq_zero_of_antisymm (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g) : ∑ x, c x = 0 := by
  have := sum_mul_char_eq_zero_of_antisymm c hB 1 (fun g => by simp)
  simpa using this

/-- For an even character, `Σ_g A(g) χ(g) = |Σ_x c(x) χ(x)|²`: the main coefficient's weight on `χ`. -/
theorem sum_A_mul_char (c : G → ℂ) (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) :
    ∑ g, A c g * χ g = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
  have hconj : ∀ x, conj (χ x) = χ x := fun x => by
    rw [← AddChar.map_neg_eq_conj, hχ]
  unfold A
  calc ∑ g, (∑ x, conj (c x) * c (x + g)) * χ g
      = ∑ x, ∑ g, conj (c x) * c (x + g) * χ g := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ x, ∑ y, conj (c x) * c y * (χ y * χ x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun g => ?_)
        simp only [Equiv.coe_addLeft]
        congr 1
        have : g = (x + g) + -x := by abel
        conv_lhs => rw [this]
        rw [AddChar.map_add_eq_mul, hχ]
    _ = conj (∑ x, c x * χ x) * ∑ y, c y * χ y := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [map_mul, hconj]
        ring

/-- **No weight on real characters.** A dual-cancelling CM vector's main coefficient has zero weight on
every real character, including the trivial one. -/
theorem main_weight_real_char_eq_zero (c : G → ℂ) (hB : ∀ g, B c (-g) = -B c g)
    (χ : AddChar G ℂ) (hχ : ∀ g, χ (-g) = χ g) : ∑ g, A c g * χ g = 0 := by
  rw [sum_A_mul_char c χ hχ, sum_mul_char_eq_zero_of_antisymm c hB χ hχ]
  simp

/-! ## The complex characters cancel -/

/-- For `c = ψ` with `ψ² ≠ 1`, the dual correlation vanishes identically. -/
theorem B_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (g : G) : B (fun x => ψ x) g = 0 := by
  unfold B
  have h : ∀ x, conj (ψ x) * ψ (-(x + g)) = ψ (-g) * (ψ * ψ) (-x) := fun x => by
    rw [← AddChar.map_neg_eq_conj, AddChar.mul_apply, neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← Finset.mul_sum]
  have hs : ∑ x, (ψ * ψ) (-x) = ∑ x, (ψ * ψ) x :=
    Fintype.sum_equiv (Equiv.neg G) _ _ (fun x => by simp)
  rw [hs, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero]

theorem dualCoeff_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1) (R : G → ℂ) :
    dualCoeff (fun x => ψ x) R = 0 := by
  rw [dualCoeff_eq]
  simp [B_char_eq_zero ψ hψ]

/-- For `c = ψ`, the main coefficient is `|G| Σ_g ψ(g) R(g)`: the `ψ`-twisted representation numbers,
i.e. the coefficient of `L(ψ, s)`. -/
theorem mainCoeff_char (ψ : AddChar G ℂ) (R : G → ℂ) :
    mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g := by
  rw [mainCoeff_eq]
  have hA : ∀ g, A (fun x => ψ x) g = (Fintype.card G : ℂ) * ψ g := fun g => by
    unfold A
    have h : ∀ x, conj (ψ x) * ψ (x + g) = ψ g := fun x => by
      rw [← AddChar.map_neg_eq_conj, AddChar.map_add_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul,
        neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hA, Finset.mul_sum, mul_assoc]

end OAI.Bridge.DualCancel

#print axioms OAI.Bridge.DualCancel.dualCoeff_eq_zero_of_antisymm
#print axioms OAI.Bridge.DualCancel.sum_mul_char_eq_zero_of_antisymm
#print axioms OAI.Bridge.DualCancel.sum_eq_zero_of_antisymm
#print axioms OAI.Bridge.DualCancel.main_weight_real_char_eq_zero
#print axioms OAI.Bridge.DualCancel.dualCoeff_char_eq_zero
#print axioms OAI.Bridge.DualCancel.mainCoeff_char
