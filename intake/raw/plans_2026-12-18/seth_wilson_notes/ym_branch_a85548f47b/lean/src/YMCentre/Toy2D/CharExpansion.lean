import YMCentre.Toy2D.Unconditional

/-!
# Character expansion of the Wilson plaquette weight (`YMCentre/Toy2D/CharExpansion.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B4 (draft in `scratch/claude/t10/b4/`). Supply for the native torus Migdal formula.

* `chiK_negOne_pow_mul`: the centre element `(−1)^v` acts on the `(k+1)`-dimensional irrep by
  `(−1)^{k v}` (`U_k(−x) = (−1)^k U_k(x)`, Mathlib `U_eval_neg`).
* `abs_chiK_le`: `|χ_k| ≤ 3^k` (two-step Chebyshev recursion).
* `aW β k := ∫ w χ_k dHaar` (`w = plaqWeight β`); `aW_eq_kappa`: `a_k = (k+1) κ_k Z_β`.
* `cHat_succ_le`: `ĉ_{k+1} ≤ ĉ_k β/(2(k+2))` (IBP recursion and `J_{k+3} > 0`), hence
  `cHat_le_factorial`: `ĉ_k ≤ (β/2)^k/(k+1)!` and `summable_aW`: `Σ_k |a_k| 3^k < ∞`.
* `two_halfReTr_mul_chiK`: `2xU_{l+1} = U_{l+2} + U_l` (used by `CharComplete.lean`).
Gates. K1: `chiK_negOne_mul` is the SU(2)-specific step (the centre `ℤ₂ = {±1}` grades the irreps
by `k mod 2`, so the centre-even sector holds the adjoint `k = 2`); everything else here is
harmonic analysis valid verbatim for `U(1)`. K2: the coefficients are `a_k = (k+1) Z_β ĉ_k` with
PATH_PLAN's `cHat` (`aW_eq`, via `kappa_eq_cHat`). K3: no lattice here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory
open YMCentre.Compactified (halfReTr)
open YMIRBasin.ConcreteHaar (negOne coe_negOne_mul)

variable {β : ℝ}

/-- `∫ ‖g‖ ≤ C` from a pointwise bound, for a probability measure. -/
theorem integral_norm_le_of_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ} {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, ‖g x‖ ∂μ ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => ‖g x‖) (C := C)
    (ae_of_all _ fun x => by rw [norm_norm]; exact h x)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans h1

/-- `|U_k(x)| ≤ 3^k` on `[-1, 1]`. -/
theorem abs_chebU_le {x : ℝ} (hx : |x| ≤ 1) :
    ∀ k : ℕ, |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| ≤ 3 ^ k
  | 0 => by simp
  | 1 => by
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, abs_mul, abs_two, pow_one]
    linarith
  | k + 2 => by
    have h1 := abs_chebU_le hx (k + 1)
    have h0 := abs_chebU_le hx k
    have hr := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hr
    have c2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have c1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [c1] at h1
    rw [c2, hr]
    set a := (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x
    set b := (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x
    calc |2 * x * a - b| ≤ |2 * x * a| + |b| := abs_sub _ _
      _ = 2 * |x| * |a| + |b| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * 1 * 3 ^ (k + 1) + 3 ^ k := by
          have := mul_le_mul hx h1 (abs_nonneg a) zero_le_one
          nlinarith
      _ ≤ 3 ^ (k + 2) := by
          have e1 : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by ring
          have e2 : (3 : ℝ) ^ (k + 2) = 9 * 3 ^ k := by ring
          have h3 : (0 : ℝ) ≤ 3 ^ k := by positivity
          rw [e1, e2]; linarith

theorem abs_chiK_le (k : ℕ) (U : SUN 2) : |chiK k U| ≤ 3 ^ k :=
  abs_chebU_le (abs_halfReTr_le U) k

theorem halfReTr_negOne_mul (U : SUN 2) : halfReTr (negOne * U) = -halfReTr U := by
  rw [halfReTr, halfReTr, coe_negOne_mul, Matrix.trace_neg, Complex.neg_re, neg_div]

/-- **Centre action** (SU(2)-specific): `χ_k(−U) = (−1)^k χ_k(U)`. -/
theorem chiK_negOne_mul (k : ℕ) (U : SUN 2) : chiK k (negOne * U) = (-1) ^ k * chiK k U := by
  rw [chiK, chiK, halfReTr_negOne_mul, Polynomial.Chebyshev.U_eval_neg,
    Int.cast_negOnePow_natCast]

theorem chiK_negOne_pow_mul (k : ℕ) : ∀ (v : ℕ) (U : SUN 2),
    chiK k (negOne ^ v * U) = (-1) ^ (k * v) * chiK k U
  | 0, U => by simp
  | v + 1, U => by
    rw [pow_succ, mul_assoc, chiK_negOne_pow_mul k v, chiK_negOne_mul, Nat.mul_succ, pow_add]
    ring

/-- `2 (½ Re tr U) χ_{l+1}(U) = χ_{l+2}(U) + χ_l(U)`. -/
theorem two_halfReTr_mul_chiK (l : ℕ) (U : SUN 2) :
    2 * halfReTr U * chiK (l + 1) U = chiK (l + 2) U + chiK l U := by
  have h := congrArg (Polynomial.eval (halfReTr U)) (Polynomial.Chebyshev.U_add_two ℝ (l : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  unfold chiK
  push_cast
  linear_combination -h

theorem two_halfReTr_mul_chiK_zero (U : SUN 2) : 2 * halfReTr U * chiK 0 U = chiK 1 U := by
  simp [chiK, Polynomial.Chebyshev.U_one]

/-- Character coefficient `a_k = ∫ w χ_k dHaar` of the plaquette weight. -/
def aW (β : ℝ) (k : ℕ) : ℝ := ∫ U, plaqWeight β U * chiK k U ∂(sunHaar 2)

/-- `a_k = (k+1) κ_k Z_β` (definition of `kappa`). -/
theorem aW_eq_kappa (β : ℝ) (k : ℕ) : aW β k = ((k : ℝ) + 1) * (kappa β k * Zβ β) := by
  have hD : ((k : ℝ) + 1) * Zβ β ≠ 0 := mul_ne_zero (by positivity) (Zβ_pos β).ne'
  rw [kappa]
  calc aW β k = aW β k / (((k : ℝ) + 1) * Zβ β) * (((k : ℝ) + 1) * Zβ β) :=
        (div_mul_cancel₀ _ hD).symm
    _ = _ := by rw [aW]; ring

/-- **K2**: `a_k = (k+1) Z_β ĉ_k` with PATH_PLAN's `cHat`. -/
theorem aW_eq (β : ℝ) (k : ℕ) : aW β k = ((k : ℝ) + 1) * Zβ β * cHat β k := by
  rw [aW_eq_kappa, kappa_eq_cHat openSU2CharacterStatements]; ring

/-- `ĉ_{k+1} ≤ ĉ_k β/(2(k+2))`. -/
theorem cHat_succ_le (hβ : 0 < β) (k : ℕ) :
    cHat β (k + 1) ≤ cHat β k * (β / (2 * ((k : ℝ) + 2))) := by
  have h := J_rec_mul β (k + 1)
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at h
  push_cast at h
  have h3 := J_pos hβ (k + 3)
  have h1 := J_pos hβ 1
  have hk : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
  rw [cHat_eq hβ, cHat_eq hβ, show k + 1 + 1 = k + 2 from rfl, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right h1, mul_div_assoc', le_div_iff₀ hk]
  nlinarith [mul_pos hβ h3]

theorem cHat_le_factorial (hβ : 0 < β) :
    ∀ k : ℕ, cHat β k ≤ (β / 2) ^ k / ((k + 1).factorial : ℝ)
  | 0 => by simp [cHat_zero hβ]
  | k + 1 => by
    have ih := cHat_le_factorial hβ k
    have hs := cHat_succ_le hβ k
    have hf : ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    calc cHat β (k + 1) ≤ cHat β k * (β / (2 * ((k : ℝ) + 2))) := hs
      _ ≤ (β / 2) ^ k / ((k + 1).factorial : ℝ) * (β / (2 * ((k : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (β / 2) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ) := by
          rw [hf, pow_succ, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          ring

theorem aW_pos (hβ : 0 < β) (k : ℕ) : 0 < aW β k := by
  rw [aW_eq]; exact mul_pos (mul_pos (by positivity) (Zβ_pos β)) (cHat_pos hβ k)

theorem aW_bound (hβ : 0 < β) (k : ℕ) :
    |aW β k| * 3 ^ k ≤ Zβ β * ((3 * β / 2) ^ k / (k.factorial : ℝ)) := by
  rw [abs_of_pos (aW_pos hβ k), aW_eq]
  have hf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hZ := (Zβ_pos β).le
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (cHat_le_factorial hβ k)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hZ)
  calc ((k : ℝ) + 1) * Zβ β * cHat β k * 3 ^ k
      ≤ ((k : ℝ) + 1) * Zβ β * ((β / 2) ^ k / ((k + 1).factorial : ℝ)) * 3 ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Zβ β * (3 ^ k * (β / 2) ^ k) * (((k : ℝ) + 1) * 1 / (((k : ℝ) + 1) * (k.factorial : ℝ))) :=
        by rw [hf]; ring
    _ = Zβ β * ((3 * β / 2) ^ k / (k.factorial : ℝ)) := by
        rw [mul_div_mul_left _ _ hk1, show (3 * β / 2) ^ k = 3 ^ k * (β / 2) ^ k by
          rw [← mul_pow, mul_div_assoc]]
        ring

theorem summable_aW (hβ : 0 < β) : Summable fun k => |aW β k| * 3 ^ k :=
  Summable.of_nonneg_of_le (fun k => by positivity) (aW_bound hβ)
    ((Real.summable_pow_div_factorial (3 * β / 2)).mul_left (Zβ β))

theorem norm_aW_chiK_le (k : ℕ) (U : SUN 2) : ‖aW β k * chiK k U‖ ≤ |aW β k| * 3 ^ k := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_chiK_le k U) (abs_nonneg _)

end YMCentre.Toy2D
