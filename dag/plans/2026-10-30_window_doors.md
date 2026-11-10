> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# 2026-10-30 — window-form doors into the leaf, and the Lucas / golden Frobenius lemma (Tom: "try it in lean", "try the krein double in lean")

All compiled at the pin (0df444a) with axioms `[propext, Classical.choice, Quot.sound]`: the doors against the thesis's
`TheSwing` closure laid out with its recorded drift repairs (unit 11, `node/unit11-theswing`), the Lucas lemma against
Mathlib only (written by a Sonnet agent, checked here).

* `leaf_of_thesisRH`: the thesis's RH (every zero in the open strip has real part 1/2) gives our leaf
  `∀ s, 1/2 < Re s → ζ s ≠ 0` (Mathlib's non-vanishing for `Re s ≥ 1`).
* `zeta_ne_zero_of_definite_double`: Weil's window form a squared norm `‖V x g‖²` at every level ⟹ the leaf.
* `zeta_ne_zero_of_square_plus_nonneg`: a square plus a non-negative remainder ⟹ the leaf.
* `zeta_ne_zero_of_krein_double`: `‖A g‖² − ‖K (A g)‖²` with `K` a contraction ⟹ the leaf.
* `zeta_ne_zero_of_photon_double`: Pontryagin Π₁, `‖A g‖² − ⟪u, A g⟫²` with `‖u‖ ≤ 1` (the photon as the one negative
  square; receipt `photon_index`: ζ's form minus the pole square has exactly one negative direction) ⟹ the leaf.
* `zeta_ne_zero_of_golden_fold`: the negative part contracted by `φ⁻¹` (cut-and-project) ⟹ the leaf.
* `windowPositivity_of_rh`: tightness (RH ⟹ window positivity).
* `lucas_eq_dickson`, `trace_golden_pow`: Lucas numbers are the first-kind Dickson values at `(1, −1)` and the traces of the
  powers of the golden companion `[[1,1],[1,0]]` (the golden instance of the sealed `frobTrace`).

## §1 `Attempt.lean`
```lean
import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-- The thesis's RH gives our leaf exactly (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem leaf_of_thesisRH (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

/-- **What we think, as a door into the leaf.** If Weil's window form is a squared norm (a "definite double": a real
inner-product space `H` and maps `V x` from windows into `H`, `W_x(g) = ‖V x g‖²` at every level), then ζ has no zero
with real part `> 1/2`. -/
theorem zeta_ne_zero_of_definite_double (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g →
      RiemannHypothesis.weilForm x g = ‖V x g‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH (RiemannHypothesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hV x hx g hg]; positivity)

/-- The same with a non-negative remainder. -/
theorem zeta_ne_zero_of_square_plus_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H) (R : ℝ → (ℝ → ℝ) → ℝ)
    (hR : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g → 0 ≤ R x g)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g →
      RiemannHypothesis.weilForm x g = ‖V x g‖ ^ 2 + R x g) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH (RiemannHypothesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hV x hx g hg]; have := hR x hx g hg; positivity)

/-- Tightness: RH gives window positivity at every level (the door's hypothesis is exactly RH). -/
theorem windowPositivity_of_rh (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RiemannHypothesis.IsWindow x g → 0 ≤ RiemannHypothesis.weilForm x g :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mpr h

#print axioms leaf_of_thesisRH
#print axioms zeta_ne_zero_of_definite_double
#print axioms zeta_ne_zero_of_square_plus_nonneg
#print axioms windowPositivity_of_rh
```

## §2 `Krein.lean`
```lean
import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

open RiemannHypothesis

/-- The thesis's RH gives our leaf exactly. -/
theorem leaf_of_thesisRH' (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

/-- **Krein double.** Weil's window form is a difference of squares `‖A g‖² − ‖B g‖²` (a Krein space with fundamental
decomposition `H₊ ⊕ H₋`) whose negative part is a contraction of its positive part: `B = K ∘ A` with `‖K v‖ ≤ ‖v‖`. -/
theorem zeta_ne_zero_of_krein_double
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH' (TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have h1 := hK x hx (A x g)
    have h0 : 0 ≤ ‖K x (A x g)‖ := norm_nonneg _
    nlinarith)

/-- **The photon double (Pontryagin Π₁).** One negative direction: `W_x(g) = ‖A g‖² − ⟪u, A g⟫²` with `‖u‖ ≤ 1` — the
photon as the single negative square; positivity is Cauchy–Schwarz. -/
theorem zeta_ne_zero_of_photon_double
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x : ℝ, 1 < x → ‖u x‖ ≤ 1)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH' (TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have hcs : |inner ℝ (u x) (A x g)| ≤ ‖u x‖ * ‖A x g‖ := abs_real_inner_le_norm _ _
    have hn : 0 ≤ ‖A x g‖ := norm_nonneg _
    have hu' := hu x hx
    have hun : 0 ≤ ‖u x‖ := norm_nonneg _
    have h2 : |inner ℝ (u x) (A x g)| ≤ ‖A x g‖ := hcs.trans (by nlinarith)
    have h3 : (inner ℝ (u x) (A x g)) ^ 2 ≤ ‖A x g‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith)

/-- **The golden fold.** The negative (internal, perpendicular-space) part is the positive part contracted by the golden
unit: `‖K v‖ ≤ φ⁻¹ ‖v‖` (cut-and-project: `φ` stretches physical space by `φ`, shrinks internal space by `1/φ`). Then the
form is not only `≥ 0` but `≥ (1 − φ⁻²)‖A g‖² = φ⁻¹‖A g‖²`, a uniform gap. -/
theorem zeta_ne_zero_of_golden_fold
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  refine zeta_ne_zero_of_krein_double Hp Hm A K (fun x hx v => ?_) hW
  have h := hK x hx v
  have hφ : Real.goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.one_lt_goldenRatio])
  calc ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖ := h
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ = ‖v‖ := one_mul _

#print axioms zeta_ne_zero_of_krein_double
#print axioms zeta_ne_zero_of_photon_double
#print axioms zeta_ne_zero_of_golden_fold
```

## §3 `Lucas.lean`
```lean
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.LinearAlgebra.Matrix.Trace

open Polynomial

/-- Lucas numbers. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

theorem lucas_eq_dickson (k : ℕ) :
    lucas k = Polynomial.eval (1 : ℤ) (Polynomial.dickson 1 (-1 : ℤ) k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas, dickson_zero]
  | one => simp [lucas, dickson_one]
  | more n ih1 ih2 =>
    rw [lucas, dickson_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    rw [← ih1, ← ih2]
    ring

theorem golden_char :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = !![1, 1; 1, 0] + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem golden_pow_add_two (k : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 2)
      = (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1)
        + (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k := by
  rw [pow_add, golden_char, mul_add, mul_one, pow_succ]

theorem trace_golden_pow (k : ℕ) :
    ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k).trace = lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => simp [lucas, Matrix.trace_fin_two]
  | more n ih1 ih2 =>
    rw [golden_pow_add_two, Matrix.trace_add, ih1, ih2, lucas]

theorem lucas_eq_trace_frobenius_form (k : ℕ) :
    lucas k = Polynomial.eval 1 (Polynomial.dickson 1 (-1 : ℤ) k) :=
  lucas_eq_dickson k

#print axioms lucas_eq_dickson
#print axioms trace_golden_pow
#print axioms lucas_eq_trace_frobenius_form
#print axioms golden_char
```
