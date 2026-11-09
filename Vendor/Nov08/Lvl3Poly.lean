-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/Poly.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module Poly): the module laid out at Gate A as Plans.Nov08.Lvl3Poly, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Poly — the piecewise polynomials of the level-3 block's minorant

The block's form keeps the multiplier `m − μ` only through a pointwise minorant `ℓ ≤ m − μ` on `(0, 70]`, and the kernel computes
the block's entries from the moments `∫ τ^{2s} ℓ`. For those moments to be exact finite sums, `ℓ` is a polynomial on each piece
`(t₀, t₁]`: a global part in `τ/70` minus a piece part in `(τ − c)/w`, all coefficients rational. This file fixes that
representation (`polyEval`, `Piece`, `evalList`) and reads off the piece containing a point (`evalList_eq_of_mem`).
-/

namespace RH.LevelThree.KernelBlock

/-- `∑ᵣ cs[r] xʳ`, the real polynomial with rational coefficient list `cs`. -/
noncomputable def polyEval (cs : List ℚ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range cs.length, ((cs.getD r 0 : ℚ) : ℝ) * x ^ r

/-- One piece of the minorant: on `(t₀, t₁]`, `G(τ/70) − P((τ − c)/w)` with `P` given by `coeffs`. -/
structure Piece where
  t₀ : ℚ
  t₁ : ℚ
  c : ℚ
  w : ℚ
  coeffs : List ℚ

/-- The default piece (never selected in a chained list). -/
def Piece.dflt : Piece := ⟨0, 0, 0, 1, []⟩

instance : Inhabited Piece := ⟨Piece.dflt⟩

/-- The value of piece `P` at `τ` with global part `glob`: `G(τ/70) − P((τ − c)/w)`. -/
noncomputable def Piece.eval (glob : List ℚ) (P : Piece) (τ : ℝ) : ℝ :=
  polyEval glob (τ / 70) - polyEval P.coeffs ((τ - (P.c : ℝ)) / (P.w : ℝ))

/-- The piecewise function: the value of the first piece whose right end is `≥ τ` (`0` past the last). -/
noncomputable def evalList (glob : List ℚ) : List Piece → ℝ → ℝ
  | [], _ => 0
  | P :: rest, τ => if τ ≤ (P.t₁ : ℝ) then P.eval glob τ else evalList glob rest τ

/-- Consecutive pieces: each is nonempty and ends where the next begins. -/
def chained : List Piece → Bool
  | [] => true
  | [P] => decide (P.t₀ < P.t₁)
  | P :: Q :: rest => decide (P.t₀ < P.t₁) && decide (P.t₁ = Q.t₀) && chained (Q :: rest)

theorem chained_tail {P : Piece} {rest : List Piece} (h : chained (P :: rest) = true) : chained rest = true := by
  cases rest with
  | nil => rfl
  | cons Q rest' =>
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

theorem chained_head_lt {P : Piece} {rest : List Piece} (h : chained (P :: rest) = true) : P.t₀ < P.t₁ := by
  cases rest with
  | nil => simpa [chained] using h
  | cons Q rest' =>
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

/-- In a chained list every left end is at least the first right end, past the head. -/
theorem chained_t1_le {P : Piece} {rest : List Piece} (h : chained (P :: rest) = true) :
    ∀ q < rest.length, P.t₁ ≤ (rest.getD q default).t₀ := by
  induction rest generalizing P with
  | nil => intro q hq; simp at hq
  | cons Q rest' ih =>
    intro q hq
    have h' := h
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨_, hPQ⟩, hQ⟩ := h'
    cases q with
    | zero => simp [hPQ]
    | succ q =>
      have hq' : q < rest'.length := by simpa using hq
      have := ih hQ q hq'
      have hQlt := chained_head_lt hQ
      simp only [List.getD_cons_succ]
      linarith

/-- **Reading off the piece.** In a chained list, at a point of piece `q`'s interval `(t₀, t₁]` the piecewise function is that
piece's value. -/
theorem evalList_eq_of_mem (glob : List ℚ) :
    ∀ (ps : List Piece), chained ps = true → ∀ q < ps.length, ∀ τ : ℝ,
      τ ∈ Set.Ioc ((ps.getD q default).t₀ : ℝ) ((ps.getD q default).t₁ : ℝ) →
      evalList glob ps τ = Piece.eval glob (ps.getD q default) τ := by
  intro ps
  induction ps with
  | nil => intro _ q hq; simp at hq
  | cons P rest ih =>
    intro hc q hq τ hτ
    cases q with
    | zero =>
      simp only [List.getD_cons_zero] at hτ ⊢
      simp only [evalList, if_pos hτ.2]
    | succ q =>
      have hq' : q < rest.length := by simpa using hq
      simp only [List.getD_cons_succ] at hτ ⊢
      have hle : (P.t₁ : ℝ) < τ := by
        have := chained_t1_le hc q hq'
        have h1 : ((P.t₁ : ℚ) : ℝ) ≤ ((rest.getD q default).t₀ : ℝ) := by exact_mod_cast this
        linarith [hτ.1]
      simp only [evalList, if_neg (not_le.mpr hle)]
      exact ih (chained_tail hc) q hq' τ hτ

end RH.LevelThree.KernelBlock
