import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# `BornRule` — unitary flip-evolution conserves the Born probabilities

## The claim (Ch 11 §11.2.3), as a real Lean theorem

The framework's quantum mechanics is the flip operator `B₂(167)` read as a Hamiltonian:
evolution is `U(t) = exp(−i B t)` (unitary because the mass-weighted `H = 3I − B` is
self-adjoint, OS-3), the amplitude to go `i → j` is `⟨j|U|i⟩`, and the **Born rule** is the
round-trip `|⟨j|U|i⟩|²` — the probability of the closed walk `i → j → i`. Section 11.2.3
states "conservation = unitarity = Ramanujan": total probability is conserved precisely
because the evolution operator is unitary.

This file proves the *formal heart* of that claim, for any finite unitary `U`: the Born
probabilities out of any state sum to one,

  `∑ⱼ ‖U j i‖² = 1`  whenever  `Uᴴ U = 1`.

The framework's `U = exp(−iBt)` is unitary (the matrix exponential of a skew-adjoint
operator; verified numerically to `3×10⁻³⁶` in Sage, `17_os_axioms_from_flip_unitarity.sage`),
so this theorem is exactly why the flip dynamics conserves probability. We prove the
*consequence of unitarity* in full generality rather than constructing `exp(−iB₂(167)t)`
symbolically (infeasible for a 15×15 ℂ matrix), which is the honest theorem-grade core.

## Tier discipline

- `born_conservation` (`∑ⱼ ‖U j i‖² = 1` for unitary `U`): **theorem-grade** (proved from
  `Uᴴ U = 1` via `Complex.mul_conj`, general finite linear algebra — not `decide`).
- "the framework's `U = exp(−iBt)` is unitary, so flip-evolution conserves probability":
  **identification-grade** for the `U = exp(−iBt)` reading (Ch 11 is the QM-from-flips
  pillar, structural not from-axioms); the unitarity → conservation step is this theorem.

## Source pointers

- thesis_final Ch 11 §11.2.2–§11.2.3 (Born rule = round trip; conservation = unitarity);
  memory `qm-pillar-opened-from-flips` (the pillar is identification-tier).
- `fresh_derivation/90_quantum_mechanics/17_os_axioms_from_flip_unitarity.sage` — `U(t) =
  exp(−iBt)` unitary to `3×10⁻³⁶` (OS-1); Born rule = closed walk to `1.5×10⁻³⁶` (OS-3).

## Cross-references

- `Framework/Brandt/QubitFromIsogeny.lean` — the qubit `q = 2`, the 14 cuspidal quantum
  modes; the state space this evolution acts on.
- `Physlib.QuantumInfo.Finite.MState` — the mixed-state / Born-rule formalism this is the
  conservation law for (a `Ket`'s evolution stays normalised iff `U` is unitary).
-/

namespace Framework.QuantumMechanics

open Matrix Complex BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Unitary evolution conserves the Born probabilities.** For a finite unitary matrix
    `U` (i.e. `Uᴴ U = 1`), the transition probabilities `normSq (U j i) = |⟨j|U|i⟩|²` out
    of basis state `i` sum to one. This is Ch 11 §11.2.3 "conservation = unitarity": the
    framework's flip evolution `U(t) = exp(−iBt)` is unitary, so total probability is
    conserved. -/
theorem born_conservation (U : Matrix d d ℂ) (hU : Uᴴ * U = 1) (i : d) :
    ∑ j, Complex.normSq (U j i) = 1 := by
  -- Read off the (i,i) entry of Uᴴ U = 1.
  have hii := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  simp only [Matrix.conjTranspose_apply] at hii
  -- hii : ∑ j, star (U j i) * U j i = 1
  -- Each term: star z * z = z * conj z = ↑(normSq z).
  have step : ∀ j, star (U j i) * U j i = ((Complex.normSq (U j i) : ℝ) : ℂ) := by
    intro j; rw [mul_comm]; exact Complex.mul_conj (U j i)
  rw [Finset.sum_congr rfl (fun j _ => step j), ← Complex.ofReal_sum] at hii
  exact_mod_cast hii

end Framework.QuantumMechanics
