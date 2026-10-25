import Mathlib

/-!
# KreinCharacterCancellation -- sector swaps kill twisted square traces

For a complete finite Hecke operator `A`, a character involution `J` records a
signed sector trace.  If an involutive double-copy swap `U` preserves `A` and
reverses `J`, cyclicity of trace forces the twisted second moment to vanish:

`trace (J * A^2) = 0`.

This is the exact finite Krein mechanism needed by the mod-120 arithmetic
octants.  Applying it to all seven nontrivial products of the three character
involutions still requires construction of the corresponding `E8`/Hecke swaps.
-/

namespace RHClose.KreinCharacterCancellation

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite data for one Krein character cancellation. -/
structure KreinSwap (A J U : Matrix n n ℝ) : Prop where
  involutive : U * U = 1
  commutes_operator : U * A = A * U
  reverses_character : U * J = -J * U

/-- Commutation with `A` propagates to its complete square. -/
theorem KreinSwap.commutes_square {A J U : Matrix n n ℝ}
    (K : KreinSwap A J U) : U * (A * A) = (A * A) * U := by
  calc
    U * (A * A) = (U * A) * A := by rw [Matrix.mul_assoc]
    _ = (A * U) * A := by rw [K.commutes_operator]
    _ = A * (U * A) := by rw [Matrix.mul_assoc]
    _ = A * (A * U) := by rw [K.commutes_operator]
    _ = (A * A) * U := by rw [Matrix.mul_assoc]

/-- Conjugation by the double-copy swap reverses the character-twisted square. -/
theorem KreinSwap.conjugate_twistedSquare_eq_neg
    {A J U : Matrix n n ℝ} (K : KreinSwap A J U) :
    U * (J * (A * A)) * U = -(J * (A * A)) := by
  calc
    U * (J * (A * A)) * U = (U * J) * (A * A) * U := by
      simp only [Matrix.mul_assoc]
    _ = (-J * U) * (A * A) * U := by rw [K.reverses_character]
    _ = -J * (U * (A * A)) * U := by rw [Matrix.mul_assoc (-J) U (A * A)]
    _ = -J * ((A * A) * U) * U := by rw [K.commutes_square]
    _ = (-J * (A * A)) * (U * U) := by simp only [Matrix.mul_assoc]
    _ = (-J * (A * A)) * 1 := by rw [K.involutive]
    _ = -(J * (A * A)) := by simp

/-- **Krein cancellation.** An involutive symmetry preserving the complete
operator and reversing a nontrivial character makes its twisted second moment
exactly zero. -/
theorem trace_character_mul_square_eq_zero
    {A J U : Matrix n n ℝ} (K : KreinSwap A J U) :
    Matrix.trace (J * (A * A)) = 0 := by
  have hcycle : Matrix.trace (U * (J * (A * A)) * U) =
      Matrix.trace (J * (A * A)) := by
    calc
      Matrix.trace (U * (J * (A * A)) * U) =
          Matrix.trace (U * U * (J * (A * A))) := by
            exact Matrix.trace_mul_cycle U (J * (A * A)) U
      _ = Matrix.trace (J * (A * A)) := by rw [K.involutive, Matrix.one_mul]
  have hneg := congrArg Matrix.trace K.conjugate_twistedSquare_eq_neg
  rw [hcycle] at hneg
  simp only [Matrix.trace_neg] at hneg
  linarith

#print axioms KreinSwap.commutes_square
#print axioms KreinSwap.conjugate_twistedSquare_eq_neg
#print axioms trace_character_mul_square_eq_zero

end RHClose.KreinCharacterCancellation
