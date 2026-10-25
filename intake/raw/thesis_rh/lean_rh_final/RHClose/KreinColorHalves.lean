import RHClose.KreinCharacterCancellation

/-!
# KreinColorHalves -- Krein swaps give the two exact color halves

`ThreeColorHalfClose.ThreeColorHorizonLimits` asks for two finite identities:
the first color moment is half the pre-color moment, and the coherent trace is
half the first color moment.  With binary color projectors
`P_i = (1 + eps_i J_i)/2`, both are exact once three twisted second moments
vanish:

* `trace (J_1 A^2) = 0`,
* `trace (J_2 A^2) = 0`,
* `trace (J_2 J_1 A^2) = 0`.

`KreinCharacterCancellation` supplies each zero from an involutive swap that
commutes with `A` and reverses the character.  A swap reversing one character
and commuting with the other also reverses their product, so two swaps
suffice.

Setting `A = 1` shows that any character admitting a Krein swap is traceless:
its two sectors have equal dimension.  So the swaps cannot act on a carrier
whose character is unbalanced; in particular not the fifteen-dimensional
`B_2(167)` module graded by Fricke (trace `11`), and not the raw prime-label
sectors, which are balanced only asymptotically.

This module is finite linear algebra.  It does not construct the swaps on a
Hecke carrier, identify `coherentHorizonTraceSquare` with the second color
trace, or prove either continuum limit.

Stands on: `Mathlib/LinearAlgebra/Matrix/Trace.lean` (`trace_mul_cycle`) and
`RHClose.KreinCharacterCancellation`.
-/

namespace RHClose.KreinColorHalves

open Matrix
open RHClose.KreinCharacterCancellation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Cancellation for any operator commuting with the swap -/

/-- An involution commuting with `B` and reversing `J` kills `trace (J * B)`. -/
theorem trace_character_mul_eq_zero_of_commute {B J U : Matrix n n ℝ}
    (hU : U * U = 1) (hB : U * B = B * U) (hJ : U * J = -J * U) :
    Matrix.trace (J * B) = 0 := by
  have hconj : U * (J * B) * U = -(J * B) := by
    calc
      U * (J * B) * U = (U * J) * (B * U) := by simp only [Matrix.mul_assoc]
      _ = (-J * U) * (B * U) := by rw [hJ]
      _ = -J * ((U * B) * U) := by simp only [Matrix.mul_assoc]
      _ = -J * ((B * U) * U) := by rw [hB]
      _ = -J * (B * (U * U)) := by simp only [Matrix.mul_assoc]
      _ = -(J * B) := by rw [hU]; simp
  have hcycle : Matrix.trace (U * (J * B) * U) = Matrix.trace (J * B) := by
    rw [Matrix.trace_mul_cycle U (J * B) U, hU, Matrix.one_mul]
  have hneg := congrArg Matrix.trace hconj
  rw [hcycle, Matrix.trace_neg] at hneg
  linarith

/-- The swap commutes with every power of the operator. -/
theorem commutes_pow {A J U : Matrix n n ℝ} (K : KreinSwap A J U) (k : ℕ) :
    U * A ^ k = A ^ k * U := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      U * A ^ (k + 1) = (U * A ^ k) * A := by rw [pow_succ, Matrix.mul_assoc]
      _ = (A ^ k * U) * A := by rw [ih]
      _ = A ^ k * (U * A) := by rw [Matrix.mul_assoc]
      _ = A ^ k * (A * U) := by rw [K.commutes_operator]
      _ = A ^ (k + 1) * U := by rw [pow_succ, Matrix.mul_assoc]

/-- **Every twisted moment vanishes**, not only the second. -/
theorem trace_character_mul_pow_eq_zero {A J U : Matrix n n ℝ}
    (K : KreinSwap A J U) (k : ℕ) :
    Matrix.trace (J * A ^ k) = 0 :=
  trace_character_mul_eq_zero_of_commute K.involutive (commutes_pow K k)
    K.reverses_character

/-- **Balance.**  A character admitting a Krein swap is traceless. -/
theorem trace_character_eq_zero {A J U : Matrix n n ℝ}
    (K : KreinSwap A J U) : Matrix.trace J = 0 := by
  simpa using trace_character_mul_pow_eq_zero K 0

/-! ## Two swaps give the product character -/

/-- A swap reversing `J₁` and commuting with `J₂` reverses `J₁ * J₂`. -/
theorem kreinSwap_mul_of_commute_right {A J₁ J₂ U : Matrix n n ℝ}
    (K : KreinSwap A J₁ U) (h : U * J₂ = J₂ * U) :
    KreinSwap A (J₁ * J₂) U :=
  ⟨K.involutive, K.commutes_operator, by
    calc
      U * (J₁ * J₂) = (U * J₁) * J₂ := by rw [Matrix.mul_assoc]
      _ = (-J₁ * U) * J₂ := by rw [K.reverses_character]
      _ = -J₁ * (U * J₂) := by rw [Matrix.mul_assoc]
      _ = -J₁ * (J₂ * U) := by rw [h]
      _ = -(J₁ * J₂) * U := by simp [Matrix.mul_assoc]⟩

/-- A swap commuting with `J₁` and reversing `J₂` reverses `J₁ * J₂`. -/
theorem kreinSwap_mul_of_commute_left {A J₁ J₂ U : Matrix n n ℝ}
    (h : U * J₁ = J₁ * U) (K : KreinSwap A J₂ U) :
    KreinSwap A (J₁ * J₂) U :=
  ⟨K.involutive, K.commutes_operator, by
    calc
      U * (J₁ * J₂) = (U * J₁) * J₂ := by rw [Matrix.mul_assoc]
      _ = (J₁ * U) * J₂ := by rw [h]
      _ = J₁ * (U * J₂) := by rw [Matrix.mul_assoc]
      _ = J₁ * (-J₂ * U) := by rw [K.reverses_character]
      _ = -(J₁ * J₂) * U := by simp [Matrix.mul_assoc]⟩

/-! ## Binary color projectors and the two halves -/

/-- The binary color projector `(1 + eps J)/2`. -/
noncomputable def colorProjector (eps : ℝ) (J : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (1 + eps • J)

/-- Trace expansion of one color projector. -/
theorem trace_colorProjector_mul (eps : ℝ) (J B : Matrix n n ℝ) :
    Matrix.trace (colorProjector eps J * B) =
      (1 / 2 : ℝ) * Matrix.trace B + (eps / 2) * Matrix.trace (J * B) := by
  simp only [colorProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  ring

/-- Trace expansion of a character times one color projector. -/
theorem trace_mul_colorProjector_mul (J : Matrix n n ℝ) (eps : ℝ)
    (J' B : Matrix n n ℝ) :
    Matrix.trace (J * (colorProjector eps J' * B)) =
      (1 / 2 : ℝ) * Matrix.trace (J * B) +
        (eps / 2) * Matrix.trace (J * J' * B) := by
  simp only [colorProjector, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, Matrix.mul_assoc]
  ring

/-- **First color half.**  One Krein swap makes the first color moment exactly
half of the pre-color second moment. -/
theorem trace_firstColor_eq_half {A J₁ U₁ : Matrix n n ℝ}
    (K₁ : KreinSwap A J₁ U₁) (eps₁ : ℝ) :
    Matrix.trace (colorProjector eps₁ J₁ * (A * A)) =
      (1 / 2 : ℝ) * Matrix.trace (A * A) := by
  rw [trace_colorProjector_mul eps₁ J₁ (A * A),
    trace_character_mul_square_eq_zero K₁]
  ring

/-- **Second color half.**  Swaps for `J₂` and `J₂ * J₁` make the second color
moment exactly half of the first. -/
theorem trace_secondColor_eq_half {A J₁ J₂ U₂ U₂₁ : Matrix n n ℝ}
    (K₂ : KreinSwap A J₂ U₂) (K₂₁ : KreinSwap A (J₂ * J₁) U₂₁)
    (eps₁ eps₂ : ℝ) :
    Matrix.trace
        (colorProjector eps₂ J₂ * (colorProjector eps₁ J₁ * (A * A))) =
      (1 / 2 : ℝ) * Matrix.trace (colorProjector eps₁ J₁ * (A * A)) := by
  rw [trace_colorProjector_mul eps₂ J₂ (colorProjector eps₁ J₁ * (A * A)),
    trace_mul_colorProjector_mul J₂ eps₁ J₁ (A * A),
    trace_character_mul_square_eq_zero K₂,
    trace_character_mul_square_eq_zero K₂₁]
  ring

/-- **Two exact color halves from two swaps.**  If `U₁` reverses `J₁` and
`U₂` reverses `J₂` while commuting with `J₁`, then both half identities of
`ThreeColorHorizonLimits` hold exactly for the projected traces. -/
theorem twoColor_halves_of_two_swaps {A J₁ J₂ U₁ U₂ : Matrix n n ℝ}
    (K₁ : KreinSwap A J₁ U₁) (K₂ : KreinSwap A J₂ U₂)
    (h₂₁ : U₂ * J₁ = J₁ * U₂) (eps₁ eps₂ : ℝ) :
    Matrix.trace (colorProjector eps₁ J₁ * (A * A)) =
        (1 / 2 : ℝ) * Matrix.trace (A * A) ∧
      Matrix.trace
          (colorProjector eps₂ J₂ * (colorProjector eps₁ J₁ * (A * A))) =
        (1 / 2 : ℝ) * Matrix.trace (colorProjector eps₁ J₁ * (A * A)) :=
  ⟨trace_firstColor_eq_half K₁ eps₁,
    trace_secondColor_eq_half K₂ (kreinSwap_mul_of_commute_right K₂ h₂₁)
      eps₁ eps₂⟩

/-- The two exact halves compose to the quarter. -/
theorem trace_twoColor_eq_quarter {A J₁ J₂ U₁ U₂ : Matrix n n ℝ}
    (K₁ : KreinSwap A J₁ U₁) (K₂ : KreinSwap A J₂ U₂)
    (h₂₁ : U₂ * J₁ = J₁ * U₂) (eps₁ eps₂ : ℝ) :
    Matrix.trace
        (colorProjector eps₂ J₂ * (colorProjector eps₁ J₁ * (A * A))) =
      (1 / 4 : ℝ) * Matrix.trace (A * A) := by
  obtain ⟨h1, h2⟩ := twoColor_halves_of_two_swaps K₁ K₂ h₂₁ eps₁ eps₂
  rw [h2, h1]
  ring

#print axioms trace_character_mul_eq_zero_of_commute
#print axioms commutes_pow
#print axioms trace_character_mul_pow_eq_zero
#print axioms trace_character_eq_zero
#print axioms kreinSwap_mul_of_commute_right
#print axioms kreinSwap_mul_of_commute_left
#print axioms trace_colorProjector_mul
#print axioms trace_mul_colorProjector_mul
#print axioms trace_firstColor_eq_half
#print axioms trace_secondColor_eq_half
#print axioms twoColor_halves_of_two_swaps
#print axioms trace_twoColor_eq_quarter

end RHClose.KreinColorHalves
