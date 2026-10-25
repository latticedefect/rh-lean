import RiemannHypothesis.GoldenTerminiLeech

/-!
# Color as transfer between two E8 nodes

The corpus's integer order-five E8 clock `A_E8` gives an invertible transfer
between two tagged copies of the same E8 basis-coordinate lattice. Transport
one way by `A_E8ᵀ` and back by its fourth power. The resulting node exchange
is involutive and flips the tag. Unlike the ambient Elser--Sloane reflection,
the transport is integral and isometric for the certified E8 Gram.

This is a genuine finite E8 node action, not yet an intertwiner of the Brandt
V-Hecke matrices or a construction of the two RH color moments.
-/

namespace RHClose.E8NodeTransfer

open Matrix RiemannHypothesis.GoldenTermini RiemannHypothesis.GoldenTerminiLeech

noncomputable section

abbrev E8Coordinates := Fin 8 → ℤ

/-- The column action corresponding to the stored row-coordinate E8 clock. -/
def clock : Matrix (Fin 8) (Fin 8) ℤ := A_E8ᵀ

theorem clock_pow_five : clock ^ 5 = 1 := by
  unfold clock
  rw [← Matrix.transpose_pow, A_E8_order5]
  simp

theorem clock_four_mul_clock : clock ^ 4 * clock = 1 := by
  rw [← pow_succ, clock_pow_five]

theorem clock_mul_clock_four : clock * clock ^ 4 = 1 := by
  rw [← pow_succ', clock_pow_five]

/-- The two E8 nodes are distinguished by a Boolean color tag. -/
abbrev TwoNode := Bool × E8Coordinates

/-- Transfer to the other E8 node, using the inverse clock on the return. -/
def nodeSwap (z : TwoNode) : TwoNode :=
  if z.1 then (false, clock ^ 4 *ᵥ z.2)
  else (true, clock *ᵥ z.2)

theorem nodeSwap_involutive (z : TwoNode) : nodeSwap (nodeSwap z) = z := by
  rcases z with ⟨b, v⟩
  cases b <;>
    simp only [nodeSwap, Bool.false_eq_true,
      ↓reduceIte, Matrix.mulVec_mulVec]
  · rw [clock_four_mul_clock, Matrix.one_mulVec]
  · rw [clock_mul_clock_four, Matrix.one_mulVec]

theorem nodeSwap_no_fixed (z : TwoNode) : nodeSwap z ≠ z := by
  rcases z with ⟨b, v⟩
  cases b <;> simp [nodeSwap]

/-- The node sign is the first color: it reverses under transfer. -/
def nodeColor (z : TwoNode) : ℝ := if z.1 then 1 else -1

theorem nodeColor_swap (z : TwoNode) : nodeColor (nodeSwap z) = -nodeColor z := by
  rcases z with ⟨b, v⟩
  cases b <;> simp [nodeColor, nodeSwap]

/-- The stored E8 Gram is preserved by the transfer clock. -/
theorem clock_gram_isometry : clockᵀ * G_E8 * clock = G_E8 := by
  simpa [clock, Matrix.mul_assoc] using A_E8_isometry

/-- The corpus's four-times-E8 Gram, evaluated on basis coordinates. -/
def e8Quadratic (v : E8Coordinates) : ℤ := v ⬝ᵥ G_E8 *ᵥ v

private theorem quadratic_mulVec_of_gram
    (A : Matrix (Fin 8) (Fin 8) ℤ)
    (hA : Aᵀ * G_E8 * A = G_E8) (v : E8Coordinates) :
    e8Quadratic (A *ᵥ v) = e8Quadratic v := by
  unfold e8Quadratic
  calc
    (A *ᵥ v) ⬝ᵥ G_E8 *ᵥ (A *ᵥ v) =
        (A *ᵥ v) ᵥ* G_E8 ⬝ᵥ (A *ᵥ v) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = (v ᵥ* (Aᵀ * G_E8)) ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.vecMul_mulVec]
    _ = (v ᵥ* (Aᵀ * G_E8 * A)) ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = v ᵥ* G_E8 ⬝ᵥ v := by rw [hA]
    _ = v ⬝ᵥ G_E8 *ᵥ v := (Matrix.dotProduct_mulVec _ _ _).symm

theorem clock_quadratic (v : E8Coordinates) :
    e8Quadratic (clock *ᵥ v) = e8Quadratic v :=
  quadratic_mulVec_of_gram clock clock_gram_isometry v

theorem clock_four_quadratic (v : E8Coordinates) :
    e8Quadratic (clock ^ 4 *ᵥ v) = e8Quadratic v := by
  have h := clock_quadratic (clock ^ 4 *ᵥ v)
  rw [Matrix.mulVec_mulVec, clock_mul_clock_four, Matrix.one_mulVec] at h
  exact h.symm

/-- Transfer preserves the E8 root-level quadratic value on each node. -/
theorem nodeSwap_quadratic (z : TwoNode) :
    e8Quadratic (nodeSwap z).2 = e8Quadratic z.2 := by
  rcases z with ⟨b, v⟩
  cases b
  · simpa [nodeSwap] using clock_quadratic v
  · simpa [nodeSwap] using clock_four_quadratic v

/-- Since `G_E8` is four times the lattice Gram, norm-two roots have value
`8` in these coordinates. The inter-node transfer preserves that level. -/
def IsRootCoordinate (v : E8Coordinates) : Prop := e8Quadratic v = 8

theorem nodeSwap_root_iff (z : TwoNode) :
    IsRootCoordinate (nodeSwap z).2 ↔ IsRootCoordinate z.2 := by
  simp only [IsRootCoordinate, nodeSwap_quadratic]

end

end RHClose.E8NodeTransfer

#print axioms RHClose.E8NodeTransfer.nodeSwap_involutive
#print axioms RHClose.E8NodeTransfer.nodeSwap_no_fixed
#print axioms RHClose.E8NodeTransfer.nodeColor_swap
#print axioms RHClose.E8NodeTransfer.clock_gram_isometry
#print axioms RHClose.E8NodeTransfer.nodeSwap_quadratic
#print axioms RHClose.E8NodeTransfer.nodeSwap_root_iff
