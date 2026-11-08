import ClockAlgebra

/-! The four actual coordinate planes and their positive weighted norm blocks. -/
namespace DesertOctavian.V209
noncomputable section

def plane : Fin 8 → Fin 4 := ![0, 1, 2, 3, 2, 1, 3, 0]

def blockNorm (r : Fin 4) (x : VecR) : ℝ :=
  ![x 0 ^ 2 + 6 * x 7 ^ 2, 2 * x 1 ^ 2 + 2 * x 5 ^ 2,
    3 * x 2 ^ 2 + x 4 ^ 2, 6 * x 3 ^ 2 + 3 * x 6 ^ 2] r

def inPlane (r : Fin 4) (x : VecR) : Prop :=
  ∀ i, plane i ≠ r → x i = 0

def samePlane (x y : VecR) : Prop :=
  ∃ r, inPlane r x ∧ inPlane r y

def featureTransport (x y : VecR) (a b : ℝ) : Prop :=
  (∀ i j, plane i ≠ plane j → a * y i * y j = b * x i * x j) ∧
  (∀ r, a * blockNorm r y = b * blockNorm r x)

end
end DesertOctavian.V209
