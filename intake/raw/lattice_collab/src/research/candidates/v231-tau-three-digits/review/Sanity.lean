import TauThreeDigits

/-! Reviewer sanity checks (V231 review, nonauthor), non-fatal. The first two examples
evaluate `Phi` DIRECTLY from the definitions (no V231 theorem used) on the basis triple
a = e1, b = e2, c = e4 over `ℤ`, fixing the sign convention independently:
right-nested Phi = -72, left-nested Phi = +72 (normSq e2 = 3, normSq [e1,e2,e4] = 24). -/

open DesertOctavian DesertOctavian.V231 DesertOctavian.V228

def ea : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def eb : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def ec : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0]

example : Phi (mmul (A ea) (mmul (A eb) (A ec))) = -72 := by
  simp [Phi, mmul, A, assoc, polar, normSq, DesertOctavian.star, e0, ea, eb, ec]

example : Phi (mmul (mmul (A ea) (A eb)) (A ec)) = 72 := by
  simp [Phi, mmul, A, assoc, polar, normSq, DesertOctavian.star, e0, ea, eb, ec]

example : normSq eb * normSq (assoc ea eb ec) = 72 := by
  simp [assoc, normSq, DesertOctavian.star, ea, eb, ec]

/-- The main identity instantiates at an arbitrary commutative ring with no extra premise. -/
example (R : Type) [CommRing R] (a b c : Fin 8 → R) :
    -Phi (mmul (A a) (mmul (A b) (A c))) = normSq b * normSq (assoc a b c) :=
  tau_three_digits a b c
