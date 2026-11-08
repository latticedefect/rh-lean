import BoundaryKernel

namespace DesertOctavian.V146
open V134 V138 V133
variable {R : Type*} [CommRing R]

/-- True labels the positive automorphism sign; false labels the negative sign. -/
def galoisSign (b : Bool) : R := if b then 1 else -1

/-- The actual diagonal automorphism of the original field multiplication table. -/
def galoisMap (e d k : Bool) (v : Fin 8 → R) : Fin 8 → R :=
  ![v 0, galoisSign e * v 1, galoisSign d * v 2,
    galoisSign e * galoisSign d * v 3, galoisSign k * v 4,
    galoisSign k * galoisSign e * v 5, galoisSign k * galoisSign d * v 6,
    galoisSign k * galoisSign e * galoisSign d * v 7]

/-- Invertible multiplier coordinates when u²+w² is nonzero. -/
def alphaCoordinates (d k : Bool) (u w : R) (a : Fin 8 → R) : Fin 8 → R :=
  fieldMul a (galoisMap false d k (quaternion 0 u 0 w))

/-- Literal negative-epsilon unnormalized inverse numerator, with original factor order. -/
def rawNegativeOperator (d k : Bool) (b a v : Fin 8 → R) : Fin 8 → R :=
  -fieldMul a (galoisMap false d k (outer b v))

/-- The full operator in alpha coordinates; its domain retains all s/t zero strata. -/
def alphaOperator (d k : Bool) (s t : R) (a v : Fin 8 → R) : Fin 8 → R :=
  -(2*t) • fieldMul a (galoisMap true (!d) (!k) v) +
    (2*s*galoisSign k) • fieldMul (fieldMul h a) (galoisMap true d (!k) v)

/-- All coordinate constraints, without division by an individual coordinate. -/
def negativeConstraints (d k : Bool) (s t : R) (a : Fin 8 → R) : Prop :=
  match d, k with
  | true, true =>
      s*a 0=0 ∧ t*a 0=0 ∧ s*a 1=0 ∧ t*a 1=0 ∧
      s*a 4=0 ∧ t*a 4=0 ∧ s*a 5=0 ∧ t*a 5=0 ∧
      s*a 2=0 ∧ s*a 3=0 ∧ s*a 6=0 ∧ s*a 7=0
  | false, true =>
      s*a 0=0 ∧ t*a 0=0 ∧ s*a 1=0 ∧ t*a 1=0 ∧
      s*a 4=0 ∧ t*a 4=0 ∧ s*a 5=0 ∧ t*a 5=0 ∧
      t*a 2=0 ∧ t*a 3=0 ∧ t*a 6=0 ∧ t*a 7=0
  | true, false =>
      t*a 0=0 ∧ t*a 1=0 ∧ s*a 5=0 ∧ s*a 6=0 ∧ t*a 6=0 ∧ s*a 7=0 ∧ t*a 7=0
  | false, false =>
      s*a 4=0 ∧ t*a 1=0 ∧ s*a 5=0 ∧ s*a 2=0 ∧ t*a 2=0 ∧ s*a 3=0 ∧ t*a 3=0

section Field
variable {K : Type*} [Field K]

noncomputable def negativeOperator (d k : Bool) (b a v : Fin 8 → K) : Fin 8 → K :=
  (normSq b)⁻¹ • rawNegativeOperator d k b a v

/-- Explicit inverse of the alpha coordinate change; its denominator is only 2U. -/
def alphaInverse (d k : Bool) (u w : K) (a : Fin 8 → K) : Fin 8 → K :=
  (2*(u^2+w^2))⁻¹ • fieldMul a
    (fieldConj (galoisMap false d k (quaternion 0 u 0 w)))

end Field
end DesertOctavian.V146
