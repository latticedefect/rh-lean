import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_FunctionFieldDivisor1

/-
Contains code from riemann-roch-function-fields
(https://github.com/vaca22/riemann-roch-function-fields, commit dbca5bee),
Copyright (c) 2026 Guanghao Li, released under the Apache License 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: ported to Lean v4.33.1 / Mathlib 0df444a (module headers converted, some proofs
adapted to this Mathlib, a few names qualified, `picTorsor` omitted; statements unchanged), then
split into prove2.me definitions and theorems, with comments removed.
-/

set_option linter.style.haveILetI false

section
section
open scoped nonZeroDivisors Polynomial RatFunc
noncomputable section
namespace FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
attribute [local instance] FunctionField.Chart.instDecidableEqRatFuncDivisorFile
theorem finite_factorDegree_eq_relNorm (I : Ideal (ringOfIntegers k K)) (hI : I ≠ ⊥) :
    ((UniqueFactorizationMonoid.normalizedFactors I).map fun P =>
      Module.finrank k (k[X] ⧸ P.under k[X]) * (P.under k[X]).inertiaDeg' P).sum =
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.relNorm k[X] I)).map fun p =>
      Module.finrank k (k[X] ⧸ p)).sum := by
  let S := ringOfIntegers k K
  letI : Algebra k[X] (FractionRing S) := inferInstance
  letI : FaithfulSMul k[X] (FractionRing S) := inferInstance
  letI : Algebra (FractionRing k[X]) (FractionRing S) :=
    FractionRing.liftAlgebra k[X] (FractionRing S)
  letI : IsScalarTower k[X] (FractionRing k[X]) (FractionRing S) :=
    FractionRing.isScalarTower_liftAlgebra k[X] (FractionRing S)
  letI : Algebra.IsSeparable (FractionRing k[X]) (FractionRing S) := by
    refine Algebra.IsSeparable.of_equiv_equiv
      (FractionRing.algEquiv k[X] k⟮X⟯).symm.toRingEquiv
      (FractionRing.algEquiv S K).symm.toRingEquiv ?_
    ext x
    exact IsFractionRing.algEquiv_commutes
      (FractionRing.algEquiv k[X] k⟮X⟯).symm
      (FractionRing.algEquiv S K).symm x
  symm
  simpa only [Nat.mul_comm] using
    Ideal.sum_normalizedFactors_relNorm_of_isSeparable I hI
      (fun p : Ideal k[X] => Module.finrank k (k[X] ⧸ p))
end FunctionField.Chart
end
end
end
