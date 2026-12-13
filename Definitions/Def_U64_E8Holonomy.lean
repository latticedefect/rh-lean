-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.cycChar, RH.GluedGenus.toPadicAlgCl, RH.GluedGenus.cycU, RH.GluedGenus.diagCyc, RH.GluedGenus.e8Exps
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.GluedGenus

section

/-- The `ℓ`-adic cyclotomic character of `Gal(ℚ̄/ℚ)`. -/
noncomputable def cycChar (ℓ : ℕ) [Fact ℓ.Prime] : Field.absoluteGaloisGroup ℚ →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ))

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- `ℤ_ℓ → ℚ̄_ℓ`. -/
noncomputable def toPadicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ] →+* PadicAlgCl ℓ :=
  (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The `ℓ`-adic cyclotomic character with values in `ℚ̄_ℓ`. -/
noncomputable def cycU (ℓ : ℕ) [Fact ℓ.Prime] : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ :=
  (Units.map (toPadicAlgCl ℓ).toMonoidHom).comp (cycChar ℓ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The diagonal representation `σ ↦ diag(χ(σ)^{k i})`, `χ` the `ℓ`-adic cyclotomic character. -/
noncomputable def diagCyc (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (k : Fin n → ℕ) :
    Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) where
  toFun σ := ⟨Matrix.diagonal fun i => ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i,
    Matrix.diagonal fun i => (((cycU ℓ σ)⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ k i,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← mul_pow, Units.mul_inv, one_pow],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← mul_pow, Units.inv_mul, one_pow]⟩
  map_one' := by
    ext : 1
    simp
  map_mul' σ τ := by
    ext : 1
    simp [Matrix.diagonal_mul_diagonal, mul_pow]

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The exponents of the rank-8 representation: `ε⁰, …, ε⁶, ε³`. -/
def e8Exps : Fin 8 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 3]

end

end RH.GluedGenus
