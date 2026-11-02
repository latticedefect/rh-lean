-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.C8, RH.Plans.E8Hodge.negForm, RH.Plans.E8Hodge.perp, RH.Plans.E8Hodge.Idx, RH.Plans.E8Hodge.U2, RH.Plans.E8Hodge.A0, RH.Plans.E8Hodge.latB, RH.Plans.E8Hodge.Hcls, RH.Plans.E8Hodge.ι8, RH.Plans.E8Hodge.Tu
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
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

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The E₈ Cartan matrix over `ℝ`. -/
noncomputable def C8 : Matrix (Fin 8) (Fin 8) ℝ := E₈.map (Int.cast : ℤ → ℝ)

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign-flipped form `B(u, v) = −⟨u, A₀ v⟩`. -/
noncomputable def negForm (A₀ : Matrix n n ℝ) : LinearMap.BilinForm ℝ (n → ℝ) := -(Matrix.toBilin' A₀)

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `B`-orthogonal complement `T⊥ = {D | B(D, t) = 0 for all t ∈ T}` of a subspace `T`
(the "orthogonal to the trivial lattice" classes; its image is `NS/T ⊗ ℝ`, the Mordell–Weil space). -/
def perp (B : LinearMap.BilinForm ℝ V) (T : Submodule ℝ V) : Submodule ℝ V where
  carrier := {D | ∀ t ∈ T, B D t = 0}
  zero_mem' := fun t _ => by simp
  add_mem' := fun {a b} ha hb t ht => by simp [ha t ht, hb t ht]
  smul_mem' := fun c {a} ha t ht => by simp [ha t ht]

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- Index set of the rank-10 lattice: `Fin 2 ⊕ Fin 8` (the hyperbolic plane `U` and the E₈ summand). -/
abbrev Idx := Fin 2 ⊕ Fin 8

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The hyperbolic plane `U = [[0,1],[1,0]]`. -/
def U2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The "Weil-side" matrix `A₀ = (−U) ⊕ E₈` on `ℝ¹⁰`: one negative direction (the photon) and nine positive. -/
noncomputable def A0 : Matrix Idx Idx ℝ := Matrix.fromBlocks (-U2) 0 0 C8

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The Néron–Severi form `B = −A₀ = U ⊕ E₈(−1)` (signature `(1, 9)`), as a bilinear form on `ℝ¹⁰`. -/
noncomputable def latB : LinearMap.BilinForm ℝ (Idx → ℝ) := negForm A0

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The ample-type class `H = e + f` (fibre class plus zero section class `O`, or in `U`'s basis `e + f`). -/
def Hcls : Idx → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The embedding of the E₈ summand. -/
def ι8 (w : Fin 8 → ℝ) : Idx → ℝ := Sum.elim 0 w

end

end RH.E8Hodge

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- The trivial lattice `T = U` (real span of `e, f`): the vectors with zero E₈ part. It contains `H`. -/
def Tu : Submodule ℝ (Idx → ℝ) where
  carrier := {x | ∀ j, x (Sum.inr j) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {a b} ha hb j => by simp [ha j, hb j]
  smul_mem' := fun c {a} ha j => by simp [ha j]

end

end RH.E8Hodge
