-- GENERATED definitions from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.src, RH.IharaKM.tgt, RH.IharaKM.link, RH.IharaKM.Follows, RH.IharaKM.instDecidableFollows, RH.IharaKM.Reduced, RH.IharaKM.instDecidableReduced, RH.IharaKM.hol, RH.IharaKM.loopSum
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_IharaKM
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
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

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- Where a directed edge starts: `inl e` is the edge `e` run forward, `inr e` is `e` run backward. -/
def src : E ⊕ E → V
  | .inl e => G.s e
  | .inr e => G.t e

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- Where a directed edge ends. -/
def tgt : E ⊕ E → V
  | .inl e => G.t e
  | .inr e => G.s e

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- The transport along a directed edge: `X e` forward, `(X e)⁻¹` backward. -/
def link : E ⊕ E → Matrix κ κ 𝕜
  | .inl e => X e
  | .inr e => (X e)⁻¹

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- `d'` may follow `d` on a reduced path: it starts where `d` ends and is not `d` run backward. -/
def Follows (d d' : E ⊕ E) : Prop := tgt G d = src G d' ∧ d' ≠ d.swap

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

instance (d d' : E ⊕ E) : Decidable (Follows G d d') := by
  unfold Follows
  infer_instance

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- A closed reduced path of length `n + 1`: every directed edge is followed by the next, the last by the first. -/
def Reduced {n : ℕ} (f : Fin (n + 1) → E ⊕ E) : Prop := ∀ i, Follows G (f i) (f (i + 1))

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

instance {n : ℕ} (f : Fin (n + 1) → E ⊕ E) : Decidable (Reduced G f) := by
  unfold Reduced
  infer_instance

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- The Wilson loop of a path: the ordered product of the transports along it. -/
def hol {n : ℕ} (f : Fin n → E ⊕ E) : Matrix κ κ 𝕜 := (List.ofFn fun i => link X (f i)).prod

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- The sum of the traces of the Wilson loops over the closed reduced paths of length `n + 1`. -/
def loopSum (n : ℕ) : 𝕜 := ∑ f : Fin (n + 1) → E ⊕ E, if Reduced G f then trace (hol X f) else 0

end

end RH.IharaKM
