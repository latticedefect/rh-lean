-- GENERATED definitions from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM) :: RH.IharaKM.Graph, RH.IharaKM.Graph.rec, RH.IharaKM.Graph.noConfusion, RH.IharaKM.Graph.casesOn, RH.IharaKM.Graph.mk, RH.IharaKM.Graph.mk.noConfusion, RH.IharaKM.Graph.s, RH.IharaKM.Graph.t, RH.IharaKM.Is, RH.IharaKM.It, RH.IharaKM.St, RH.IharaKM.D, RH.IharaKM.Xh, RH.IharaKM.Yh, RH.IharaKM.En, RH.IharaKM.J, RH.IharaKM.W, RH.IharaKM.A, RH.IharaKM.zeta, RH.IharaKM.deg, RH.IharaKM.kmMass, RH.IharaKM.linkAd
-- (intake copy intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean; laid out at the pin as module Plans.Nov11.IharaKM = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker

/-- A finite graph: the edge `e` runs from `s e` to `t e` (loops and multiple edges allowed). -/
structure Graph (V E : Type*) where
  s : E → V
  t : E → V

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (𝕜)

/-- Source incidence `[s e = v]`. -/
def Is : Matrix E V 𝕜 := of fun e v => if G.s e = v then 1 else 0

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (𝕜)

/-- Target incidence `[t e = v]`. -/
def It : Matrix E V 𝕜 := of fun e v => if G.t e = v then 1 else 0

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (𝕜)
variable (κ)

/-- The start matrix on directed edges: the forward copy of `e` starts at `s e`, the reversed copy at `t e`. -/
def St : Matrix ((κ × E) ⊕ (κ × E)) (κ × V) 𝕜 :=
  fromRows ((1 : Matrix κ κ 𝕜) ⊗ₖ Is 𝕜 G) ((1 : Matrix κ κ 𝕜) ⊗ₖ It 𝕜 G)

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (𝕜)
variable (κ)

/-- `D = Stᵀ St`, the degree matrix (`D_eq`). -/
def D : Matrix (κ × V) (κ × V) 𝕜 := (St 𝕜 κ G)ᵀ * St 𝕜 κ G

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The forward transports, block diagonal over the edges. -/
def Xh : Matrix (κ × E) (κ × E) 𝕜 := blockDiagonal X

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The backward transports `(X e)⁻¹`. -/
def Yh : Matrix (κ × E) (κ × E) 𝕜 := blockDiagonal fun e => (X e)⁻¹

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The end matrix with transports: the forward copy of `e` ends at `t e` carrying `X e`, the reversed copy ends at
`s e` carrying `(X e)⁻¹`. -/
def En : Matrix ((κ × E) ⊕ (κ × E)) (κ × V) 𝕜 :=
  fromRows (Xh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ It 𝕜 G)) (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ Is 𝕜 G))

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The reversal of directed edges with its transport. -/
def J : Matrix ((κ × E) ⊕ (κ × E)) ((κ × E) ⊕ (κ × E)) 𝕜 := fromBlocks 0 (Xh X) (Yh X) 0

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The non-backtracking edge matrix with transports (Matsuura–Ohta (2.9); entries in `W_ff`, `W_fb`, `W_bf`,
`W_bb`). -/
def W : Matrix ((κ × E) ⊕ (κ × E)) ((κ × E) ⊕ (κ × E)) 𝕜 := En G X * (St 𝕜 κ G)ᵀ - J X

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The twisted adjacency matrix (Matsuura–Ohta (2.12); entries in `A_apply`). -/
def A : Matrix (κ × V) (κ × V) 𝕜 := (St 𝕜 κ G)ᵀ * En G X

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The extended Ihara zeta function `ζ_G(u; X) = det(1 − u W)⁻¹` (Matsuura–Ohta (2.8)). -/
def zeta (u : 𝕜) : 𝕜 := (1 - u • W G X).det⁻¹

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)

/-- The degree: the number of edges leaving `v` plus the number arriving. -/
def deg (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.s e = v).card + (Finset.univ.filter fun e => G.t e = v).card

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)
variable {X}
variable (X)

/-- The gKM mass matrix at the tuning `m_v² = 1 + (deg v − 1) q²` (Matsuura–Ohta (3.9)). -/
def kmMass (q : 𝕜) : Matrix (κ × V) (κ × V) 𝕜 := diagonal fun iv => 1 + ((deg G iv.2 : 𝕜) - 1) * q ^ 2

end

end RH.IharaKM

namespace RH.IharaKM

noncomputable section
open Matrix
open scoped Kronecker
variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)
variable (X : E → Matrix κ κ 𝕜)
variable {X}
variable (X)

/-- The adjoint link `U ⊗ U†` of the gKM model. -/
def linkAd {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := U ⊗ₖ star U

end

end RH.IharaKM
