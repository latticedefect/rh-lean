-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/RicciPhotonProjection.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: RHClose.RicciPhotonProjection.photonProjector, RHClose.RicciPhotonProjection.unitPhoton, RHClose.RicciPhotonProjection.normalizedLaplacian
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/RicciPhotonProjection.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.RicciPhotonProjection = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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

namespace RH.Thesis.RicciPhotonProjection

noncomputable section
open Matrix
variable {H : ℕ}

/-- Orthogonal rank-one projector for a unit real vector (`BrandtVPhotonSplit.photonProjector`). -/
def photonProjector (u : Fin H → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  Matrix.vecMulVec u u

end

end RH.Thesis.RicciPhotonProjection

namespace RH.Thesis.RicciPhotonProjection

noncomputable section
open Matrix
variable {H : ℕ}

/-- The unit photon (`BrandtVPhotonSplit.unitPacketPhoton`, with `packetPhoton M := m`). -/
def unitPhoton (m : Fin H → ℝ) : Fin H → ℝ :=
  (1 / Real.sqrt (m ⬝ᵥ m)) • m

end

end RH.Thesis.RicciPhotonProjection

namespace RH.Thesis.RicciPhotonProjection

noncomputable section
open Matrix
variable {H : ℕ}

def normalizedLaplacian (A : Matrix (Fin H) (Fin H) ℝ) (q : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  ((q : ℝ) + 1) • 1 - A

end

end RH.Thesis.RicciPhotonProjection
