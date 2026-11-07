-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.pencil_hodge_of_eichler
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_pencil_hodge_of_eichler
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For `L : LevelData ι` satisfying `EichlerCorrespondence L.m L.B L.primes` and a Hecke prime `ℓ ∈ L.primes`, `HodgeHyp (pencilForm L.m (2 * √ℓ) (L.B ℓ)) (fun _ => 1)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-pencil-hodge-of-eichler"]
theorem pencil_hodge_of_eichler [Nonempty ι] (L : LevelData ι) (hE : EichlerCorrespondence L.m L.B L.primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_EsTower_pencil_hodge_of_eichler.solution

end

end RH.EsTower
