-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsLevel.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: SectionsLevel) :: RH.Sections.hasMellin_grass_eulerDet
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsLevel.lean; laid out at the pin as module Plans.Nov14.SectionsLevel = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_grass_eulerDet
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_U63_SectionsLevel
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Sections

noncomputable section
open RH.Thesis

/-- `hasMellin_grass` in this notation: on Mellin transforms the Grassmann determinant over `S` is multiplication by
`eulerDet S`. Proof path: names the function whose logarithmic derivative is the level's prime kernel. -/
@[blueprint "thm:rh-sections-hasmellin-grass-eulerdet"]
theorem hasMellin_grass_eulerDet (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s (eulerDet S s * m) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_grass_eulerDet.solution

end

end RH.Sections
