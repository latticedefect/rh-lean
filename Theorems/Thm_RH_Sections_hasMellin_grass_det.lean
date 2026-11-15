-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.hasMellin_grass_det
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_grass_det
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_U63_SectionsGrassmann
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial RH.Thesis

/-- **On Mellin transforms the Grassmann determinant over `S` is multiplication by `det(1 − W(s))`.** The statement `hasMellin_grass_eulerDet` with the multiplier written as the determinant. -/
@[blueprint "thm:rh-sections-hasmellin-grass-det"]
theorem hasMellin_grass_det (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s ((1 - primeDiag S s).det * m) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_grass_det.solution

end

end RH.Sections
