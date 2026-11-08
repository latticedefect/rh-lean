-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.poleMoment_heckeW_eisenstein
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_poleMoment_heckeW_eisenstein
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.EisensteinRung

section
open Complex RH.Thesis RH.NaturalHodge

/-- For a window `g` and `p > 0`, `heckeW p` multiplies the pole moment by `p^1 + p^0 = p + 1`. Proof path: the rung route at rung 4; the photon is the Eisenstein eigenvalue at `s = 1`. -/
@[blueprint "thm:rh-eisensteinrung-polemoment-heckew-eisenstein"]
theorem poleMoment_heckeW_eisenstein {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (hp : 0 < p) :
    poleMoment (heckeW p g) = ((p : ℝ) ^ (1 : ℝ) + (p : ℝ) ^ (0 : ℝ)) * poleMoment g := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_poleMoment_heckeW_eisenstein.solution

end

end RH.EisensteinRung
