-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean@c526674c (whole file; commit c526674c, the Eisenstein realisation at rung 4: the Hecke walk's Fourier symbol on Eisenstein series, the Maass-Selberg kernel and the named input MaassSelbergRealisation with its line inequality) :: RH.EisensteinRung.cosTransform_heckeW_eisenstein
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/EisensteinRung.lean; laid out at the pin as module Plans.Nov07.EisensteinRung = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit49 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisensteinRung_cosTransform_heckeW_eisenstein
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.EisensteinRung

section
open Complex RH.Thesis RH.NaturalHodge

/-- For a window `g` and `p > 0`, the cosine transform of `heckeW p g` at `τ` is `p^s + p^{1−s}` times that of `g`, with `s = ½ + iτ`. Proof path: the rung route at rung 4; the Hecke walk on windows acts by the Eisenstein eigenvalue on the line `Re s = ½`. -/
@[blueprint "thm:rh-eisensteinrung-costransform-heckew-eisenstein"]
theorem cosTransform_heckeW_eisenstein {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (hp : 0 < p) (τ : ℝ) :
    ((cosTransform (heckeW p g) τ : ℝ) : ℂ) =
      ((p : ℂ) ^ ((1 / 2 : ℂ) + τ * I) + (p : ℂ) ^ (1 - ((1 / 2 : ℂ) + τ * I))) * (cosTransform g τ : ℂ) := by p2m_exact_reverting @P2MW.S_RH_EisensteinRung_cosTransform_heckeW_eisenstein.solution

end

end RH.EisensteinRung
