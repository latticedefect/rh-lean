-- GENERATED from prove2me/LanglandsTunnell_ArchBessel@a50f4b82-c6f7-53cd-9da8-67951003eddd
-- (P2M definition a50f4b82-c6f7-53cd-9da8-67951003eddd; intake copy intake/raw/prove2me/bessel/LanglandsTunnell_ArchBessel.lean) Def bundle Def_RH_Bessel: besselKernel, besselKernel_def.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Mathlib.Analysis.MellinTransform

noncomputable section

namespace RH.Bessel.ArchBessel

open MeasureTheory Set

def besselKernel (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))

theorem besselKernel_def (ν : ℂ) (x : ℝ) :
    besselKernel ν x = ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1)) :=
  rfl

end RH.Bessel.ArchBessel

end
