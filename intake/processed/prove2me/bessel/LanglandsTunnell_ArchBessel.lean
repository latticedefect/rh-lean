-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M definition: LanglandsTunnell_ArchBessel (a50f4b82-c6f7-53cd-9da8-67951003eddd); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user (not reported by the record).
-- Below the marker: the API field `definition`, byte for byte (651 bytes, sha256 d80043b71c625418d16213eca108b6000b0744bf888fcbb1c02db4fab23f1de8).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Definitions/Def_LanglandsTunnell_ArchBessel.lean
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Mathlib.Analysis.MellinTransform

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

noncomputable section

namespace LanglandsTunnell.ArchBessel

open MeasureTheory Set

def besselKernel (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))

theorem besselKernel_def (ν : ℂ) (x : ℝ) :
    besselKernel ν x = ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1)) :=
  rfl

end LanglandsTunnell.ArchBessel

end
