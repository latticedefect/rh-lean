-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M theorem: LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel (65faf78a-7002-55c0-9ce5-c98b8340e489); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user (not reported by the record).
-- The statement as stored by the platform: `preamble` + "\n\n" + `formal_statement` (the join is the only added text).
-- Status Proved; title: Modified Bessel equation for the kernel k_ν
-- Below the marker: the API field `preamble, a blank line, formal_statement`, byte for byte (740 bytes, sha256 83c4cc8fcdf4c402f921cd564569fe56849cf1aa5ee65e2ca072c1d5b13e431e).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.lean
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Mathlib.Analysis.MellinTransform
import Definitions.Def_LanglandsTunnell_ArchBessel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open LanglandsTunnell.ArchBessel

theorem LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x := by sorry