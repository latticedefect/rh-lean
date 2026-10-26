-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M theorem: LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma (e81f5184-cc59-5bb4-b460-e70105a7c929); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user (not reported by the record).
-- The statement as stored by the platform: `preamble` + "\n\n" + `formal_statement` (the join is the only added text).
-- Status Proved; title: Mellin transform of the Bessel kernel k_ν
-- Below the marker: the API field `preamble, a blank line, formal_statement`, byte for byte (762 bytes, sha256 1be6ae9ffa5edec1729d6aebaaf2aa0755613ab8564088f5a763e09fe222f4a7).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.lean
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Definitions.Def_LanglandsTunnell_ArchBessel
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open Complex MeasureTheory Set LanglandsTunnell.ArchBessel

theorem LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma (ν s : ℂ) (hs : |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2) := by sorry