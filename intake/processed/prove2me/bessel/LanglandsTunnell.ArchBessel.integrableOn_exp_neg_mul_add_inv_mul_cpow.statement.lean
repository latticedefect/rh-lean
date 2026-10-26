-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M theorem: LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (bb5de16d-f43b-51d9-8004-5471bc244923); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user (not reported by the record).
-- The statement as stored by the platform: `preamble` + "\n\n" + `formal_statement` (the join is the only added text).
-- Status Proved; title: Integrability of the K-Bessel integrand on (0,∞)
-- Below the marker: the API field `preamble, a blank line, formal_statement`, byte for byte (556 bytes, sha256 0a956369d2c9d43ef19427d456547d3a9b52785e003c8fc92aa12e5128f80930).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_ArchBessel_integrableOn_exp_neg_mul_add_inv_mul_cpow.lean
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Mathlib.Analysis.MellinTransform
import Definitions.Def_LanglandsTunnell_ArchBessel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open LanglandsTunnell.ArchBessel

theorem LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) (Set.Ioi 0) := by sorry