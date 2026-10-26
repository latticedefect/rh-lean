-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub@6c2586ed-5e51-5108-a41b-f985a40fe52e
-- (P2M theorem d2c3d82a-3419-5248-b285-42f2100d918d, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub as RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-mul-besselkernel-eq-mul-sub"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-mul-besselkernel-eq-mul-sub"]
theorem RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    ν * besselKernel ν x = (x : ℂ) / 2 * (besselKernel (ν + 1) x - besselKernel (ν - 1) x) := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub.solution
