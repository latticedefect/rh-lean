-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero@0aa8ca95-d01f-56fb-912c-91518068335b
-- (P2M theorem f4ca9ef2-03c6-5948-bc45-46c7fa34f4d4, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.exists_besselKernel_ne_zero as RH.Bessel.ArchBessel.exists_besselKernel_ne_zero (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-exists-besselkernel-ne-zero"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-exists-besselkernel-ne-zero"]
theorem RH.Bessel.ArchBessel.exists_besselKernel_ne_zero (ν : ℂ) :
    ∃ x : ℝ, 0 < x ∧ besselKernel ν x ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_exists_besselKernel_ne_zero.solution
