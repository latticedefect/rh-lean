-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma@bd585d1b-7b8f-55d1-9a77-4e725519683a
-- (P2M theorem e81f5184-cc59-5bb4-b460-e70105a7c929, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma as RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-mellin-besselkernel-eq-mul-gamma-mul-gamma"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

open Complex MeasureTheory Set RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-mellin-besselkernel-eq-mul-gamma-mul-gamma"]
theorem RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma (ν s : ℂ) (hs : |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2) := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.solution
