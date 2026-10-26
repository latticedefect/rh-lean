-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.mellin_besselKernel_mul_besselKernel_eq@57ffd439-3fc1-5ecb-a5c5-81989fa9c538
-- (P2M theorem a71d7459-7265-5945-a7d7-7a9a7727958a, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.mellin_besselKernel_mul_besselKernel_eq.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.mellin_besselKernel_mul_besselKernel_eq as RH.Bessel.ArchBessel.mellin_besselKernel_mul_besselKernel_eq (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-mellin-besselkernel-mul-besselkernel-eq"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_mellin_besselKernel_mul_besselKernel_eq
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

open Complex MeasureTheory Set RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-mellin-besselkernel-mul-besselkernel-eq"]
theorem RH.Bessel.ArchBessel.mellin_besselKernel_mul_besselKernel_eq (μ ν s : ℂ) (hs : |μ.re| + |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel μ x * besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel μ x * besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) *
          (Complex.Gamma ((s + μ + ν) / 2) * Complex.Gamma ((s + μ - ν) / 2) *
            Complex.Gamma ((s - μ + ν) / 2) * Complex.Gamma ((s - μ - ν) / 2)) / Complex.Gamma s := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_mellin_besselKernel_mul_besselKernel_eq.solution
