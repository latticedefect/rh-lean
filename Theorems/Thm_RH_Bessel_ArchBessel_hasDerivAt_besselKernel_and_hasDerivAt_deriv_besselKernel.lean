-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel@8fccbe02-50b0-5726-9ff8-458f4c1efea9
-- (P2M theorem 65faf78a-7002-55c0-9ce5-c98b8340e489, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel as RH.Bessel.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-hasderivat-besselkernel-and-hasderivat-deriv-besselkernel"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-hasderivat-besselkernel-and-hasderivat-deriv-besselkernel"]
theorem RH.Bessel.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.solution
