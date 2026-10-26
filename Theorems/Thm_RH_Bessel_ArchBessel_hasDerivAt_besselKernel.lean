-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel@61191209-b1c7-5c98-aafa-675065d35dc0
-- (P2M theorem 58665965-0ccc-56d8-a0f7-a059150b2ab5, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel as RH.Bessel.ArchBessel.hasDerivAt_besselKernel (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-hasderivat-besselkernel"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-hasderivat-besselkernel"]
theorem RH.Bessel.ArchBessel.hasDerivAt_besselKernel (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x)
      (-(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) x := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel.solution
