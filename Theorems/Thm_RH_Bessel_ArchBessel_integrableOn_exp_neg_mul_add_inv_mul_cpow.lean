-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow@2eaad221-4da0-5df3-adae-6bd94552c049
-- (P2M theorem bb5de16d-f43b-51d9-8004-5471bc244923, its statement as the platform stores it: preamble + formal_statement; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow.statement.lean)
-- statement stub of LanglandsTunnell.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow as RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (`by sorry`, as on the platform); `@[blueprint "thm:bessel-archbessel-integrableon-exp-neg-mul-add-inv-mul-cpow"]` inserted.
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`).
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Bessel_ArchBessel_integrableOn_exp_neg_mul_add_inv_mul_cpow
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.MellinTransform

open RH.Bessel.ArchBessel

@[blueprint "thm:bessel-archbessel-integrableon-exp-neg-mul-add-inv-mul-cpow"]
theorem RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_Bessel_ArchBessel_integrableOn_exp_neg_mul_add_inv_mul_cpow.solution
