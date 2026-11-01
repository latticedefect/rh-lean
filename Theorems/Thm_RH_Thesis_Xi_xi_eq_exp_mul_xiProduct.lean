-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Hadamard.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_eq_exp_mul_xiProduct
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean; laid out at the pin as module Plans.Nov01.Hadamard = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_eq_exp_mul_xiProduct
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.Xi

section
open Complex
open Metric

/-- **Step 4 — the Hadamard factorization of ξ.** Fill route: ξ/xiProduct
is entire and zero-free (the orders cancel by construction), so it has a
global logarithm (ℂ is simply connected); Borel–Carathéodory (imported
with `Xi.lean`) + `xi_growth` bound the log by `O(‖s‖ log ‖s‖)`, and
Liouville forces it to be a polynomial of degree ≤ 1. -/
@[blueprint "thm:thesis-xi-xi-eq-exp-mul-xiproduct"]
theorem xi_eq_exp_mul_xiProduct :
    ∃ A B : ℂ, ∀ s : ℂ, xi s = cexp (A + B * s) * xiProduct s := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_eq_exp_mul_xiProduct.solution

end

end RH.Thesis.Xi
