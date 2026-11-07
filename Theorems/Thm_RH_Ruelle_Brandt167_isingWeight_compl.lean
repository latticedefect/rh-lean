-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Brandt167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang on the Brandt 167 graph) :: ClassicalRH.LeeYang.Brandt167.isingWeight_compl
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Brandt167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Brandt167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Brandt167_isingWeight_compl
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Brandt167

noncomputable section
open Complex

/-- For symmetric $J$, the weight of the complement of $S$ equals the weight of $S$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) and rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — complement symmetry of the spin weights, feeding the inversion identity and self-inversivity of the partition function. -/
@[blueprint "thm:rh-ruelle-brandt167-isingweight-compl"]
theorem isingWeight_compl (n : ℕ) (J : Fin n → Fin n → ℝ) (hJ_symm : ∀ i j, J i j = J j i)
    (β : ℝ) (S : Finset (Fin n)) :
    isingWeight n J β (Finset.univ \ S) = isingWeight n J β S := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Brandt167_isingWeight_compl.solution

end

end RH.Ruelle.Brandt167
