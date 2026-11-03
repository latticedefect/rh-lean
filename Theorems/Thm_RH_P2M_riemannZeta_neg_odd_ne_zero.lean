-- GENERATED statement from Prove2me a58935ac-4622-43dd-9a44-324643799c43 (accepted submission 1977ea32-a07d-42a8-b179-7e53b9bc6d1f, Shuze Chen; statement by Shuze Chen) :: riemannZeta_neg_odd_ne_zero
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/riemannZeta_neg_odd_ne_zero/Theorems/Thm_riemannZeta_neg_odd_ne_zero.lean; its proof is the vendored theorem riemannZeta_neg_odd_ne_zero of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.riemannZeta_neg_odd_ne_zero.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_riemannZeta_neg_odd_ne_zero
import Mathlib

open Complex

namespace RH.P2M

@[blueprint "thm:rh-p2m-riemannzeta-neg-odd-ne-zero"]
theorem riemannZeta_neg_odd_ne_zero (n : ℕ) (hn : Odd n) :
    riemannZeta (-(n : ℂ)) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_P2M_riemannZeta_neg_odd_ne_zero.solution

end RH.P2M
