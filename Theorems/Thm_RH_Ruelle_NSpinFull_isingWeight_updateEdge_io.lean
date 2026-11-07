-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.isingWeight_updateEdge_io
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_isingWeight_updateEdge_io
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For $i\ne j$, $i\in S$, $j\notin S$, adding $t$ on edge $(i,j)$ multiplies the weight of $S$ by $e^{-2\beta t}$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — weight lemma under an edge update, supporting the Lee-Yang induction on edges. -/
@[blueprint "thm:rh-ruelle-nspinfull-isingweight-updateedge-io"]
lemma isingWeight_updateEdge_io (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (i j : Fin n)
    (hij : i ≠ j) (t : ℝ) (S : Finset (Fin n)) (hiS : i ∈ S) (hjS : j ∉ S) :
    isingWeight n (updateEdge n J i j t) β S
      = (Real.exp (-2 * β * t) : ℂ) * isingWeight n J β S := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_isingWeight_updateEdge_io.solution

end

end RH.Ruelle.NSpinFull
