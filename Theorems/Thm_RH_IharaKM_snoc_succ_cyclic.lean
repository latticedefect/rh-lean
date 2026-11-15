-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.snoc_succ_cyclic
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_snoc_succ_cyclic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a chain closed up by its first entry, the entry after `i` is the entry at the cyclic successor `i + 1`. -/
@[blueprint "thm:rh-iharakm-snoc-succ-cyclic"]
theorem snoc_succ_cyclic {α : Type*} (n : ℕ) (c : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.snoc c (c 0) : Fin (n + 2) → α) i.succ = c (i + 1) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_snoc_succ_cyclic.solution

end

end RH.IharaKM
