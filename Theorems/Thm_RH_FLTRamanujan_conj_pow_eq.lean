-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.conj_pow_eq
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_conj_pow_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[blueprint "thm:rh-fltramanujan-conj-pow-eq"]
theorem conj_pow_eq (D Di C : Matrix ι ι ℝ) (h1 : Di * D = 1) (h2 : D * Di = 1) (k : ℕ) :
    (D * C * Di) ^ k = D * C ^ k * Di := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_conj_pow_eq.solution

end

end RH.FLTRamanujan
