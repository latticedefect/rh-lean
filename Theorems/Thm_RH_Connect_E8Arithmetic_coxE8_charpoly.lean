-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.coxE8_charpoly
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_coxE8_charpoly
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `coxE8.charpoly = cyclotomic 30 ℤ`. -/
@[blueprint "thm:rh-connect-e8arithmetic-coxe8-charpoly"]
theorem coxE8_charpoly : coxE8.charpoly = cyclotomic 30 ℤ := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_coxE8_charpoly.solution

end

end RH.Connect.E8Arithmetic
