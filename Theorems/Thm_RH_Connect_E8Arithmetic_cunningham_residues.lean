-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.cunningham_residues
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_cunningham_residues
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- `41 % 30 = 11`, `83 % 30 = 23`, `167 % 30 = 17`, `11 ∈ h4Exponents`, `23 ∉ h4Exponents`, `17 ∉ h4Exponents`. -/
@[blueprint "thm:rh-connect-e8arithmetic-cunningham-residues"]
theorem cunningham_residues : 41 % 30 = 11 ∧ 83 % 30 = 23 ∧ 167 % 30 = 17 ∧ 11 ∈ h4Exponents ∧ 23 ∉ h4Exponents ∧
    17 ∉ h4Exponents := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_cunningham_residues.solution

end

end RH.Connect.E8Arithmetic
