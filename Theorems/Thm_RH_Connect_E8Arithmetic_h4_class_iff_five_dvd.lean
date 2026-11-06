-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean@3fa75e06 (whole file; commit 3fa75e06, E8 Coxeter arithmetic (canonical for coxE8_phi30)) :: RH.Connect.E8Arithmetic.h4_class_iff_five_dvd
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean; laid out at the pin as module Plans.Nov01.E8Arithmetic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_E8Arithmetic_h4_class_iff_five_dvd
import Definitions.Def_RH_Lattice_E8Arithmetic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.E8Arithmetic

section
open Matrix Polynomial

/-- For a prime p>5, p mod 30 is an H4 exponent exactly when 5 divides $p^2-1$. -/
@[blueprint "thm:rh-connect-e8arithmetic-h4-class-iff-five-dvd"]
theorem h4_class_iff_five_dvd {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    p % 30 ∈ h4Exponents ↔ 5 ∣ p ^ 2 - 1 := by p2m_exact_reverting @P2MW.S_RH_Connect_E8Arithmetic_h4_class_iff_five_dvd.solution

end

end RH.Connect.E8Arithmetic
