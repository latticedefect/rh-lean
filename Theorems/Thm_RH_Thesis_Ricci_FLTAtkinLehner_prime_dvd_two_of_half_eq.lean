-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.prime_dvd_two_of_half_eq
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_prime_dvd_two_of_half_eq
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra
open scoped TensorProduct
open IsDedekindDomain NumberField

/-- `c / 2 = ± 1 / p` with `c` an integer forces `p ∣ 2`. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-prime-dvd-two-of-half-eq"]
theorem prime_dvd_two_of_half_eq (p : ℕ) (hpp : p.Prime) (c : ℤ) (ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (h : (c : ℚ) / 2 = ε * (p : ℚ)⁻¹) : p = 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_prime_dvd_two_of_half_eq.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
