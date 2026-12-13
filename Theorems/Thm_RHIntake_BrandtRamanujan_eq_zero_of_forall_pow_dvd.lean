-- GENERATED statement from intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean@5b95d6fad (whole file; commit 5b95d6fad, plans 2026-11-16/brandt ramanujan: RamanujanOfToric) :: RHIntake.BrandtRamanujan.eq_zero_of_forall_pow_dvd
-- (intake copy intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean; laid out at the pin as module Plans.Nov16.RamanujanOfToric = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RHIntake_BrandtRamanujan_eq_zero_of_forall_pow_dvd
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RHIntake.BrandtRamanujan

section
open Polynomial
open scoped Matrix

/-- An integer divisible by `r^n` for every `n`, `r ≥ 2`, is `0`. -/
@[blueprint "thm:rhintake-brandtramanujan-eq-zero-of-forall-pow-dvd"]
theorem eq_zero_of_forall_pow_dvd {r : ℕ} (hr : 2 ≤ r) {c : ℤ} (h : ∀ n : ℕ, ((r ^ n : ℕ) : ℤ) ∣ c) :
    c = 0 := by p2m_exact_reverting @P2MW.S_RHIntake_BrandtRamanujan_eq_zero_of_forall_pow_dvd.solution

end

end RHIntake.BrandtRamanujan
