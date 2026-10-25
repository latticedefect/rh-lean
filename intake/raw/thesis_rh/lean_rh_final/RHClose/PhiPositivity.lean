/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.HankelTower

/-!
# `RHClose.PhiPositivity` — `PhiNonneg` discharged: Pólya's kernel is nonnegative

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus
(and Mathlib under it) almost always already contains or has REDUCED what you are about to build.
Search under MATHEMATICAL names; name the corpus file the work stands on; absence claims require an
exhaustive SHOWN search. THE THIRD CORPUS: `ClassicalRH/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` are corpora under the SAME rule.

`RHClose/HankelTower.lean` carried `PhiNonneg : ∀ u, 0 ≤ Φ u` as a NAMED, UNPROVED hypothesis, with
the note that it is classical (Pólya) but absent from this tree. It is not absent any more, and the
proof needs nothing exotic — only a term-sign computation plus the tree's own `polya_even`.

## The argument

`Φ(u) = ∑' n, (2π²n⁴e^{9u/2} − 3πn²e^{5u/2})·e^{−πn²e^{2u}}`. Factor the `n`-th term as
`n²·e^{5u/2}·(2π²n²e^{2u} − 3π)·e^{−πn²e^{2u}}`. For `u ≥ 0` and `n ≥ 1` we have `n²e^{2u} ≥ 1`, so the
bracket is at least `2π² − 3π = π(2π − 3) > 0` since `2π > 6 > 3`. **Every term is nonnegative on
`u ≥ 0`**, and the `n = 0` term vanishes. For `u < 0`, `polya_even` (`PolyaKernelSchwartz.lean:857`,
already proved from Jacobi's functional equation) reflects to the nonnegative side.

So the positivity is termwise on the half-line and comes from the functional equation on the other —
no analytic estimate anywhere. This makes `HankelTower.hankel_posSemidef` UNCONDITIONAL.
-/

namespace RHClose.PhiPositivity

open RiemannHypothesis.PolyaKernel

noncomputable section

/-- Each term of `Φ` is nonnegative for `u ≥ 0`: the bracket `2π²n²e^{2u} − 3π` is positive
already at `n = 1, u = 0`, where it is `π(2π − 3) > 0`. -/
theorem term_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp2 : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hexp5 : (0 : ℝ) < Real.exp (5 * u / 2) := Real.exp_pos _
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  -- `e^{9u/2} = e^{5u/2} · e^{2u}`
  have hsplit : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  refine mul_nonneg ?_ (Real.exp_pos _).le
  rw [hsplit]
  have hprod : (1 : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
  have hpi2 : (3 : ℝ) * Real.pi ≤ 2 * Real.pi ^ 2 := by
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (by linarith : (0:ℝ) < 2 * Real.pi - 3)]
  have hkey : 3 * Real.pi ≤ 2 * Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (2 * u)) := by
    have hmul : 2 * Real.pi ^ 2 * 1 ≤ 2 * Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (2 * u)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith
  have hfac : 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * (Real.exp (5 * u / 2) * Real.exp (2 * u))
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      = Real.exp (5 * u / 2) * (n : ℝ) ^ 2
        * (2 * Real.pi ^ 2 * ((n : ℝ) ^ 2 * Real.exp (2 * u)) - 3 * Real.pi) := by ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg hexp5.le (sq_nonneg _)) (by linarith)

/-- **`Φ ≥ 0` on the nonnegative half-line**, termwise. -/
theorem phi_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Phi u := by
  unfold Phi
  exact tsum_nonneg fun n => term_nonneg hu n

/-- **`PhiNonneg`, discharged.** Termwise on `u ≥ 0`; `polya_even` reflects the rest. -/
theorem phiNonneg_holds : RHClose.HankelTower.PhiNonneg := by
  intro u
  rcases le_total 0 u with h | h
  · exact phi_nonneg_of_nonneg h
  · have hneg : (0 : ℝ) ≤ -u := by linarith
    have := phi_nonneg_of_nonneg hneg
    rwa [polya_even u] at this

/-- **`hankel_posSemidef` is now unconditional.** -/
theorem hankel_posSemidef_unconditional (N : ℕ) :
    (RHClose.HankelTower.hankel N).PosSemidef :=
  RHClose.HankelTower.hankel_posSemidef phiNonneg_holds N

end

end RHClose.PhiPositivity
