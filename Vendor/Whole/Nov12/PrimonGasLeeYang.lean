-- VENDORED from intake/raw/plans_2026-11-12/p2_theta/PrimonGasLeeYang.lean@e1886351 (whole file, sealed as it is; source sha256 24c98d60124619f3b7fc3d9bbfdca7e2c166b99234f649100db2cad7cbd331f4): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Definitions.Def_RH_Thesis_Zeros

/-!
# `PrimonGasLeeYang` — the finite fermionic primon gas is Lee–Yang on `Re s = 0`

2026-09-03. `ζ(2s)/ζ(s) = ∏_p (1 + p^{-s})^{-1}` is the fermionic primon gas (Liouville sign =
fermion parity; thesis Ch4 §4.6.5, §4.7.1). At every finite set of primes its partition function
`∏_{p ≤ x} (1 + p^{-s})` is a finite product of single-fermion factors, and each factor vanishes
exactly on the line `Re s = 0` (at `s = iπ(2m+1)/log p`). So the finite gas has ALL its zeros on
`Re s = 0` — the fermionic twin of the theta chain's zeros on `Re w = ½` (`ThetaLeeYang`).
The Riemann Hypothesis is the statement that the infinite gas has its zeros on `Re s = ½`: the
line moves by one half in the thermodynamic limit (`lineShift_iff_rh` below).

Rebuild rule (searched: `primon`, `Euler product zero`, `cpow.*eq_neg_one`, `Lee.Yang` in the
corpus and Mathlib — Mathlib has `riemannZeta_eulerProduct_tprod` for the product itself, nothing
on the zeros of its partial products). Every proof below is elementary.
-/

namespace RH.Thesis.PrimonGasLeeYang

open Complex

/-- A single fermion factor at the prime (or any real base) `p > 1` vanishes only on `Re s = 0`. -/
theorem factor_zero_re {p : ℝ} (hp : 1 < p) {s : ℂ} (h : 1 + (p : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have hpos : 0 < p := lt_trans zero_lt_one hp
  have h1 : (p : ℂ) ^ (-s) = -1 := by linear_combination h
  have hn : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [h1]; simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos] at hn
  have hlog : (-s).re * Real.log p = 0 := by
    have := congrArg Real.log hn
    rwa [Real.log_rpow hpos, Real.log_one] at this
  have hlp : Real.log p ≠ 0 := ne_of_gt (Real.log_pos hp)
  have : (-s).re = 0 := by
    rcases mul_eq_zero.mp hlog with h0 | h0
    · exact h0
    · exact absurd h0 hlp
  simpa using this

/-- The finite fermionic primon gas `∏_{p ∈ S} (1 + p^{-s})` over any finite set of bases `> 1`
vanishes only on `Re s = 0`: every Lee–Yang zero of the finite gas lies on the line. -/
theorem finite_gas_zero_re {S : Finset ℝ} (hS : ∀ p ∈ S, 1 < p) {s : ℂ}
    (h : ∏ p ∈ S, (1 + (p : ℂ) ^ (-s)) = 0) : s.re = 0 := by
  obtain ⟨p, hpS, hp0⟩ := Finset.prod_eq_zero_iff.mp h
  exact factor_zero_re (hS p hpS) hp0

/-- The zeros are really there: at `s = iπ(2m+1)/log p` the factor `1 + p^{-s}` vanishes. -/
theorem factor_zero_at {p : ℝ} (hp : 1 < p) (m : ℤ) :
    1 + (p : ℂ) ^ (-((I * Real.pi * (2 * m + 1)) / (Real.log p : ℂ))) = 0 := by
  have hpos : 0 < p := lt_trans zero_lt_one hp
  have hlp : (Real.log p : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.log_pos hp)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  rw [Complex.cpow_def_of_ne_zero hp0]
  have hlogp : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_log hpos.le]
  rw [hlogp]
  have : (Real.log p : ℂ) * -((I * Real.pi * (2 * m + 1)) / (Real.log p : ℂ))
      = -(I * Real.pi * (2 * m + 1)) := by
    field_simp
  rw [this]
  have hexp : Complex.exp (-(I * Real.pi * (2 * m + 1))) = -1 := by
    have hsplit : -(I * Real.pi * (2 * m + 1))
        = ((-m - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi * I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  rw [hexp]; ring

/-- The line shift: the zeros of the infinite gas lie on `Re s = ½`. This is the Riemann
Hypothesis, by definition of the zero set. -/
def LineShift : Prop := ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

theorem lineShift_iff_rh : LineShift ↔ RiemannHypothesis := Iff.rfl

end RH.Thesis.PrimonGasLeeYang
