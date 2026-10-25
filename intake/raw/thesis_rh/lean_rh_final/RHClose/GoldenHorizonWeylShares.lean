import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# GoldenHorizonWeylShares -- the closed two-channel Weyl ratio

This lightweight file names the two positive functions already obtained from
the endpoint-kernel reflection in `GoldenHorizonMirrorBoost`:

`exp(u/2) / (2 cosh(u/2))` and `exp(-u/2) / (2 cosh(u/2))`.

It contains only their elementary real algebra so consumers of the closed
formula need not import the complete finite Born-wave construction.  The
derivation of these functions from the reflected Pólya kernel remains in
`GoldenHorizonMirrorBoost`; this file is not a second derivation of that fact.
-/

namespace RHClose.GoldenHorizonWeylShares

noncomputable section

/-- Positive half-ratio Weyl share. -/
def forwardHorizonShare (u : ℝ) : ℝ :=
  Real.exp (u / 2) / (2 * Real.cosh (u / 2))

/-- Negative half-ratio Weyl share. -/
def reflectedHorizonShare (u : ℝ) : ℝ :=
  Real.exp (-u / 2) / (2 * Real.cosh (u / 2))

theorem forwardHorizonShare_pos (u : ℝ) : 0 < forwardHorizonShare u := by
  unfold forwardHorizonShare
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

theorem reflectedHorizonShare_pos (u : ℝ) : 0 < reflectedHorizonShare u := by
  unfold reflectedHorizonShare
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

/-- The two canonical Weyl shares form a probability split for every real
rapidity. -/
theorem horizonShares_add (u : ℝ) :
    forwardHorizonShare u + reflectedHorizonShare u = 1 := by
  unfold forwardHorizonShare reflectedHorizonShare
  rw [Real.cosh_eq]
  field_simp [(Real.exp_pos (u / 2)).ne', (Real.exp_pos (-u / 2)).ne']

#print axioms forwardHorizonShare_pos
#print axioms reflectedHorizonShare_pos
#print axioms horizonShares_add

end


end RHClose.GoldenHorizonWeylShares
