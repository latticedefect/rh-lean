import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The Resolution Residues

Ledger (`proof.md`), Tom 2026-07-02: "it's the resolution of the universe and number
theory... it also likely gives you the irrational numbers φ and π as well."

The finite-resolution lattice resolves the rationals; what it cannot resolve it leaves
behind as constants — the residues:

- **φ** — the ratio residue: fixed point of the pentagon–lattice misfit (x² = x + 1),
  the most slowly resolving number (continued fraction all 1's). `goldenRatio_irrational`.
- **π** — the angle residue: the closure budget of triangle counting, touched exactly
  only through the golden door: **π = 5·arccos(φ/2)** (the January identity, script 62,
  36 digits — here a theorem). `pi_eq_five_arccos_half_goldenRatio`, `pi_irrational`.
- the tetrahedral angle — never resolving at any depth: `StabilityPillars.
  arccos_third_div_pi_irrational` (Niven, kernel-checked, sibling module).
- **½** — the one place resolution balances exactly: `BackwardChain.comb_weight_eq_iff`
  (sibling module).

Statements are meaning-fixed by the ledger; proofs may be filled, statements not altered.
-/

namespace ClassicalRH.Confluence.ResolutionResidues

open Real

/-- **The ratio residue is irrational.** φ = (1+√5)/2 never resolves: the misfit's fixed
    point is not a ratio of integers. -/
theorem goldenRatio_irrational : Irrational goldenRatio :=
  Real.goldenRatio_irrational

/-- **The pentagon carries the golden ratio:** 2·cos(π/5) = φ — the phase of the
    locally-preferred structure IS the ratio residue. -/
theorem two_cos_pi_div_five_eq_goldenRatio :
    2 * Real.cos (Real.pi / 5) = goldenRatio := by
  rw [Real.cos_pi_div_five, goldenRatio]; ring

/-- **The angle residue through the golden door: π = 5·arccos(φ/2).** The circle constant
    is the five-fold closure of the golden angle — the January identity (script 62),
    as a theorem. -/
theorem pi_eq_five_arccos_half_goldenRatio :
    Real.pi = 5 * Real.arccos (goldenRatio / 2) := by
  have hxy : goldenRatio / 2 = Real.cos (Real.pi / 5) := by
    rw [← two_cos_pi_div_five_eq_goldenRatio]; ring
  rw [Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) hxy]
  ring

/-- **The angle residue is irrational** (Lambert 1761; in Mathlib). The closure budget
    never terminates. -/
theorem pi_irrational : Irrational Real.pi :=
  irrational_pi

end ClassicalRH.Confluence.ResolutionResidues
