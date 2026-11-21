import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib

/-! Quick test (Tom 2026-11-21: "and can it back out a solution?"): the one hole the kernel reaches from the RH root,
`widen_core_ge_three`, stated over the same definitions, handed to Lean's automatic search (`exact?` over Mathlib and the
imported definitions, then `aesop`). A scratch file; each `sorry` marks where a search gave up. -/

open RH.Thesis

theorem hole_exact (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) (g : ℝ → ℝ)
    (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) : 0 ≤ weilForm (n : ℝ) g := by
  exact?

theorem hole_aesop (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) (g : ℝ → ℝ)
    (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) : 0 ≤ weilForm (n : ℝ) g := by
  aesop
