-- VENDORED from intake/raw/plans_2026-11-20/alpo_links/AlpoClose.lean@3a3178102 (whole file, sealed as it is; source sha256 b66222811043bb88875a2a00d61b4d0ffe8ac99ed9dbd39acb0d69d5680bfa6b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# AlpoClose — the closing steps of the alpo.ge tree, wired to our proof path

The alpo.ge Lean tree (`NOTES.md`) proves `UpperTheory.EveryCharacter`, GRH for every Dirichlet `L`-function right of the
critical line, and closes RH from it. `EveryCharacter` here is that statement with Mathlib's objects only. From it: `ζ` has no
zero right of the line (`leaf_of_everyCharacter`, the trivial character of modulus 1), so Mathlib's `RiemannHypothesis`
(the sealed `riemann_hypothesis_of_zeta_ne_zero`), photon-free positivity at every level (the sealed `leaf_iff_photonFree`),
and the live path's open statement `widen_core_ge_three` at every `n ≥ 3` (the sealed `widen_core_iff`).
-/

namespace RH.AlpoClose

open RH.Thesis

/-- GRH for every Dirichlet `L`-function right of the critical line: `L(χ, s) ≠ 0` for `Re s > ½`, except the pole of the
trivial character at `s = 1`. On the proof path it is the input that closes the root, proved in the alpo.ge tree. -/
def EveryCharacter : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0

/-- From `EveryCharacter`, `ζ` has no zero right of the critical line: the hub's leaf, through the trivial character of
modulus 1. On the proof path it joins `EveryCharacter` to the hub's doors. -/
theorem leaf_of_everyCharacter (h : EveryCharacter) : RH.Hub.Leaf := by
  intro s hs
  by_cases h1 : s = 1
  · subst h1; exact riemannZeta_one_ne_zero
  · have := h 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at this

/-- **Door: `EveryCharacter` gives the Riemann hypothesis.** On the proof path it is the root closed from the alpo.ge tree's
top statement. -/
theorem riemannHypothesis_of_everyCharacter (h : EveryCharacter) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (leaf_of_everyCharacter h)

/-- From `EveryCharacter`, photon-free positivity at every level `x > 1`. On the proof path it is every level of the
widening step at once. -/
theorem pfLevel_of_everyCharacter (h : EveryCharacter) (x : ℝ) (hx : 1 < x) :
    RH.Thesis.Transfer.PFLevel x :=
  fun g hg hm => (RH.Hub.leaf_iff_photonFree.1 (leaf_of_everyCharacter h)) x hx g hg hm

/-- **From `EveryCharacter`, the live path's open statement `widen_core_ge_three`**, with the same hypotheses and
conclusion, at every `n ≥ 3`. On the proof path it is the case the root's `sorryAx` traces to. -/
theorem widen_core_ge_three_of_everyCharacter (h : EveryCharacter) (n : ℕ) (hn : 3 ≤ n)
    (_ : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (RH.Stitch.TransferStep.widen_core_iff (by omega)).2 (pfLevel_of_everyCharacter h _ (by linarith))

end RH.AlpoClose
