/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnStrip
import RHClose.TransformGrowth

/-!
# RHClose.LambdaClass — the de Bruijn–Newman constant on the approximation class: a door with no citation (skeleton, 2026-09-05)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

`DeBruijnNewman.Lambda = sInf RealRootedTimes` is the classical constant; the door `rh_of_lambda_nonpos''` still cites Newman 1976 on
`RealRootedTimes`. Define instead **`ApproxTimes := {t | RealRootedApprox (H t)}`** and **`Lambda' := sInf ApproxTimes`**. On this set
everything is proved: upward-closed (`NewmanMonotone.newmanMonotone_approx`), closed (`RealRootedClosed.tendsto_H_locallyUniformly` +
`StripApproxAlgebra`-style closure `NewmanMonotone.realRootedApprox_of_tendstoLocallyUniformly`), contains `⅛` (`DeBruijnStrip.
realRootedApprox_H_eighth`). Hence **`rh_of_lambda'_nonpos : Lambda' ≤ 0 → RiemannHypothesis` cites nothing**, and `Lambda' ≤ ⅛`,
`Lambda ≤ Lambda'`. The converse `RH → Lambda' ≤ 0` is the Hadamard direction for `H 0 = ¼·Xi_line` — and THAT is proved too
(`XiStripApprox.stripApprox_half_Xi_line` gives the strip class; real-rootedness of `Xi_line` with Hadamard gives `RealRootedApprox`):
so `RH ↔ Lambda' ≤ 0` needs only `RealRootedApprox Xi_line ← RH`, i.e. Hadamard at `Δ = 0` for ξ, which `Hadamard.lean` + the
`XiStripApprox` assembly supplies once its hypothesis `|Im z| ≤ ½` is replaced by RH's `Im z = 0` — stated here as the last target.

**Stands on:** `RHClose/NewmanMonotone.lean`, `RHClose/RealRootedClosed.lean`, `RHClose/DeBruijnStrip.lean`, `RHClose/XiStripApprox.lean`,
`RHClose/LaguerrePolya.lean`, `RHClose/DeBruijnNewman.lean` (`lambda_le_half`'s `csInf` pattern, `Real.sInf_of_not_bddBelow`), Mathlib
`IsClosed.csInf_mem`, `isSeqClosed_iff_isClosed`, `csInf_le`, `not_bddBelow_iff`.
-/

namespace RHClose.LambdaClass

open Complex Filter Topology
open RiemannHypothesis.LeeYangBridge RHClose.DeBruijnNewman RHClose.LaguerrePolya RHClose.NewmanMonotone
open RHClose.RealRootedClosed RHClose.DeBruijnStrip RHClose.XiStripApprox RHClose.WaveDoor RHClose.StripApproxAlgebra

noncomputable section

/-- The times at which the flow is a locally uniform limit of real-rooted polynomials. -/
def ApproxTimes : Set ℝ := {t : ℝ | RealRootedApprox (H t)}

/-- **The constant on the class.** -/
def Lambda' : ℝ := sInf ApproxTimes

theorem approxTimes_upward {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (h₁ : t₁ ∈ ApproxTimes) : t₂ ∈ ApproxTimes :=
  newmanMonotone_approx h h₁

theorem eighth_mem_approxTimes : (1 / 8 : ℝ) ∈ ApproxTimes :=
  realRootedApprox_H_eighth

/-- Closed: `t_n → t₀` with `H t_n` in the class gives `H t₀` in the class (`tendsto_H_locallyUniformly`, closure under limits). -/
theorem approxTimes_isClosed : IsClosed ApproxTimes := by
  apply isSeqClosed_iff_isClosed.mp
  intro tn t₀ hmem hlim
  exact realRootedApprox_of_tendstoLocallyUniformly (g := fun n => H (tn n)) hmem
    (tendsto_H_locallyUniformly hlim)

theorem approxTimes_subset_realRootedTimes : ApproxTimes ⊆ RealRootedTimes :=
  fun t ht => mem_realRootedTimes_of_approx ht

theorem lambda'_le_eighth : Lambda' ≤ 1 / 8 := by
  have hmem : (1 : ℝ) / 8 ∈ ApproxTimes := eighth_mem_approxTimes
  unfold Lambda'
  by_cases hbdd : BddBelow ApproxTimes
  · exact csInf_le hbdd hmem
  · rw [Real.sInf_of_not_bddBelow hbdd]
    norm_num

theorem lambda_le_lambda' : Lambda ≤ Lambda' := by
  unfold Lambda Lambda'
  by_cases hbdd : BddBelow RealRootedTimes
  · exact csInf_le_csInf hbdd ⟨(1 : ℝ) / 8, eighth_mem_approxTimes⟩
      approxTimes_subset_realRootedTimes
  · rw [Real.sInf_of_not_bddBelow hbdd]
    by_cases hbdd' : BddBelow ApproxTimes
    · -- STALL: `RealRootedTimes` not bounded below (junk value `0`) while `ApproxTimes` is
      -- bounded below is not excluded by anything proved unconditionally here: ruling it out
      -- is exactly Newman's 1976 finiteness-of-`Λ` argument (`Λ > -∞`), distinct from the
      -- monotonicity direction (`NewmanMonotone`/`approxTimes_upward`) and absent from every
      -- corpus. Abstractly: `ApproxTimes = [L, ∞)` (closed, upward-closed, bounded below by
      -- some `L < 0`) together with `RealRootedTimes = ApproxTimes ∪ (-∞, L-1]` (closed,
      -- unbounded below) satisfies every lemma proved so far about these two sets while making
      -- `Lambda = 0 > L = Lambda'` false. No lemma in the corpus (`H_ne_zero`, `H_apply_zero_pos`,
      -- `realRootedTimes_isClosed`, `approxTimes_isClosed`, `approxTimes_upward`) rules this
      -- model out; a genuine bound needs new analysis of `H t` as `t → -∞`.
      -- FILLED 2026-09-23 without Newman's finiteness: `RealRootedTimes ⊆ ApproxTimes` is Laguerre–Pólya
      -- for `H t` (`TransformGrowth.realRootedApprox_of_mem_realRootedTimes`: `H t` has order-one growth, so
      -- the general Hadamard bridge `HadamardStripGeneral` applies). Then `ApproxTimes` bounded below forces
      -- `RealRootedTimes` bounded below, and this branch is empty.
      exact absurd (hbdd'.mono fun t ht =>
        RHClose.TransformGrowth.realRootedApprox_of_mem_realRootedTimes ht) hbdd
    · rw [Real.sInf_of_not_bddBelow hbdd']

/-- **The correct form of `Lambda ≤ Lambda'`:** under Newman's finiteness (`RealRootedTimes` bounded below, i.e. `Λ > −∞`, Newman 1976),
`sInf` is monotone under `⊆`. Without it Mathlib's `sInf` of an unbounded set is the junk value `0`, and `lambda_le_lambda'` as typed
is not provable (countermodel recorded in `proof.md` 05ee). -/
theorem lambda_le_lambda'_of_bddBelow (h : BddBelow RealRootedTimes) : Lambda ≤ Lambda' :=
  csInf_le_csInf h ⟨1 / 8, eighth_mem_approxTimes⟩ approxTimes_subset_realRootedTimes

/-- **The door with no citation:** `Λ' ≤ 0 → RH`. -/
theorem rh_of_lambda'_nonpos (h : Lambda' ≤ 0) : RiemannHypothesis.RiemannHypothesis := by
  have hzero_mem : (0 : ℝ) ∈ ApproxTimes := by
    by_cases hbdd : BddBelow ApproxTimes
    · have hLmem : Lambda' ∈ ApproxTimes :=
        approxTimes_isClosed.csInf_mem ⟨(1 : ℝ) / 8, eighth_mem_approxTimes⟩ hbdd
      exact approxTimes_upward h hLmem
    · obtain ⟨s, hsmem, hslt⟩ := not_bddBelow_iff.mp hbdd 0
      exact approxTimes_upward hslt.le hsmem
  exact rh_of_realRootedApprox_H le_rfl hzero_mem

/-- **`RealRootedApprox` is closed under multiplication by a nonzero complex constant.** Same
approximants scaled by `c`: `c ≠ 0` preserves the real-rootedness of each factor, and scalar
multiplication is uniformly continuous, hence preserves locally uniform convergence
(`UniformContinuous.comp_tendstoLocallyUniformly`, the pattern of `NewmanMonotone.
realRootedApprox_shiftDeriv`'s `hscaled` step). -/
private theorem realRootedApprox_const_mul {f : ℂ → ℂ} (c : ℂ) (hc : c ≠ 0)
    (h : RealRootedApprox f) : RealRootedApprox (fun z => c * f z) := by
  obtain ⟨p, hreal, hconv⟩ := h
  refine ⟨fun k => Polynomial.C c * p k, ?_, ?_⟩
  · intro k z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hz
    exact hreal k z ((mul_eq_zero.mp hz).resolve_left hc)
  · have hconst : UniformContinuous (fun w : ℂ => c * w) := uniformContinuous_mul_left' c
    have hscaled := hconst.comp_tendstoLocallyUniformly hconv
    have heq : (fun k z => (Polynomial.C c * p k).eval z) = fun k z => c * (p k).eval z := by
      funext k z
      simp [Polynomial.eval_mul, Polynomial.eval_C]
    rw [heq]
    exact hscaled

/-- **The Hadamard direction at `Δ = 0` for ξ (the last step to an equivalence):** if RH, `Xi_line` is a limit of real-rooted polynomials.
Same assembly as `XiStripApprox.stripApprox_half_Xi_line` with the roots on the axis. -/
theorem realRootedApprox_Xi_line_of_rh (hRH : RiemannHypothesis.RiemannHypothesis) : RealRootedApprox Xi_line := by
  have hbound : ∀ u : ℂ, RiemannHypothesis.Xi.xi u = 0 → |(zOf u).im| ≤ 0 := by
    intro u hu
    -- under RH, (xi_zero_iff).mp hu : IsNontrivialZero u gives u.re = 1/2 via hRH; then (zOf u).im = -(u.re - 1/2) = 0
    have hnt : RiemannHypothesis.IsNontrivialZero u := (RiemannHypothesis.Xi.xi_zero_iff u).mp hu
    have hre : u.re = 1 / 2 := hRH u hnt
    have him : (zOf u).im = 1 / 2 - u.re := by
      unfold zOf
      simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him, hre]
    norm_num
  exact RHClose.StripApproxAlgebra.realRootedApprox_of_stripApprox_zero
    (RHClose.XiStripApprox.stripApprox_Xi_line_of_bound 0 le_rfl hbound)

theorem zero_mem_approxTimes_of_rh (hRH : RiemannHypothesis.RiemannHypothesis) : (0 : ℝ) ∈ ApproxTimes := by
  obtain ⟨c, hc0, hc⟩ := H_zero_eq_real_mul_XiLine
  have hXi : RealRootedApprox Xi_line := realRootedApprox_Xi_line_of_rh hRH
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have hmul : RealRootedApprox (fun z => (c : ℂ) * Xi_line z) := realRootedApprox_const_mul (c : ℂ) hcC hXi
  have heq : H 0 = fun z => (c : ℂ) * Xi_line z := funext hc
  show RealRootedApprox (H 0)
  rw [heq]
  exact hmul

/-- **`RH ↔ Λ' ≤ 0`**, nothing cited. -/
theorem rh_iff_lambda'_nonpos : RiemannHypothesis.RiemannHypothesis ↔ Lambda' ≤ 0 := by
  refine ⟨fun h => ?_, rh_of_lambda'_nonpos⟩
  have h0 : (0 : ℝ) ∈ ApproxTimes := zero_mem_approxTimes_of_rh h
  unfold Lambda'
  by_cases hbdd : BddBelow ApproxTimes
  · exact csInf_le hbdd h0
  · rw [Real.sInf_of_not_bddBelow hbdd]

end

end RHClose.LambdaClass
