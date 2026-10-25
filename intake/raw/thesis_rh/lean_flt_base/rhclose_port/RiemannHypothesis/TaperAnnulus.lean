import RiemannHypothesis.TaperWindow

/-!
# The taper's derivatives vanish outside the annulus

**Item (ii) of the H3e "TAPER CAMPAIGN" closing plan** (`AnnihilatorAssembly.lean`, the
"H3e UPDATE" docstring block above the file's one remaining `sorry`): the annulus-vanishing
half of the Leibniz-expansion bookkeeping for `iteratedDeriv (2k) taperWindow`. `taper L`'s
derivatives of order `≥ 1` vanish identically OUTSIDE the annulus `L/2 − taperδ ≤ |w| ≤ L/2`
— on the inner flat core (`taper ≡ 1`) and on the outer dead zone (`taper ≡ 0`) alike — since
`taper` is CONSTANT on each of those two open regions. This is proved the SAME way as
`TaperWindow.smoothTransition_iteratedDeriv_bounded`'s own vanishing-outside-`[0,1]` step
(`Set.EqOn.iteratedDeriv_of_isOpen` + `iteratedDeriv_const`), transported to `taper` directly
via `taper_eq_one`/`taper_support` rather than through the affine reparametrization of
`Real.smoothTransition` itself (no need to re-derive the chain rule: `taper`'s OWN eq-one/
support facts already hand us `Set.EqOn` statements on the two relevant open sets).

## Rebuild-rule audit

Searched the corpus (`SpherePacking/`) for an existing cutoff/bump-derivative-vanishing
lemma before writing this: `annulus` (no hits), `iteratedDeriv` (hits only in
`ModularForms/*`, `Dim24/MagicFunction/**` — theta/Schwartz-decay contexts, no cutoff-support
argument), `ContDiffBump`/`bump function`/`partition of unity`/`cutoff function` (hits:
`SpherePacking/Dim24/MagicFunction/MkRadial.lean`, `SpherePacking/ForMathlib/RadialSchwartz/
Cutoff.lean`). Read `RadialSchwartz/Cutoff.lean` WHOLE: its `cutoff := Real.smoothTransition
(2r+1)` carries `cutoff_eq_zero_of_le`/`cutoff_eq_one_of_nonneg`/`cutoff_contDiff`, i.e. the
SAME qualitative interface as `TaperWindow.taper`, but NO `iteratedDeriv`-vanishing or
derivative-bound lemma at any order — the corpus never needed one (it only uses `cutoff` to
patch smoothness across a single junction, at order `0`). No corpus file was found carrying an
analogous "derivatives vanish outside a two-sided cutoff region" construction. Confirms
`TaperWindow.lean`'s own audit (no corpus alternative to `Real.smoothTransition`-based tapers).
Mathlib: `Set.EqOn.iteratedDeriv_of_isOpen` (`Mathlib/Analysis/Calculus/IteratedDeriv/
Lemmas.lean:422`) and `iteratedDeriv_const` (`Mathlib/Analysis/Calculus/IteratedDeriv/
Defs.lean:350`, `= if n = 0 then c else 0`) are the exact two facts this file composes — the
same pair `TaperWindow.smoothTransition_iteratedDeriv_bounded` already uses one level down (on
`Real.smoothTransition` itself rather than on `taper`). The reduction this file stands on is
`TaperWindow.taper_eq_one`/`TaperWindow.taper_support` (both already sorry-free) plus these two
Mathlib lemmas — no new axioms, no `Real.smoothTransition`-level API needed a second time.
-/

namespace RiemannHypothesis

open Real

/-- **Inner vanishing**: on the OPEN flat core `|w| < L/2 − δ` (strict, so
`Set.EqOn.iteratedDeriv_of_isOpen` applies — `taper_eq_one` itself only needs the non-strict
`≤`, so the strict hypothesis here is consumed via `le_of_lt`), every derivative of `taper L` of
order `n ≥ 1` vanishes: `taper L` is constant (`≡ 1`) on this open set. -/
theorem taper_iteratedDeriv_eq_zero_of_lt (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : |w| < L / 2 - taperδ) : iteratedDeriv n (taper L) w = 0 := by
  have hopen : IsOpen {x : ℝ | |x| < L / 2 - taperδ} := isOpen_Iio.preimage continuous_abs
  have heq : Set.EqOn (taper L) (fun _ => (1 : ℝ)) {x : ℝ | |x| < L / 2 - taperδ} :=
    fun x hx => taper_eq_one L x (le_of_lt hx)
  have hderiv := heq.iteratedDeriv_of_isOpen hopen n
  rw [hderiv h, iteratedDeriv_const]
  simp [Nat.one_le_iff_ne_zero.mp hn]

/-- **Outer vanishing**: on the OPEN dead zone `L/2 < |w|`, every derivative of `taper L` of
order `n ≥ 1` vanishes: `taper L` is constant (`≡ 0`) on this open set. -/
theorem taper_iteratedDeriv_eq_zero_of_gt (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : L / 2 < |w|) : iteratedDeriv n (taper L) w = 0 := by
  have hopen : IsOpen {x : ℝ | L / 2 < |x|} := isOpen_Ioi.preimage continuous_abs
  have heq : Set.EqOn (taper L) (fun _ => (0 : ℝ)) {x : ℝ | L / 2 < |x|} :=
    fun x hx => taper_support L x hx
  have hderiv := heq.iteratedDeriv_of_isOpen hopen n
  rw [hderiv h, iteratedDeriv_const]
  simp [Nat.one_le_iff_ne_zero.mp hn]

/-- **Combined statement**: every derivative of `taper L` of order `n ≥ 1` vanishes outside the
annulus `L/2 − δ ≤ |w| ≤ L/2` — i.e. `taper`'s derivatives are supported IN the annulus, exactly
the fact `AnnihilatorAssembly.lean`'s item (ii) needs to restrict the Leibniz expansion of
`iteratedDeriv (2k) taperWindow`'s cutoff-differentiated terms to that annulus. -/
theorem taper_iteratedDeriv_eq_zero_of_not_mem_annulus (L w : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (h : ¬ (L / 2 - taperδ ≤ |w| ∧ |w| ≤ L / 2)) : iteratedDeriv n (taper L) w = 0 := by
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact taper_iteratedDeriv_eq_zero_of_lt L w n hn h
  · exact taper_iteratedDeriv_eq_zero_of_gt L w n hn h

end RiemannHypothesis
