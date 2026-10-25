/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.GroundEnergyFloor

/-!
# `RHClose.CombTelescope` — the telescoped pointwise bound applied to the DISCARDED comb term

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## The search actually run for this file (terms shown)

`grep -rn "autocorr" RiemannHypothesis RHClose ClassicalRH PrimeNumberTheoremAnd` (49
declarations, each classified): the pointwise engine is `GroundEnergyFloor.mass_sub_autocorr_ge`;
the trivial bound `A_g(u) ≤ ‖g‖²` already exists TWICE — `LevyEnergy.sq_sub_autocorr_nonneg`
(one-sided, used here) and `CombCeiling.abs_autocorr_le` (two-sided Cauchy–Schwarz) — so
`autocorr_le_mass` below is a three-line restatement, not a rebuild. `grep -rn
"primeComb|combMass|combEnergy|tooth" ...` (70 declarations): the tree splits the comb by
`log n ≥ log x / 2` (`SupportOverlapBound.tailPrimeComb`) and by prime-power support
(`PinningLemma`), but NOT at `x^{1/k}` — confirmed new. `grep -rn "CombTelescope"` → 0 hits.
Corpus sweep of `SpherePacking/` under mathematical names `autocorrelation`, `autocorr`,
`telescop`, `jump`, `translation invarian`, `Lipschitz.*integral`, `modulus of continuity`:
only `telescop` returns hits (`ModularForms/Cauchylems.lean`, `ModularForms/E2/{Basic,
Transform}.lean` — Eisenstein-series rearrangement, unrelated). `PrimeNumberTheoremAnd`
carries `vonMangoldt_cheby` (Chebyshev) but no `Λ(n)n^{−1/2}` partial-sum estimate, so the
comparison below is stated in terms of `combMass` itself and never assumes its asymptotic.

The reductions this file STANDS ON, none reproved:

* `RHClose/GroundEnergyFloor.lean` — `mass_sub_autocorr_ge` (THE engine: `‖g‖²/k² ≤ ‖g‖² −
  A_g(u)` whenever `k·u > log x`), `levyTerm_zero_ge_shift`, and the `le_csInf` proof shape of
  `groundEnergy_ge_shiftFloor`, reused verbatim.
* `RiemannHypothesis/LevyEnergy.lean` — `combEnergy`, `combMass`, `levyTerm`, `levyEnergy`,
  `levyTerm_nonneg`, `sq_sub_autocorr_nonneg`.
* `RiemannHypothesis/GroundState.lean` — `kappa = 2S_x − k(0)`, `energy`,
  `weilForm_eq_energy_sub`.
* `RiemannHypothesis/KappaNoncollapsing.lean` — `mass`, `rayleighSet`, `groundEnergy`,
  `rayleighSet_nonempty`, `mass_nonneg`.
* `RHClose/SupportOverlapBound.lean` — `two_abs_autocorr_le_mass_of_halfWidth`,
  `tailPrimeWeight` (the honest comparison in Part 5).
* `RHClose/LevyFloor.lean` — `summable_levyTerm`.
* Mathlib — `Finset.sum_sdiff`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Nat.lt_floor_add_one`.

## The mechanism, in one line

Both floors the tree carried before this file discard the prime comb entirely, using only
`combEnergy ≥ 0`. But the comb is evaluated at the points `u = log n`, and
`mass_sub_autocorr_ge` controls exactly those points. Splitting `Σ_{n ≤ x}` at `y = x^{1/k}`:
every tooth with `n > y` has `k·log n > log x`, so `A_g(log n) ≤ ‖g‖²(1 − 1/k²)`
(`autocorr_le_of_gt`), while the rest obey the trivial `A_g ≤ ‖g‖²`. Hence

`primeComb x g ≤ ‖g‖²·(S_x − (S_x − S_y)/k²)`  (`primeComb_le_split`),

and since `C_x(g) = 2S_x‖g‖² − 2·primeComb x g` (`combEnergy_eq`),

`C_x(g) ≥ 2‖g‖²(S_x − S_y)/k²`  (`combEnergy_ge_telescope`) —

a POSITIVE floor under the comb energy, where the tree had only `C_x ≥ 0`. Feeding it through
`GroundEnergyFloor`'s route gives `groundEnergy_ge_combTelescopeFloor`.

## HOW MUCH IS RECOVERED — the honest answer, which is the point of the file

`S_x − S_y ≤ S_x` and the recovered term carries `1/k²`, so the recovery is at most
`2S_x/k²`, maximised at `k = 2` at **one quarter** of the discarded `2S_x`
(`recovered_le_quarter`). Consequently

`combTelescopeFloor x k ≤ 1 + k(0) − (3/2)·S_x`  (`combTelescopeFloor_le`),

so the floor still falls like `−(3/2)S_x ~ −3√x` instead of `−2S_x ~ −4√x`: the ORDER is
unchanged and the floor is still negative at every width (`combTelescopeFloor_neg`, with the
uncertified digamma value `k(0) ≤ −2` carried as a NAMED hypothesis, exactly as in
`GroundEnergyFloor.logSquareFloor_neg`; note it is an UPPER bound on `k(0)`, the direction that
makes the conclusion negative — it cannot manufacture a positive result).

**And the tree already had something better.** `SupportOverlapBound`'s half-mass bound gives
`A_g(log n) ≤ ‖g‖²/2` for every tooth with `n ≥ √x` — i.e. it recovers `1/2`, not `1/4`, on
precisely the range that carries almost all of the comb mass. Part 5 proves both statements and
the comparison `telescope_two_le_halfMass`: the telescope at its best `k` is at most HALF of
what the existing bound already yields. The telescope's only genuinely new range is
`x^{1/k} < n < √x`, which carries mass `O(x^{1/4})` against the total `O(x^{1/2})`. That bound
was PROVED in the base and never used; Part 6 turns it into the floor it always implied
(`groundEnergy_ge_halfMassFloor`).

**The direction of that comparison is settled by the kernel, not assumed.** `SupportOverlapBound`
was taken as a pointer to an existing unused theorem only; which of the two bounds dominates was
left to Lean. What Lean gives, with the scopes kept distinct:

* `combTelescopeFloor_le_halfMassFloor` — at `k = 2`, the telescope's own optimum, the half-mass
  floor dominates UNCONDITIONALLY.
* `combTelescopeFloor_le_halfMassFloor_of_root_small` — for every `k ≥ 2` the same holds under the
  named hypothesis `2S_{x^{1/2}} ≤ S_x`. That is an arithmetic fact about `Λ(n)n^{−1/2}`, not a
  kernel fact of this tree, so it is carried named. It is NOT proved here, and the uniform-in-`k`
  domination is therefore conditional; only the `k = 2` statement is unconditional.

## THE OBSTRUCTION — where this stops, and why it is not the comb

Part 6 proves the thing that actually settles the route. Write the floor of this family as
`A_k + R − κ(x)` with `A_k = 4exp(−log x/2k)/k²` the archimedean budget and `R` the recovered
part of the comb. Two facts:

* `pointwise_recovery_le` — ANY `R` obtained from pointwise bounds `A_g(log n) ≤ c_n‖g‖²` with
  `c_n ≥ 0` satisfies `R ≤ 2S_x`, the whole comb term. Full recovery is `c ≡ 0`.
* `archBudget_lt_four` — `A_k < 4` for EVERY `k ≥ 1` and every `x > 1` (the `exp` is `< 1` and
  `k² ≥ 1`). The budget is bounded by an absolute constant, not by anything growing.

Since `κ(x) = 2S_x − k(0)`, at full recovery the `2S_x` CANCELS EXACTLY and the floor is
`A_k + k(0)` — a CONSTANT, with no `x` in it. So `fullRecoveryFloor_neg`: even total recovery
of the prime comb leaves the floor negative, because `A_k < 4` while `−k(0) ≈ 5.3722`. The
residual deficit is `≈ 1.34`, and it does not shrink with `x` or with `k`.

**This relocates the obstruction.** `LevyFloor.comb_discarding_cap` blames a term growing like
`−2S_x ~ −4√x`; that diagnosis is correct for comb-discarding bounds but it is not where the
route dies. Recovering the comb — completely, not just the quarter the telescope gets — removes
the entire `√x` deficit and still fails, by a constant `−k(0) − A_k`. The binding constraint is
the archimedean side: this route can produce at most `4` per unit mass against a digamma
constant of `5.3722`. Closing the gap needs either an archimedean floor above `−k(0)`, or
pointwise bounds with genuinely NEGATIVE `c_n` (i.e. `A_g(log n) ≤ 0` on a positive share of the
teeth) — cancellation, which no Cauchy–Schwarz-type estimate supplies.

## The numbers, at `x = e^{16}` (comb mass by direct sieve over all `n ≤ 8 886 110`)

`S_x = 5959.3400`, `S_{x^{1/2}} = 106.7738`, `S_{x^{1/3}} = 26.1663`, `k(0) = −5.372183`,
`κ(x) = 11924.0521`, best `A_k = 0.033834` at `k = 4`. The deficit to be covered is `κ(x)`:

| bound | recovered `R` | floor |
|---|---|---|
| discard the comb (`GroundEnergyFloor`) | `0` | `−11924.02` |
| telescope, `k = 3` | `1318.48` | `−10605.54` |
| telescope, `k = 2` (its best) | `2926.28` | `−8997.74` |
| half-mass (`SupportOverlapBound`, Part 6) | `5852.57` | `−6071.45` |
| FULL comb recovery (unreachable) | `11918.68` | `−5.3383` |

The last row is `A_k + k(0)` and is independent of `x`: at `x = e^{40}` the first four rows all
scale by `~ e^{12}` while the last stays `−5.34`. These five numbers are arithmetic on
`Λ(n)n^{−1/2}` and the digamma value, NOT kernel facts; the kernel carries the sign claims
(`combTelescopeFloor_neg`, `halfMassFloor_neg`, `fullRecoveryFloor_neg`) with `k(0)`'s bound as
a named hypothesis in the safe direction.

**Conclusion, stated plainly.** Applying the pointwise bound to the discarded comb term is a
real improvement over discarding it — the telescope recovers at most `1/4` of the comb, the
half-mass bound already in the base recovers `1/2` — it is unconditional, and it does not come
close to changing the sign. `LevyFloor.comb_discarding_cap` is not evaded, it is weakened by a
constant factor, and Part 6 shows that even evading it COMPLETELY would not change the sign. No
`StabilityHypothesis`, `SharpGap`, `PolyaGap` or RH is used anywhere in this file, transiently
or otherwise.
-/

namespace RHClose.CombTelescope

open RiemannHypothesis RiemannHypothesis.LevyEnergy RiemannHypothesis.KappaNoncollapsing
open MeasureTheory
open scoped ArithmeticFunction

noncomputable section

/-! ## Part 0 — the split point `x^{1/k}` and the comb mass -/

/-- The split point `x^{1/k}`, written as `exp(log x / k)`. -/
def splitPoint (x : ℝ) (k : ℕ) : ℝ := Real.exp (Real.log x / (k : ℝ))

theorem log_splitPoint (x : ℝ) (k : ℕ) :
    Real.log (splitPoint x k) = Real.log x / (k : ℝ) := by
  rw [splitPoint, Real.log_exp]

theorem one_lt_splitPoint {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) : 1 < splitPoint x k := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < Real.log x / (k : ℝ) := by positivity
  have hle := Real.add_one_le_exp (Real.log x / (k : ℝ))
  rw [splitPoint]
  linarith

theorem splitPoint_le {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) : splitPoint x k ≤ x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hk1 : 1 ≤ k := hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hdiv : Real.log x / (k : ℝ) ≤ Real.log x := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (k : ℝ))]
    nlinarith
  calc splitPoint x k = Real.exp (Real.log x / (k : ℝ)) := rfl
    _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hdiv
    _ = x := Real.exp_log (by linarith)

theorem combMass_nonneg (x : ℝ) : 0 ≤ combMass x := by
  unfold combMass
  exact Finset.sum_nonneg fun n _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- Monotonicity of the comb mass: more teeth, more mass. -/
theorem combMass_le_of_le {y x : ℝ} (h : y ≤ x) : combMass y ≤ combMass x := by
  unfold combMass
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)) ?_
  intro i _ _
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-! ## Part 1 — the pointwise bound at a single shift -/

/-- The trivial pointwise bound `A_g(u) ≤ ‖g‖²` (a restatement of
`LevyEnergy.sq_sub_autocorr_nonneg`; `CombCeiling.abs_autocorr_le` is the two-sided form). -/
theorem autocorr_le_mass {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    autocorr g u ≤ mass g := by
  have h := sq_sub_autocorr_nonneg x hx g hg u
  have hm : mass g = ∫ w, g w ^ 2 := rfl
  rw [hm]
  linarith

/-- **Step 1: the pointwise form of `mass_sub_autocorr_ge`.** For every `k ≥ 1` and every shift
`u` with `k·u > log x`, the autocorrelation is bounded AWAY from the mass by a definite factor:
`A_g(u) ≤ ‖g‖²(1 − 1/k²)`. Pure algebra from `GroundEnergyFloor.mass_sub_autocorr_ge`. -/
theorem autocorr_le_of_gt {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {u : ℝ} {k : ℕ} (hk : 0 < k) (hku : Real.log x < (k : ℝ) * u) :
    autocorr g u ≤ mass g * (1 - 1 / (k : ℝ) ^ 2) := by
  have h := GroundEnergyFloor.mass_sub_autocorr_ge hx hg hk hku
  rw [mul_sub, mul_one, mul_one_div]
  linarith

/-! ## Part 2 — the comb, split at `x^{1/k}` -/

/-- **Step 2: the comb split at `x^{1/k}`.** Teeth with `n > x^{1/k}` obey the telescoped bound
(their `log n` clears `log x / k`); the remaining teeth obey the trivial one. -/
theorem primeComb_le_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {k : ℕ} (hk : 0 < k) :
    primeComb x g
      ≤ mass g * (combMass x - (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2) := by
  classical
  have hy1 : 1 < splitPoint x k := one_lt_splitPoint hx hk
  have hy0 : (0 : ℝ) < splitPoint x k := by linarith
  have hyx : splitPoint x k ≤ x := splitPoint_le hx hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hmass : 0 ≤ mass g := mass_nonneg g
  have hsub : Finset.Icc 1 ⌊splitPoint x k⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hyx)
  have hwnn : ∀ n : ℕ, 0 ≤ Λ n / Real.sqrt (n : ℝ) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  -- the comb and the comb mass, both split by `Finset.sum_sdiff`
  have hpcSplit : primeComb x g
      = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x k⌋₊,
            Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)))
        + ∑ n ∈ Finset.Icc 1 ⌊splitPoint x k⌋₊,
            Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) :=
    (Finset.sum_sdiff (f := fun n : ℕ => Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)))
      hsub).symm
  have hmsSplit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x k⌋₊,
      Λ n / Real.sqrt (n : ℝ)) = combMass x - combMass (splitPoint x k) := by
    have h := Finset.sum_sdiff (f := fun n : ℕ => Λ n / Real.sqrt (n : ℝ)) hsub
    unfold combMass
    linarith
  -- the far teeth: the telescoped bound applies
  have hfar : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x k⌋₊,
      Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
        ≤ Λ n / Real.sqrt (n : ℝ) * (mass g * (1 - 1 / (k : ℝ) ^ 2)) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hny⟩ := hn
    have hfy : ⌊splitPoint x k⌋₊ < n := by
      by_contra hcon
      push_neg at hcon
      exact hny ⟨hn1, hcon⟩
    have hyn : splitPoint x k < (n : ℝ) := by
      have h1 : splitPoint x k < (⌊splitPoint x k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((⌊splitPoint x k⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hfy
      linarith
    have hlog : Real.log (splitPoint x k) < Real.log (n : ℝ) := Real.log_lt_log hy0 hyn
    rw [log_splitPoint, div_lt_iff₀ hkR] at hlog
    exact mul_le_mul_of_nonneg_left (autocorr_le_of_gt hx hg hk (by linarith)) (hwnn n)
  -- the near teeth: the trivial bound
  have hnear : ∀ n ∈ Finset.Icc 1 ⌊splitPoint x k⌋₊,
      Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
        ≤ Λ n / Real.sqrt (n : ℝ) * mass g := fun n _ =>
    mul_le_mul_of_nonneg_left (autocorr_le_mass hx hg _) (hwnn n)
  calc primeComb x g
      = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x k⌋₊,
            Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)))
        + ∑ n ∈ Finset.Icc 1 ⌊splitPoint x k⌋₊,
            Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := hpcSplit
    _ ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x k⌋₊,
            Λ n / Real.sqrt (n : ℝ) * (mass g * (1 - 1 / (k : ℝ) ^ 2)))
        + ∑ n ∈ Finset.Icc 1 ⌊splitPoint x k⌋₊, Λ n / Real.sqrt (n : ℝ) * mass g :=
        add_le_add (Finset.sum_le_sum hfar) (Finset.sum_le_sum hnear)
    _ = (combMass x - combMass (splitPoint x k)) * (mass g * (1 - 1 / (k : ℝ) ^ 2))
        + combMass (splitPoint x k) * mass g := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hmsSplit]
        rfl
    _ = mass g * (combMass x - (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2) := by
        field_simp
        ring

/-- The comb energy in the coordinates of the comb mass and the prime comb:
`C_x(g) = 2S_x‖g‖² − 2·primeComb x g`. (The identity is inside
`LevyEnergy.weilForm_eq_ground_state`'s proof but was never exported.) -/
theorem combEnergy_eq (x : ℝ) (g : ℝ → ℝ) :
    combEnergy x g = 2 * combMass x * mass g - 2 * primeComb x g := by
  have hm : mass g = ∫ w, g w ^ 2 := rfl
  unfold combEnergy combMass primeComb
  rw [hm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **A POSITIVE floor under the comb energy** — where the tree had only
`LevyEnergy.combEnergy_nonneg`. -/
theorem combEnergy_ge_telescope {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {k : ℕ} (hk : 0 < k) :
    2 * mass g * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2 ≤ combEnergy x g := by
  have h := primeComb_le_split hx hg hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have key : 2 * mass g * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2
      = 2 * combMass x * mass g
        - 2 * (mass g * (combMass x - (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2)) := by
    field_simp
    ring
  rw [combEnergy_eq, key]
  linarith

/-! ## Part 3 — the floor -/

/-- The telescoped floor with the comb term RETAINED: the `GroundEnergyFloor` floor plus
`2(S_x − S_{x^{1/k}})/k²`. -/
def combTelescopeFloor (x : ℝ) (k : ℕ) : ℝ :=
  4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
    + 2 * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2
    - GroundState.kappa x

/-- **Step 3: the floor.** For every `k ≥ 1`,
`4exp(−log x/2k)/k² + 2(S_x − S_{x^{1/k}})/k² − κ(x) ≤ groundEnergy x`.
No hypothesis beyond `1 < x`. -/
theorem groundEnergy_ge_combTelescopeFloor {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    combTelescopeFloor x k ≤ groundEnergy x := by
  refine le_csInf (rayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have h0 := GroundEnergyFloor.levyTerm_zero_ge_shift hx hg hk
  have hS := RHClose.LevyFloor.summable_levyTerm hx hg
  have hle : levyTerm g 0 ≤ levyEnergy g := by
    unfold levyEnergy
    exact hS.le_tsum 0 fun i _ => levyTerm_nonneg x hx g hg i
  have hcomb := combEnergy_ge_telescope hx hg hk
  have hEnergy : 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
      + 2 * mass g * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2
      ≤ GroundState.energy x g := by
    have hpole : (0 : ℝ) ≤ 2 * poleMoment g ^ 2 := by positivity
    unfold GroundState.energy
    linarith
  have hkey : combTelescopeFloor x k * mass g
      = 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
        + 2 * mass g * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2
        - GroundState.kappa x * mass g := by
    unfold combTelescopeFloor
    ring
  rw [hW, le_div_iff₀ hmpos, hkey]
  linarith

/-- **The new floor dominates the old one at the same `k`**: retaining the comb can only help.
At `k = 1` the two coincide (`S_x − S_{x^{1/1}} = 0`). -/
theorem shiftFloor_le_combTelescopeFloor {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 - GroundState.kappa x
      ≤ combTelescopeFloor x k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hmono : combMass (splitPoint x k) ≤ combMass x := combMass_le_of_le (splitPoint_le hx hk)
  have hnn : 0 ≤ 2 * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2 :=
    div_nonneg (by linarith) hk2.le
  unfold combTelescopeFloor
  linarith

/-! ## Part 4 — how much is recovered, honestly -/

/-- **At most one quarter of the discarded comb term `2S_x` is recovered**, at `k = 2`;
larger `k` recovers less (the `1/k²`), and `k = 1` recovers nothing. -/
theorem recovered_le_quarter {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k) :
    2 * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2 ≤ 2 * combMass x / 4 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hSx : 0 ≤ combMass x := combMass_nonneg x
  have hSy : 0 ≤ combMass (splitPoint x k) := combMass_nonneg _
  rw [div_le_div_iff₀ hk2 (by norm_num : (0 : ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_left hk4 (by linarith : (0 : ℝ) ≤ 2 * combMass x)]

/-- **The floor still falls like `−(3/2)S_x`.** The comb term was `2S_x`; the telescope hands
back at most a quarter of it, so the ORDER of the floor is unchanged (`S_x ~ 2√x`). -/
theorem combTelescopeFloor_le {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k) :
    combTelescopeFloor x k ≤ 1 + archKernel 0 - 3 / 2 * combMass x := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hk4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hexp : Real.exp (-(Real.log x / (2 * (k : ℝ)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : 0 < Real.log x / (2 * (k : ℝ)) := by positivity
    linarith
  have hA : 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one hk2]
    linarith
  have hB := recovered_le_quarter hx hk
  unfold combTelescopeFloor GroundState.kappa
  linarith

/-- **The floor is still negative at every width.** The digamma value `k(0) ≈ −5.372` enters
only through the named hypothesis `archKernel 0 ≤ −2` (an UPPER bound, the direction that makes
the conclusion negative — it cannot manufacture a positive result); the tree has no certified
digamma evaluation. `LevyFloor.comb_discarding_cap` is weakened by a constant factor, not
evaded. -/
theorem combTelescopeFloor_neg {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k)
    (harch : RiemannHypothesis.archKernel 0 ≤ -2) : combTelescopeFloor x k < 0 := by
  have h := combTelescopeFloor_le hx hk
  have hS : 0 ≤ combMass x := combMass_nonneg x
  linarith

/-! ## Part 5 — the existing half-mass bound already beats the telescope -/

/-- **The half-mass floor on the comb energy**, from `SupportOverlapBound`: every tooth with
`log n ≥ log x / 2` (i.e. `n ≥ √x`) has `A_g(log n) ≤ ‖g‖²/2`, so it contributes at least
`‖g‖²·Λ(n)n^{−1/2}` to `C_x(g)`. This recovers `1/2` of the tail weight — twice what the
telescope gives on the same range. -/
theorem combEnergy_ge_halfMass {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    mass g * SupportOverlapBound.tailPrimeWeight x ≤ combEnergy x g := by
  classical
  have hcE : combEnergy x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      2 * (Λ n / Real.sqrt (n : ℝ)) * (mass g - autocorr g (Real.log (n : ℝ))) := rfl
  unfold SupportOverlapBound.tailPrimeWeight
  rw [Finset.mul_sum, hcE]
  refine le_trans (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  · intro n hn
    have hnlog : Real.log x / 2 ≤ Real.log (n : ℝ) := (Finset.mem_filter.mp hn).2
    have hhalf :=
      SupportOverlapBound.two_abs_autocorr_le_mass_of_halfWidth x hx g hg _ hnlog
    have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    have hA : autocorr g (Real.log (n : ℝ)) ≤ mass g / 2 := by
      have h1 := le_abs_self (autocorr g (Real.log (n : ℝ)))
      have hm : mass g = ∫ w, g w ^ 2 := rfl
      rw [hm]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hA hw]
  · intro i _ _
    have hw : 0 ≤ Λ i / Real.sqrt (i : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    have h2 := sq_sub_autocorr_nonneg x hx g hg (Real.log (i : ℝ))
    have hm : mass g = ∫ w, g w ^ 2 := rfl
    rw [hm]
    positivity

/-- **The telescope at its best `k` is at most HALF of what the tree already had.** The set of
teeth the telescope improves at `k = 2` (`n > √x`) sits inside the set the half-mass bound
improves (`n ≥ √x`), and the telescope's coefficient there is `1/4` against `1/2`. The
telescope's only new range is `x^{1/k} < n < √x`, of mass `O(x^{1/4})`. -/
theorem telescope_two_le_halfMass {x : ℝ} (hx : 1 < x) :
    2 * (combMass x - combMass (splitPoint x 2)) / (2 : ℝ) ^ 2
      ≤ SupportOverlapBound.tailPrimeWeight x := by
  classical
  have hy1 : 1 < splitPoint x 2 := one_lt_splitPoint hx (by norm_num)
  have hy0 : (0 : ℝ) < splitPoint x 2 := by linarith
  have hyx : splitPoint x 2 ≤ x := splitPoint_le hx (by norm_num)
  have hsub : Finset.Icc 1 ⌊splitPoint x 2⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hyx)
  have hwnn : ∀ n : ℕ, 0 ≤ Λ n / Real.sqrt (n : ℝ) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hdiff : combMass x - combMass (splitPoint x 2)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x 2⌋₊, Λ n / Real.sqrt (n : ℝ) := by
    have h := Finset.sum_sdiff (f := fun n : ℕ => Λ n / Real.sqrt (n : ℝ)) hsub
    unfold combMass
    linarith
  have hmem : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x 2⌋₊,
      n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Real.log x / 2 ≤ Real.log (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hny⟩ := hn
    have hfy : ⌊splitPoint x 2⌋₊ < n := by
      by_contra hcon
      push_neg at hcon
      exact hny ⟨hn1, hcon⟩
    have hyn : splitPoint x 2 < (n : ℝ) := by
      have h1 : splitPoint x 2 < (⌊splitPoint x 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((⌊splitPoint x 2⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hfy
      linarith
    have hlog : Real.log (splitPoint x 2) < Real.log (n : ℝ) := Real.log_lt_log hy0 hyn
    rw [log_splitPoint] at hlog
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnx⟩, ?_⟩
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast] at hlog
    linarith
  have hle : combMass x - combMass (splitPoint x 2) ≤ SupportOverlapBound.tailPrimeWeight x := by
    rw [hdiff]
    unfold SupportOverlapBound.tailPrimeWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hmem fun i _ _ => hwnn i
  have hnn : 0 ≤ combMass x - combMass (splitPoint x 2) := by
    rw [hdiff]
    exact Finset.sum_nonneg fun n _ => hwnn n
  linarith

/-! ## Part 6 — the half-mass floor, and the obstruction that outlives every recovery -/

/-- The tail weight is part of the comb mass (a sub-sum of nonnegative terms). -/
theorem tailPrimeWeight_le_combMass (x : ℝ) :
    SupportOverlapBound.tailPrimeWeight x ≤ combMass x := by
  classical
  unfold SupportOverlapBound.tailPrimeWeight combMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- **The half-mass floor**: the archimedean telescoped term plus the FULL tail weight
`Σ_{n ≥ √x} Λ(n)n^{−1/2}`, minus `κ(x)`. -/
def halfMassFloor (x : ℝ) (k : ℕ) : ℝ :=
  4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
    + SupportOverlapBound.tailPrimeWeight x
    - GroundState.kappa x

/-- **The floor the base already implied but never stated.** `SupportOverlapBound`'s half-mass
bound was proved and left unused (only `Gate.lean`'s axiom prints referenced it); fed through the
same `le_csInf` route as `GroundEnergyFloor.groundEnergy_ge_shiftFloor` it gives a floor that
recovers `1/2` of the comb, twice what the telescope of Parts 1–3 gets. -/
theorem groundEnergy_ge_halfMassFloor {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    halfMassFloor x k ≤ groundEnergy x := by
  refine le_csInf (rayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have h0 := GroundEnergyFloor.levyTerm_zero_ge_shift hx hg hk
  have hS := RHClose.LevyFloor.summable_levyTerm hx hg
  have hle : levyTerm g 0 ≤ levyEnergy g := by
    unfold levyEnergy
    exact hS.le_tsum 0 fun i _ => levyTerm_nonneg x hx g hg i
  have hcomb := combEnergy_ge_halfMass hx hg
  have hEnergy : 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
      + mass g * SupportOverlapBound.tailPrimeWeight x ≤ GroundState.energy x g := by
    have hpole : (0 : ℝ) ≤ 2 * poleMoment g ^ 2 := by positivity
    unfold GroundState.energy
    linarith
  have hkey : halfMassFloor x k * mass g
      = 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
        + mass g * SupportOverlapBound.tailPrimeWeight x - GroundState.kappa x * mass g := by
    unfold halfMassFloor
    ring
  rw [hW, le_div_iff₀ hmpos, hkey]
  linarith

/-- **The half-mass floor dominates the telescope** at the telescope's best `k = 2`. -/
theorem combTelescopeFloor_le_halfMassFloor {x : ℝ} (hx : 1 < x) :
    combTelescopeFloor x 2 ≤ halfMassFloor x 2 := by
  have h := telescope_two_le_halfMass hx
  have hcast : (((2 : ℕ) : ℝ)) = (2 : ℝ) := by norm_num
  unfold combTelescopeFloor halfMassFloor
  rw [hcast]
  linarith

/-- **The archimedean budget of this whole route is bounded by the absolute constant `4`** — at
every `k ≥ 1` and every `x > 1`, since `exp(−log x/2k) < 1` and `k² ≥ 1`. Nothing in the
telescoped archimedean floor grows with `x`; it only decays. -/
theorem archBudget_lt_four {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 < 4 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < Real.log x / (2 * (k : ℝ)) := by positivity
  have he : Real.exp (-(Real.log x / (2 * (k : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hepos : 0 < Real.exp (-(Real.log x / (2 * (k : ℝ)))) := Real.exp_pos _
  rw [div_lt_iff₀ hk2pos]
  nlinarith

/-- **Every pointwise recovery with nonnegative coefficients is capped by the FULL comb `2S_x`.**
A bound of the shape `A_g(log n) ≤ c_n‖g‖²` contributes `2Σ w_n(1 − c_n)` to `C_x(g)/‖g‖²`; with
`c_n ≥ 0` this is at most `2S_x`, attained only at `c ≡ 0`. So `2S_x` is exactly "full
recovery", and no estimate of this shape can exceed it. -/
theorem pointwise_recovery_le (x : ℝ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n / Real.sqrt (n : ℝ)) * (1 - c n) ≤ 2 * combMass x := by
  have h : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (Λ n / Real.sqrt (n : ℝ)) * (1 - c n) ≤ Λ n / Real.sqrt (n : ℝ) := by
    intro n _
    have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    nlinarith [hc n]
  have := Finset.sum_le_sum h
  unfold combMass
  linarith

/-- **THE OBSTRUCTION.** Even FULL recovery of the prime comb — `R = 2S_x`, the ceiling of
`pointwise_recovery_le`, which neither the telescope nor the half-mass bound attains — leaves the
floor STRICTLY NEGATIVE. Since `κ(x) = 2S_x − k(0)`, the `2S_x` cancels exactly and the floor is
`A_k + k(0)`, a constant with no `x` in it: `< 4 + k(0) ≤ 0` by `archBudget_lt_four`. The `√x`
deficit of `LevyFloor.comb_discarding_cap` is therefore NOT what keeps this route negative; the
archimedean budget `4` against the digamma constant `−k(0) ≈ 5.3722` is. `archKernel 0 ≤ -4` is
carried as a NAMED hypothesis (true value `−5.3722`), an UPPER bound — the direction that makes
the conclusion negative, so it cannot manufacture a positive result. -/
theorem fullRecoveryFloor_neg {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k)
    (harch : RiemannHypothesis.archKernel 0 ≤ -4) :
    4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 + 2 * combMass x
      - GroundState.kappa x < 0 := by
  have h := archBudget_lt_four hx hk
  unfold GroundState.kappa
  linarith

/-- The teeth beyond `x^{1/2}` are exactly the teeth of `tailPrimeWeight` (the un-halved form of
`telescope_two_le_halfMass`, extracted so the comparison can be run uniformly in `k`). -/
theorem combMass_sub_le_tailPrimeWeight {x : ℝ} (hx : 1 < x) :
    combMass x - combMass (splitPoint x 2) ≤ SupportOverlapBound.tailPrimeWeight x := by
  classical
  have hy1 : 1 < splitPoint x 2 := one_lt_splitPoint hx (by norm_num)
  have hy0 : (0 : ℝ) < splitPoint x 2 := by linarith
  have hyx : splitPoint x 2 ≤ x := splitPoint_le hx (by norm_num)
  have hsub : Finset.Icc 1 ⌊splitPoint x 2⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor hyx)
  have hwnn : ∀ n : ℕ, 0 ≤ Λ n / Real.sqrt (n : ℝ) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hdiff : combMass x - combMass (splitPoint x 2)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x 2⌋₊, Λ n / Real.sqrt (n : ℝ) := by
    have h := Finset.sum_sdiff (f := fun n : ℕ => Λ n / Real.sqrt (n : ℝ)) hsub
    unfold combMass
    linarith
  have hmem : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊splitPoint x 2⌋₊,
      n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Real.log x / 2 ≤ Real.log (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hny⟩ := hn
    have hfy : ⌊splitPoint x 2⌋₊ < n := by
      by_contra hcon
      push_neg at hcon
      exact hny ⟨hn1, hcon⟩
    have hyn : splitPoint x 2 < (n : ℝ) := by
      have h1 : splitPoint x 2 < (⌊splitPoint x 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((⌊splitPoint x 2⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hfy
      linarith
    have hlog : Real.log (splitPoint x 2) < Real.log (n : ℝ) := Real.log_lt_log hy0 hyn
    rw [log_splitPoint] at hlog
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnx⟩, ?_⟩
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast] at hlog
    linarith
  rw [hdiff]
  unfold SupportOverlapBound.tailPrimeWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg hmem fun i _ _ => hwnn i

/-- **The comparison, uniform in `k`, under one named numeric hypothesis.** At `k = 2` the
domination is unconditional (`combTelescopeFloor_le_halfMassFloor`). For general `k ≥ 2` the
telescope's recovery is capped at `S_x/2` (`recovered_le_quarter`) while the half-mass recovery is
`S_x − S_{√x}`, so the two orderings differ only through whether `S_{√x} ≤ S_x/2`. That is the
hypothesis `hroot`, an arithmetic fact about `Λ(n)n^{−1/2}` and NOT a kernel fact of this tree —
it is carried named rather than assumed silently. At `x = e^{16}` it holds with a wide margin
(`2S_{√x} = 213.5` against `S_x = 5959.3`). -/
theorem telescope_le_halfMass_of_root_small {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k)
    (hroot : 2 * combMass (splitPoint x 2) ≤ combMass x) :
    2 * (combMass x - combMass (splitPoint x k)) / (k : ℝ) ^ 2
      ≤ SupportOverlapBound.tailPrimeWeight x := by
  have h1 := recovered_le_quarter hx hk
  have h2 := combMass_sub_le_tailPrimeWeight hx
  linarith

/-- The floor form of the uniform comparison: at every `k ≥ 2`, under `hroot`, the half-mass floor
dominates the telescoped one. -/
theorem combTelescopeFloor_le_halfMassFloor_of_root_small {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k)
    (hroot : 2 * combMass (splitPoint x 2) ≤ combMass x) :
    combTelescopeFloor x k ≤ halfMassFloor x k := by
  have h := telescope_le_halfMass_of_root_small hx hk hroot
  unfold combTelescopeFloor halfMassFloor
  linarith

/-- The half-mass floor sits under the full-recovery ceiling, hence is negative too. -/
theorem halfMassFloor_neg {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k)
    (harch : RiemannHypothesis.archKernel 0 ≤ -4) : halfMassFloor x k < 0 := by
  have hfull := fullRecoveryFloor_neg hx hk harch
  have htail := tailPrimeWeight_le_combMass x
  have hS := combMass_nonneg x
  unfold halfMassFloor
  linarith

#print axioms RHClose.CombTelescope.splitPoint
#print axioms RHClose.CombTelescope.log_splitPoint
#print axioms RHClose.CombTelescope.one_lt_splitPoint
#print axioms RHClose.CombTelescope.splitPoint_le
#print axioms RHClose.CombTelescope.combMass_nonneg
#print axioms RHClose.CombTelescope.combMass_le_of_le
#print axioms RHClose.CombTelescope.autocorr_le_mass
#print axioms RHClose.CombTelescope.autocorr_le_of_gt
#print axioms RHClose.CombTelescope.primeComb_le_split
#print axioms RHClose.CombTelescope.combEnergy_eq
#print axioms RHClose.CombTelescope.combEnergy_ge_telescope
#print axioms RHClose.CombTelescope.combTelescopeFloor
#print axioms RHClose.CombTelescope.groundEnergy_ge_combTelescopeFloor
#print axioms RHClose.CombTelescope.shiftFloor_le_combTelescopeFloor
#print axioms RHClose.CombTelescope.recovered_le_quarter
#print axioms RHClose.CombTelescope.combTelescopeFloor_le
#print axioms RHClose.CombTelescope.combTelescopeFloor_neg
#print axioms RHClose.CombTelescope.combEnergy_ge_halfMass
#print axioms RHClose.CombTelescope.telescope_two_le_halfMass
#print axioms RHClose.CombTelescope.tailPrimeWeight_le_combMass
#print axioms RHClose.CombTelescope.halfMassFloor
#print axioms RHClose.CombTelescope.groundEnergy_ge_halfMassFloor
#print axioms RHClose.CombTelescope.combTelescopeFloor_le_halfMassFloor
#print axioms RHClose.CombTelescope.archBudget_lt_four
#print axioms RHClose.CombTelescope.pointwise_recovery_le
#print axioms RHClose.CombTelescope.fullRecoveryFloor_neg
#print axioms RHClose.CombTelescope.halfMassFloor_neg
#print axioms RHClose.CombTelescope.combMass_sub_le_tailPrimeWeight
#print axioms RHClose.CombTelescope.telescope_le_halfMass_of_root_small
#print axioms RHClose.CombTelescope.combTelescopeFloor_le_halfMassFloor_of_root_small

end

end RHClose.CombTelescope
