/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LevyFloor
import RHClose.SupportOverlapBound
import Mathlib.Algebra.Order.Chebyshev

/-!
# `RHClose.GroundEnergyFloor` — a telescoped unconditional floor under the ground energy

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

`grep -rn "autocorr" RiemannHypothesis RHClose ClassicalRH PrimeNumberTheoremAnd` (48 hits,
every declaration listed and classified); `grep -rn "integral_integral_swap|integral_prod|
Fubini" ... SpherePacking` (Fubini machinery located in `ExplicitFormulaWindows.lean:75`,
`PoleTerms.lean:226`, `Assembly.lean:1112` — NOT needed in the end); `grep -rn
"inner_mul_le_norm_mul_norm|sq_integral|integral_sq_le|integral_mul_le"` over
`RiemannHypothesis RHClose ClassicalRH SpherePacking`; `grep -rn "jump_mul_le|jumpNorm|
telescop|sq_sum_le_card"` over all four trees — the telescoping bound proved below returns
0 hits anywhere (confirmed new); `GroundEnergyFloor` returns 0 hits (confirmed new name).

The reductions this file STANDS ON, none reproved:

* `RiemannHypothesis/FlankStep.lean:68` — `autocorr_eq_zero_of_lt`: a level-`x` window's
  autocorrelation vanishes beyond `log x`. This is the entire engine.
* `RiemannHypothesis/LevyEnergy.lean` — `levyTerm`, `levyEnergy`, `levyTerm_nonneg`,
  `combEnergy_nonneg`, `sq_sub_autocorr_nonneg`, `combMass`.
* `RiemannHypothesis/GroundState.lean` — `kappa x = 2S_x − k(0)`, `energy`,
  `weilForm_eq_energy_sub`.
* `RiemannHypothesis/KappaNoncollapsing.lean` — `mass`, `rayleighSet`, `groundEnergy`,
  `rayleighSet_nonempty`, `mass_nonneg`.
* `RHClose/LevyFloor.lean` — `integrable_levy_integrand`, `summable_levyTerm`, and the
  proof shape of `groundEnergy_ge_levyFloor`, reused verbatim; `comb_discarding_cap`.
* `RiemannHypothesis/PairGramExpansion.lean` — `isWindow_hasCompactSupport`,
  `isWindow_integrable_mul`.
* Mathlib — `sq_sum_le_card_mul_sum_sq` (`Algebra/Order/Chebyshev.lean`),
  `Finset.sum_range_sub'`, `integral_exp_mul_Ioi`, `integral_add_right_eq_self`.

## The mechanism, in one line

Both floors the tree carried before this file (`GroundEnergySequence.neg_kappa_le_groundEnergy`
and `LevyFloor.groundEnergy_ge_levyFloor`) use the window's support only through the ray
`u > log x`, where the autocorrelation vanishes identically. The jump
`‖g‖² − A_g(u) = ½‖g − g(·+u)‖²` can be bounded below much FARTHER IN, by telescoping:

`g − g(·+ku) = Σ_{j<k} (g − g(·+u))(· + ju)`,

so the pointwise Cauchy–Schwarz `(Σ_{j<k} a_j)² ≤ k Σ_{j<k} a_j²` plus translation invariance
gives `‖g − g(·+ku)‖² ≤ k²‖g − g(·+u)‖²` (`jump_mul_le`). If `k·u > log x` the left side is
exactly `2‖g‖²` (`autocorr_eq_zero_of_lt`), so

`‖g‖² − A_g(u) ≥ ‖g‖²/k²` for every `u > log x / k`  (`mass_sub_autocorr_ge`).

Integrating the `n = 0` Lévy term over that ray gives `4·x^{−1/(2k)}/k²` per unit mass, hence

`4·exp(−log x/(2k))/k² − κ(x) ≤ groundEnergy x`  for every `k ≥ 1`  (`groundEnergy_ge_shiftFloor`).

At `k = 1` this is exactly `LevyFloor.groundEnergy_ge_levyFloor` (`shiftFloor_one`), so nothing
is lost; at `k = ⌈log x/4⌉` it is `64e^{−2}/(log x + 4)² − κ(x)` (`groundEnergy_ge_logSquareFloor`),
which decays only like `1/(log x)²` instead of `1/√x`.

**Honest scope, recorded before the work.** This does NOT prove RH and is not close to it.
`κ(x) = 2S_x − k(0)` grows like `4√x`, so the bound stays negative at every width; the file
proves that too (`logSquareFloor_neg`), through `LevyFloor.comb_discarding_cap`: any bound
that discards the prime comb is capped at `−2S_x < 0`. What changes is the ORDER of the
positive part: `x^{−1/2} → (log x)^{−2}`.
-/

namespace RHClose.GroundEnergyFloor

open RiemannHypothesis RiemannHypothesis.LevyEnergy RiemannHypothesis.KappaNoncollapsing
open MeasureTheory
open scoped ArithmeticFunction

noncomputable section

/-! ## The jump form and its telescoping bound -/

/-- The `a`-jump of a window: `‖g − g(·+a)‖²`. On windows it is `2‖g‖² − 2A_g(a)`
(`jump_eq`), i.e. twice the Lévy integrand. -/
def jump (g : ℝ → ℝ) (a : ℝ) : ℝ := ∫ w, (g w - g (w + a)) ^ 2

/-- Two shifted copies of a window differ by a continuous, compactly supported function. -/
private theorem shiftDiff_integrable {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (a b : ℝ) : Integrable (fun w => (g (w + a) - g (w + b)) ^ 2) := by
  have hgc : Continuous g := hg.smooth.continuous
  have hcont : Continuous (fun w => (g (w + a) - g (w + b)) ^ 2) := by fun_prop
  have hL : (0 : ℝ) < Real.log x := Real.log_pos hx
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro
    (isCompact_Icc (a := -(Real.log x / 2 + |a| + |b|)) (b := Real.log x / 2 + |a| + |b|))
    fun w hw => ?_
  have hM : (0 : ℝ) ≤ Real.log x / 2 + |a| + |b| := by
    have := abs_nonneg a; have := abs_nonneg b; linarith
  have habs : Real.log x / 2 + |a| + |b| < |w| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith : w < 0)]; linarith
    · rw [abs_of_pos (by linarith : 0 < w)]; exact h
  have key : ∀ c : ℝ, |w| - |c| ≤ |w + c| := by
    intro c
    have h := abs_sub_abs_le_abs_sub w (-c)
    rw [abs_neg, sub_neg_eq_add] at h
    exact h
  have h1 : g (w + a) = 0 := hg.support _ (by linarith [key a, abs_nonneg b])
  have h2 : g (w + b) = 0 := hg.support _ (by linarith [key b, abs_nonneg a])
  rw [h1, h2]; ring

/-- **The jump is twice the Lévy integrand**: `‖g − g(·+a)‖² = 2‖g‖² − 2A_g(a)`. -/
theorem jump_eq {x : ℝ} (_hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (a : ℝ) :
    jump g a = 2 * mass g - 2 * autocorr g a := by
  have hgc : Continuous g := hg.smooth.continuous
  have hsupp : HasCompactSupport g := PairGramExpansion.isWindow_hasCompactSupport hg
  have hsqc : HasCompactSupport (fun w => g w ^ 2) :=
    hsupp.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h2 : Integrable (fun w => g w ^ 2) := (hgc.pow 2).integrable_of_hasCompactSupport hsqc
  have h2s : Integrable (fun w => g (w + a) ^ 2) := by simpa using h2.comp_add_right a
  have hcross : Integrable (fun w => g w * g (w + a)) :=
    (hgc.mul (hgc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hshift : (∫ w, g (w + a) ^ 2) = ∫ w, g w ^ 2 :=
    MeasureTheory.integral_add_right_eq_self (fun w => g w ^ 2) a
  have hexp : (fun w => (g w - g (w + a)) ^ 2)
      = fun w => g w ^ 2 + g (w + a) ^ 2 - 2 * (g w * g (w + a)) := by
    funext w; ring
  have hsum : Integrable (fun w => g w ^ 2 + g (w + a) ^ 2) := h2.add h2s
  unfold jump mass autocorr
  rw [hexp, MeasureTheory.integral_sub hsum (hcross.const_mul 2),
    MeasureTheory.integral_add h2 h2s, MeasureTheory.integral_const_mul, hshift]
  ring

/-- **The telescoping bound.** `‖g − g(·+ku)‖² ≤ k²‖g − g(·+u)‖²`: the `ku`-difference is the
sum of `k` translates of the `u`-difference, and `(Σ_{j<k} a_j)² ≤ k Σ_{j<k} a_j²` pointwise
(`sq_sum_le_card_mul_sum_sq`); translation invariance makes every translate contribute the
same integral. No Fourier analysis and no integral Cauchy–Schwarz enters. -/
theorem jump_mul_le {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) (k : ℕ) :
    jump g ((k : ℝ) * u) ≤ (k : ℝ) ^ 2 * jump g u := by
  have hpt : ∀ w : ℝ, (g w - g (w + (k : ℝ) * u)) ^ 2
      ≤ (k : ℝ) * ∑ j ∈ Finset.range k,
          (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2 := by
    intro w
    set F : ℕ → ℝ := fun j => g (w + (j : ℝ) * u) with hF
    have htel : ∑ j ∈ Finset.range k, (F j - F (j + 1)) = F 0 - F k :=
      Finset.sum_range_sub' F k
    have hF0 : F 0 = g w := by simp [hF]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun j : ℕ => F j - F (j + 1))
    rw [htel, hF0, Finset.card_range] at hcs
    exact hcs
  have hLint : Integrable (fun w => (g w - g (w + (k : ℝ) * u)) ^ 2) := by
    have h := shiftDiff_integrable hx hg 0 ((k : ℝ) * u)
    simpa using h
  have hjint : ∀ j : ℕ, Integrable
      (fun w => (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2) :=
    fun j => shiftDiff_integrable hx hg _ _
  have hRint : Integrable (fun w => (k : ℝ) * ∑ j ∈ Finset.range k,
      (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2) :=
    (integrable_finset_sum _ fun j _ => hjint j).const_mul _
  have hterm : ∀ j : ℕ,
      (∫ w, (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2) = jump g u := by
    intro j
    have hfun : (fun w : ℝ => (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2)
        = fun w : ℝ => (fun y : ℝ => (g y - g (y + u)) ^ 2) (w + (j : ℝ) * u) := by
      funext w
      have harg : w + ((j + 1 : ℕ) : ℝ) * u = w + (j : ℝ) * u + u := by push_cast; ring
      rw [harg]
    rw [hfun]
    exact MeasureTheory.integral_add_right_eq_self (fun y : ℝ => (g y - g (y + u)) ^ 2)
      ((j : ℝ) * u)
  calc jump g ((k : ℝ) * u) = ∫ w, (g w - g (w + (k : ℝ) * u)) ^ 2 := rfl
    _ ≤ ∫ w, (k : ℝ) * ∑ j ∈ Finset.range k,
          (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2 :=
        MeasureTheory.integral_mono hLint hRint hpt
    _ = (k : ℝ) * ∑ j ∈ Finset.range k,
          ∫ w, (g (w + (j : ℝ) * u) - g (w + ((j + 1 : ℕ) : ℝ) * u)) ^ 2 := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finset_sum _ fun j _ => hjint j]
    _ = (k : ℝ) ^ 2 * jump g u := by
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]; ring

/-- **The pointwise jump floor.** For every window at level `x`, every `k ≥ 1` and every shift
`u` with `k·u > log x`, the Lévy integrand is bounded below by `‖g‖²/k²`. At `k = 1` this is
the exact vanishing of the autocorrelation past `log x`; for larger `k` it reaches down to
`u > log x / k`, where no previous bound in the tree says anything at all. -/
theorem mass_sub_autocorr_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {u : ℝ} {k : ℕ} (hk : 0 < k) (hku : Real.log x < (k : ℝ) * u) :
    mass g / (k : ℝ) ^ 2 ≤ mass g - autocorr g u := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h1 : jump g ((k : ℝ) * u) = 2 * mass g := by
    rw [jump_eq hx hg, autocorr_eq_zero_of_lt hg hku]; ring
  have h2 := jump_mul_le hx hg u k
  rw [h1, jump_eq hx hg u] at h2
  rw [div_le_iff₀ hkpos]
  nlinarith [h2]

/-! ## The floor on the Lévy term, then on the ground energy -/

/-- **The telescoped floor on the `n = 0` Lévy term**: `4‖g‖²·x^{−1/(2k)}/k² ≤ E₀(g)`.
Integrating the pointwise floor over the ray `u > log x / k`. -/
theorem levyTerm_zero_ge_shift {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {k : ℕ} (hk : 0 < k) :
    4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 ≤ levyTerm g 0 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hL : (0 : ℝ) < Real.log x := Real.log_pos hx
  set c : ℝ := Real.log x / (k : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hmass : mass g = ∫ w, g w ^ 2 := rfl
  -- the Lévy integrand at `n = 0`
  have hfi := RHClose.LevyFloor.integrable_levy_integrand hx hg 0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u => 2 * Real.exp (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u)
        * ((∫ w, g w ^ 2) - autocorr g u)) := by
    filter_upwards with u
    have := sq_sub_autocorr_nonneg x hx g hg u
    positivity
  have hst : Set.Ioi c ≤ᵐ[(volume : Measure ℝ)] Set.Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall fun u hu => lt_trans hcpos hu
  have hmono := setIntegral_mono_set hfi hnn hst
  -- the constant minorant on the ray
  have hminor : IntegrableOn (fun u : ℝ => 2 * (mass g / (k : ℝ) ^ 2) * Real.exp (-(1 / 2) * u))
      (Set.Ioi c) :=
    (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) c).const_mul _
  have hfic : IntegrableOn (fun u => 2 * Real.exp (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u)
      * ((∫ w, g w ^ 2) - autocorr g u)) (Set.Ioi c) :=
    hfi.mono_set (Set.Ioi_subset_Ioi hcpos.le)
  have hpt : ∀ u ∈ Set.Ioi c, 2 * (mass g / (k : ℝ) ^ 2) * Real.exp (-(1 / 2) * u)
      ≤ 2 * Real.exp (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
    intro u hu
    have huc : c < u := hu
    have hku : Real.log x < (k : ℝ) * u := by
      rw [hc] at huc
      rw [div_lt_iff₀ hkR] at huc
      nlinarith [huc]
    have hjump := mass_sub_autocorr_ge hx hg hk hku
    have hexp : (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u) = -(1 / 2) * u := by push_cast; ring
    rw [hexp, ← hmass]
    have hE : (0 : ℝ) < Real.exp (-(1 / 2) * u) := Real.exp_pos _
    nlinarith [hjump, hE]
  have hlow := setIntegral_mono_on hminor hfic measurableSet_Ioi hpt
  -- evaluate the minorant's integral
  have hval : (∫ u in Set.Ioi c, 2 * (mass g / (k : ℝ) ^ 2) * Real.exp (-(1 / 2) * u))
      = 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 := by
    rw [MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) c]
    have harg : -(1 / 2 : ℝ) * c = -(Real.log x / (2 * (k : ℝ))) := by
      rw [hc]; field_simp
    rw [harg]
    field_simp
    ring
  rw [hval] at hlow
  have hlevy : levyTerm g 0 = ∫ u in Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := rfl
  rw [hlevy]
  linarith [hlow, hmono]

/-- **The telescoped unconditional floor on the ground energy.** For every `k ≥ 1`,

`4·exp(−log x/(2k))/k² − κ(x) ≤ groundEnergy x`.

`k = 1` is exactly `LevyFloor.groundEnergy_ge_levyFloor` (`shiftFloor_one`); every `k ≥ 2`
is new. No hypothesis beyond `1 < x`: `StabilityHypothesis`, `PolyaGap`, `SharpGap` and RH
are nowhere used, here or in anything this file imports for the proof. -/
theorem groundEnergy_ge_shiftFloor {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 - GroundState.kappa x
      ≤ groundEnergy x := by
  refine le_csInf (rayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hmass : mass g = ∫ w, g w ^ 2 := rfl
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have h0 := levyTerm_zero_ge_shift hx hg hk
  have hS := RHClose.LevyFloor.summable_levyTerm hx hg
  have hle : levyTerm g 0 ≤ levyEnergy g := by
    unfold levyEnergy
    exact hS.le_tsum 0 fun i _ => levyTerm_nonneg x hx g hg i
  have hEnergy : 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
      ≤ GroundState.energy x g := by
    have hpole : (0 : ℝ) ≤ 2 * poleMoment g ^ 2 := by positivity
    have hcomb : 0 ≤ combEnergy x g := combEnergy_nonneg x hx g hg
    unfold GroundState.energy
    linarith
  have hkey : (4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 - GroundState.kappa x)
      * mass g
      = 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
        - GroundState.kappa x * mass g := by
    ring
  rw [hW, le_div_iff₀ hmpos, hkey]
  linarith [hEnergy]

/-! ## `k = 1` recovers the existing floor exactly -/

/-- At `k = 1` the telescoped floor is `4/√x`, i.e. **exactly**
`LevyFloor.groundEnergy_ge_levyFloor`. Nothing is lost by passing to the general statement. -/
theorem shiftFloor_one {x : ℝ} (hx : 1 < x) :
    4 * Real.exp (-(Real.log x / (2 * ((1 : ℕ) : ℝ)))) / ((1 : ℕ) : ℝ) ^ 2 = 4 / Real.sqrt x := by
  have hsx : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [← Real.log_sqrt (by linarith), Real.exp_log (Real.sqrt_pos.mpr (by linarith))]
  rw [hsx, Real.exp_neg]
  push_cast
  rw [eq_div_iff (Real.exp_ne_zero _)]
  field_simp

/-! ## The log-square floor: optimizing `k` -/

/-- **The optimized telescoped floor.** Taking `k = ⌈log x/4⌉` in `groundEnergy_ge_shiftFloor`,

`64·e^{−2}/(log x + 4)² − κ(x) ≤ groundEnergy x`.

The positive part now decays like `(log x)^{−2}` instead of the previous `x^{−1/2}`: at
`x = e^{16}` it is `≈ 2.17·10^{−2}` against `4/√x ≈ 1.34·10^{−3}`, and the ratio grows without
bound. It is still far below `κ(x) ≈ 4√x`, so the bound remains negative (`logSquareFloor_neg`). -/
theorem groundEnergy_ge_logSquareFloor {x : ℝ} (hx : 1 < x) :
    64 * Real.exp (-2) / (Real.log x + 4) ^ 2 - GroundState.kappa x ≤ groundEnergy x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  set k : ℕ := ⌈Real.log x / 4⌉₊ with hkdef
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk1 : Real.log x / 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.log x / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : Real.exp (-2) ≤ Real.exp (-(Real.log x / (2 * (k : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [hk1]
  have hk2' : 16 * (k : ℝ) ^ 2 ≤ (Real.log x + 4) ^ 2 := by nlinarith [hk2, hkR, hL]
  have hstep : 64 * Real.exp (-2) / (Real.log x + 4) ^ 2
      ≤ 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log x + 4) ^ 2), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
    calc 64 * Real.exp (-2) * (k : ℝ) ^ 2 = 4 * Real.exp (-2) * (16 * (k : ℝ) ^ 2) := by ring
      _ ≤ 4 * Real.exp (-2) * (Real.log x + 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2' (by positivity)
      _ ≤ 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) * (Real.log x + 4) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
  linarith [groundEnergy_ge_shiftFloor hx hkpos]

/-! ## The concrete comparison with the existing floor -/

/-- The new floor at `x = e^{16}`, `k = 4`: `4e^{−2}/16 − κ(e^{16}) ≤ groundEnergy (e^{16})`. -/
theorem groundEnergy_ge_shiftFloor_exp_sixteen :
    4 * Real.exp (-2) / 16 - GroundState.kappa (Real.exp 16) ≤ groundEnergy (Real.exp 16) := by
  have hx : (1 : ℝ) < Real.exp 16 := by
    have := Real.add_one_le_exp (16 : ℝ); linarith
  have h := groundEnergy_ge_shiftFloor hx (k := 4) (by norm_num)
  rw [Real.log_exp] at h
  norm_num at h ⊢
  convert h using 3

/-- **The strict improvement, at a concrete width.** At `x = e^{16}` the existing floor's
positive part is `4/√x = 4e^{−8} ≈ 1.34·10^{−3}`; the new one is `4e^{−2}/16 ≈ 3.38·10^{−2}`,
larger by the factor `e^6/16 ≈ 25.2`. (Both sit below `κ(e^{16}) ≈ 4e^{8}`, so both bounds are
negative — this is an improvement of the floor, not a proof of anything about RH.) -/
theorem levyFloor_lt_shiftFloor_exp_sixteen :
    4 / Real.sqrt (Real.exp 16) < 4 * Real.exp (-2) / 16 := by
  have hsq : Real.exp 16 = Real.exp 8 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hs : Real.sqrt (Real.exp 16) = Real.exp 8 := by
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have h6 : (16 : ℝ) < Real.exp 6 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h6' : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [h2, h6', Real.exp_pos 2]
  have hprod : Real.exp (-2) * Real.exp 8 = Real.exp 6 := by
    rw [← Real.exp_add]; norm_num
  rw [hs, div_lt_iff₀ (Real.exp_pos 8)]
  nlinarith [h6, hprod, Real.exp_pos (-2), Real.exp_pos 8]

/-! ## Where it stops: the comb-discarding cap

The floor above is still a *vacuum* floor — it uses `combEnergy ≥ 0` and nothing else about the
primes. `LevyFloor.comb_discarding_cap` shows every such bound is capped at `−2S_x`, so no
sharpening of the archimedean side can reach `0`. The two ingredients below make that explicit
for the new floor. The digamma value `k(0) = Re ψ(¼) − log π ≈ −5.3722` is carried as a NAMED
hypothesis (`archKernel 0 ≤ -2`), not discharged: the tree has no certified digamma evaluation
(`BandKernel.lean` records the same obstruction). Note the hypothesis is an UPPER bound on
`k(0)`, i.e. the direction that makes the conclusion negative — it cannot manufacture a
positive result.
-/

/-- The comb mass is strictly positive from `x = 2` on: the tooth `Λ(2)/√2 = log 2/√2 > 0` is
already in the sum. -/
theorem combMass_pos {x : ℝ} (hx : 2 ≤ x) : 0 < combMass x := by
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hmem : (2 : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨by norm_num, hfloor⟩
  have hterm : 0 < Λ 2 / Real.sqrt ((2 : ℕ) : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    have hlog : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt ((2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  refine lt_of_lt_of_le hterm ?_
  refine Finset.single_le_sum (f := fun n : ℕ => Λ n / Real.sqrt (n : ℝ)) ?_ hmem
  intro i _
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- **The new floor is still negative at every width.** With the (undischarged, named)
numerical fact `k(0) ≤ −2`, the log-square floor is `< 0` for every `x ≥ 2`: it is a
comb-discarding bound, and `LevyFloor.comb_discarding_cap` caps every such bound at `−2S_x`.
This is the honest statement of where the improvement stops. -/
theorem logSquareFloor_neg {x : ℝ} (hx2 : 2 ≤ x) (harch : RiemannHypothesis.archKernel 0 ≤ -2) :
    64 * Real.exp (-2) / (Real.log x + 4) ^ 2 - GroundState.kappa x < 0 := by
  have hx : (1 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hinv : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hden : (16 : ℝ) ≤ (Real.log x + 4) ^ 2 := by nlinarith
  have hV : 64 * Real.exp (-2) / (Real.log x + 4) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-2)]
  exact RHClose.LevyFloor.comb_discarding_cap_neg (by linarith) (combMass_pos hx2)

/-! ## The pole square cannot be retained — an obstruction, not an improvement

The task brief's first suggestion was to keep the term `2M₀(g)²` of the Weil form, which both
existing floors discard. The two theorems below show that this cannot produce ANY uniform
improvement: the infimum defining `groundEnergy x` ranges over a class that contains windows
with `poleMoment g = 0` exactly, on which the pole square contributes nothing at all. The
witness is `M₀(v)·u − M₀(u)·v` for two nested bumps `u`, `v` — the pole moment is a linear
functional, so its kernel meets the window class in a set with nonzero mass.
-/

/-- **A window with vanishing pole moment and nonzero mass** exists at every level `x > 1`. -/
theorem exists_window_poleMoment_zero {x : ℝ} (hx : 1 < x) :
    ∃ g : ℝ → ℝ, IsWindow x g ∧ poleMoment g = 0 ∧ 0 < mass g := by
  have hL : 0 < Real.log x := Real.log_pos hx
  set u : ContDiffBump (0 : ℝ) :=
    ⟨Real.log x / 8, Real.log x / 4, by linarith, by linarith⟩ with hu
  set v : ContDiffBump (0 : ℝ) :=
    ⟨Real.log x / 32, Real.log x / 16, by linarith, by linarith⟩ with hv
  have hwu : IsWindow x (⇑u) := ⟨u.contDiff, u.neg, fun w hw => by
    refine u.zero_of_le_dist ?_
    show Real.log x / 4 ≤ dist w (0 : ℝ)
    rw [Real.dist_eq, sub_zero]; linarith⟩
  have hwv : IsWindow x (⇑v) := ⟨v.contDiff, v.neg, fun w hw => by
    refine v.zero_of_le_dist ?_
    show Real.log x / 16 ≤ dist w (0 : ℝ)
    rw [Real.dist_eq, sub_zero]; linarith⟩
  -- the smaller bump has a strictly positive pole moment
  have hMv : 0 < poleMoment (⇑v) := by
    have hcont : Continuous (fun w => (⇑v : ℝ → ℝ) w * Real.exp (-w / 2)) := by
      exact v.continuous.mul (Real.continuous_exp.comp (by fun_prop))
    have hcs : HasCompactSupport (fun w => (⇑v : ℝ → ℝ) w * Real.exp (-w / 2)) :=
      v.hasCompactSupport.mul_right
    have hv0 : 0 < (⇑v : ℝ → ℝ) 0 := v.pos_of_mem_ball (by
      show (0 : ℝ) ∈ Metric.ball (0 : ℝ) (Real.log x / 16)
      rw [Metric.mem_ball, dist_self]; linarith)
    have hne : (fun w => (⇑v : ℝ → ℝ) w * Real.exp (-w / 2)) 0 ≠ 0 := by
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      exact ne_of_gt hv0
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcont hcs
      (fun w => mul_nonneg v.nonneg (Real.exp_pos _).le) hne
  refine ⟨fun w => poleMoment (⇑v) * (⇑u : ℝ → ℝ) w - poleMoment (⇑u) * (⇑v : ℝ → ℝ) w, ?_, ?_, ?_⟩
  · exact ⟨(contDiff_const.mul u.contDiff).sub (contDiff_const.mul v.contDiff),
      fun w => by rw [u.neg w, v.neg w],
      fun w hw => by rw [hwu.support w hw, hwv.support w hw]; ring⟩
  · have hiu : Integrable (fun w => (⇑u : ℝ → ℝ) w * Real.exp (-w / 2)) :=
      PairGramExpansion.isWindow_integrable_mul hwu _ (by fun_prop)
    have hiv : Integrable (fun w => (⇑v : ℝ → ℝ) w * Real.exp (-w / 2)) :=
      PairGramExpansion.isWindow_integrable_mul hwv _ (by fun_prop)
    have key : ∀ c₁ c₂ : ℝ,
        poleMoment (fun w => c₁ * (⇑u : ℝ → ℝ) w - c₂ * (⇑v : ℝ → ℝ) w)
          = c₁ * poleMoment (⇑u) - c₂ * poleMoment (⇑v) := by
      intro c₁ c₂
      have hexp : (fun w => (c₁ * (⇑u : ℝ → ℝ) w - c₂ * (⇑v : ℝ → ℝ) w) * Real.exp (-w / 2))
          = fun w => c₁ * ((⇑u : ℝ → ℝ) w * Real.exp (-w / 2))
              - c₂ * ((⇑v : ℝ → ℝ) w * Real.exp (-w / 2)) := by
        funext w; ring
      show (∫ w, (c₁ * (⇑u : ℝ → ℝ) w - c₂ * (⇑v : ℝ → ℝ) w) * Real.exp (-w / 2))
          = c₁ * (∫ w, (⇑u : ℝ → ℝ) w * Real.exp (-w / 2))
            - c₂ * (∫ w, (⇑v : ℝ → ℝ) w * Real.exp (-w / 2))
      rw [hexp, MeasureTheory.integral_sub (hiu.const_mul _) (hiv.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [key]
    ring
  · set g : ℝ → ℝ :=
      fun w => poleMoment (⇑v) * (⇑u : ℝ → ℝ) w - poleMoment (⇑u) * (⇑v : ℝ → ℝ) w with hg
    have hwg : IsWindow x g :=
      ⟨(contDiff_const.mul u.contDiff).sub (contDiff_const.mul v.contDiff),
        fun w => by rw [hg]; simp only; rw [u.neg w, v.neg w],
        fun w hw => by rw [hg]; simp only; rw [hwu.support w hw, hwv.support w hw]; ring⟩
    have hpt : g (Real.log x / 12) = poleMoment (⇑v) := by
      have h1 : (⇑u : ℝ → ℝ) (Real.log x / 12) = 1 := u.one_of_mem_closedBall (by
        show Real.log x / 12 ∈ Metric.closedBall (0 : ℝ) (Real.log x / 8)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith)
      have h2 : (⇑v : ℝ → ℝ) (Real.log x / 12) = 0 := v.zero_of_le_dist (by
        show Real.log x / 16 ≤ dist (Real.log x / 12) (0 : ℝ)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      rw [hg]; simp only; rw [h1, h2]; ring
    have hcont : Continuous (fun w => g w ^ 2) := (hwg.smooth.continuous).pow 2
    have hcs : HasCompactSupport (fun w => g w ^ 2) :=
      (PairGramExpansion.isWindow_hasCompactSupport hwg).comp_left (g := fun t : ℝ => t ^ 2)
        (by simp)
    have hne : (fun w => g w ^ 2) (Real.log x / 12) ≠ 0 := by
      simp only [hpt]
      exact pow_ne_zero 2 (ne_of_gt hMv)
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcont hcs
      (fun w => sq_nonneg _) hne

/-- **The pole square is invisible to the infimum.** At every level there is a window on which
the Rayleigh quotient is exactly `(E(g) + C_x(g))/‖g‖² − κ(x)` with the pole term contributing
`0`. Hence no floor of the form "retain `2M₀(g)²`" can improve `groundEnergy x` by any positive
amount: the brief's first route is void, and this is the reason both existing floors discard
that term. -/
theorem groundEnergy_le_poleFree_quotient {x : ℝ} (hx : 1 < x) :
    ∃ g : ℝ → ℝ, IsWindow x g ∧ 0 < mass g ∧ poleMoment g = 0 ∧
      groundEnergy x ≤ (levyEnergy g + combEnergy x g) / mass g - GroundState.kappa x := by
  obtain ⟨g, hg, hpole, hmpos⟩ := exists_window_poleMoment_zero hx
  refine ⟨g, hg, hmpos, hpole, ?_⟩
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have hE : GroundState.energy x g = levyEnergy g + combEnergy x g := by
    unfold GroundState.energy; rw [hpole]; ring
  have hsplit : weilForm x g / mass g
      = (levyEnergy g + combEnergy x g) / mass g - GroundState.kappa x := by
    rw [hW, hE, sub_div, mul_div_assoc, div_self hmpos.ne', mul_one]
  rw [← hsplit]
  exact groundEnergy_le hx hg hmpos.ne'

#print axioms RHClose.GroundEnergyFloor.jump
#print axioms RHClose.GroundEnergyFloor.jump_eq
#print axioms RHClose.GroundEnergyFloor.jump_mul_le
#print axioms RHClose.GroundEnergyFloor.mass_sub_autocorr_ge
#print axioms RHClose.GroundEnergyFloor.levyTerm_zero_ge_shift
#print axioms RHClose.GroundEnergyFloor.groundEnergy_ge_shiftFloor
#print axioms RHClose.GroundEnergyFloor.shiftFloor_one
#print axioms RHClose.GroundEnergyFloor.groundEnergy_ge_logSquareFloor
#print axioms RHClose.GroundEnergyFloor.groundEnergy_ge_shiftFloor_exp_sixteen
#print axioms RHClose.GroundEnergyFloor.levyFloor_lt_shiftFloor_exp_sixteen
#print axioms RHClose.GroundEnergyFloor.combMass_pos
#print axioms RHClose.GroundEnergyFloor.logSquareFloor_neg
#print axioms RHClose.GroundEnergyFloor.exists_window_poleMoment_zero
#print axioms RHClose.GroundEnergyFloor.groundEnergy_le_poleFree_quotient

end

end RHClose.GroundEnergyFloor
