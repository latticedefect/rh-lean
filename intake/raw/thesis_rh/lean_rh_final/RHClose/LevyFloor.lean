/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.GroundEnergySequence
import RiemannHypothesis.LevyBilinear

/-!
# `RHClose.LevyFloor` — a POSITIVE floor under the Lévy jump energy

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## The mechanism, in one line

For a window `g` at width `x`, the autocorrelation VANISHES beyond the support
(`FlankStep.autocorr_eq_zero_of_lt`: `log x < u → autocorr g u = 0`). So on the tail `u > log x`
the Lévy integrand `‖g‖² − A_g(u)` is not merely nonnegative — it equals `‖g‖²` exactly. Integrating
the `n = 0` term over that tail alone gives

`levyTerm g 0 ≥ ∫_{u > log x} 2 e^{−u/2} ‖g‖² du = 4 ‖g‖² e^{−(log x)/2} = 4‖g‖² / √x`,

a strictly POSITIVE floor. Combined with `GroundState.energy_nonneg`'s other two terms this improves
`GroundEnergySequence.neg_kappa_le_groundEnergy` from `−κ(x)` to `4/√x − κ(x)`.

**Honest scope, recorded before the work.** This does NOT prove RH and is not close to it: `κ(x)` grows
like `4√x` while this floor falls like `4/√x`, so the bound stays negative and the gap is a factor of
`x`. Its value is that it is the first POSITIVE contribution to a lower bound on the ground energy, and
lower bounds of exactly this shape are what the proved door
`KappaNoncollapsing.rh_of_kappaLaw` / `GroundEnergySequence.rh_of_exp_lower_bound` consumes.
-/

namespace RHClose.LevyFloor

open RiemannHypothesis RiemannHypothesis.LevyEnergy RiemannHypothesis.KappaNoncollapsing
open MeasureTheory

noncomputable section

/-- `exp(-(log x)/2) = 1/√x` for `x > 0` (`Real.sqrt_eq_rpow` + `Real.rpow_def_of_pos`). -/
private theorem exp_neg_log_div_two {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2) * Real.log x) = 1 / Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx,
    eq_div_iff (Real.exp_ne_zero _), ← Real.exp_add]
  norm_num
  ring

/-- The `n`-th Lévy integrand is integrable on `(0, ∞)` for a window. -/
theorem integrable_levy_integrand {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    IntegrableOn
      (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u))
      (Set.Ioi (0 : ℝ)) :=
  integrableOn_levyIntegrand hx hg (b := 2 * (n : ℝ) + 1 / 2) (by positivity) (∫ w, g w ^ 2)

/-- **The tail is exact.** Beyond `log x` the autocorrelation vanishes, so the `n = 0` Lévy integrand
is exactly `2 e^{−u/2} ‖g‖²` there, and its integral over the tail is `4‖g‖² / √x`. -/
theorem tail_integral_eq {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ u in Set.Ioi (Real.log x),
        2 * Real.exp (-(2 * (0 : ℕ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)
      = 4 * (∫ w, g w ^ 2) / Real.sqrt x := by
  have hcongr : ∀ u ∈ Set.Ioi (Real.log x),
      2 * Real.exp (-(2 * (0 : ℕ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)
      = (2 * (∫ w, g w ^ 2)) * Real.exp (-(1 / 2) * u) := by
    intro u hu
    rw [autocorr_eq_zero_of_lt hg hu, sub_zero]
    have hExp : (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u) = -(1 / 2) * u := by push_cast; ring
    rw [hExp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) (Real.log x),
    exp_neg_log_div_two (by linarith)]
  ring

/-- **The positive floor on the `n = 0` Lévy term.** -/
theorem levyTerm_zero_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    4 * (∫ w, g w ^ 2) / Real.sqrt x ≤ levyTerm g 0 := by
  unfold levyTerm
  have hL : (0 : ℝ) < Real.log x := Real.log_pos hx
  have hfi := integrable_levy_integrand hx hg 0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u => 2 * Real.exp (-(2 * ((0 : ℕ) : ℝ) + 1 / 2) * u)
        * ((∫ w, g w ^ 2) - autocorr g u)) := by
    filter_upwards with u
    have := sq_sub_autocorr_nonneg x hx g hg u
    positivity
  have hst : Set.Ioi (Real.log x) ≤ᵐ[(volume : Measure ℝ)] Set.Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall (fun u hu => lt_trans hL hu)
  have hmono := setIntegral_mono_set hfi hnn hst
  rwa [tail_integral_eq hx hg] at hmono

/-- The Lévy series is summable for a window: the tail terms are dominated geometrically by
`2‖g‖² x^{−(2n+½)} / (2n+½)` since `x > 1`. -/
theorem summable_levyTerm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (fun n : ℕ => levyTerm g n) :=
  RiemannHypothesis.summable_levyTerm hx hg

/-- **The floor transfers to the whole jump energy**, since every term is nonnegative. -/
theorem levyEnergy_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    4 * (∫ w, g w ^ 2) / Real.sqrt x ≤ levyEnergy g := by
  unfold levyEnergy
  have hS := summable_levyTerm hx hg
  have h0 : levyTerm g 0 ≤ ∑' n, levyTerm g n :=
    hS.le_tsum 0 (fun i _ => levyTerm_nonneg x hx g hg i)
  linarith [levyTerm_zero_ge hx hg]

/-- **The improved unconditional lower bound on the ground energy**: `4/√x − κ(x) ≤ groundEnergy x`,
strengthening `GroundEnergySequence.neg_kappa_le_groundEnergy` by a strictly positive amount at every
width. -/
theorem groundEnergy_ge_levyFloor {x : ℝ} (hx : 1 < x) :
    4 / Real.sqrt x - GroundState.kappa x ≤ groundEnergy x := by
  refine le_csInf (rayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hW : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
    GroundState.weilForm_eq_energy_sub hx hg
  have hlevy : 4 * (∫ w, g w ^ 2) / Real.sqrt x ≤ levyEnergy g := levyEnergy_ge hx hg
  have hmass : mass g = ∫ w, g w ^ 2 := rfl
  have hEnergy : 4 * mass g / Real.sqrt x ≤ GroundState.energy x g := by
    have hpole : (0 : ℝ) ≤ 2 * poleMoment g ^ 2 := by positivity
    have hcomb : 0 ≤ combEnergy x g := combEnergy_nonneg x hx g hg
    unfold GroundState.energy
    rw [hmass]
    linarith
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  rw [hW, le_div_iff₀ hmpos]
  have : 4 / Real.sqrt x * mass g = 4 * mass g / Real.sqrt x := by ring
  linarith [this ▸ hEnergy]

/-! ## The comb-discarding cap — why THIS route cannot reach zero

Tom, 2026-09-04: "there should be repeating structure or a flip at some point, you can't just compress
forever, hence the prime and the 0, the flip." The record measured exactly that (`proof.md`
2026-09-01c, P-255d, 30 digits): with the prime comb REMOVED the ground energy CROSSES ZERO between
`x = 2.2` (`+8.4e-4`) and `x = 2.3` (`−6.0e-4`) and keeps falling (`−0.24` at `x = 4`); with the comb
present it never crosses (`8.8e-5`, `6.3e-8`, `1.027e-12`, `1.446e-17` at `2.3, 3, 4, 5`). The primes
are what stops the flip at zero.

`groundEnergy_ge_levyFloor` above discards the comb — it uses only `combEnergy_nonneg`. The theorem
below shows that ANY bound of that shape is capped strictly below zero once the vacuum has failed, so
this route cannot close RH no matter how the archimedean part is sharpened. The cap is not a defect of
the Lévy estimate; it is the measured fact that the vacuum alone cannot pay `|k(0)| = 5.372`.
-/

/-- The **vacuum energy**: the two comb-free terms of `GroundState.energy`. -/
def vacuumEnergy (g : ℝ → ℝ) : ℝ := 2 * poleMoment g ^ 2 + levyEnergy g

/-- The energy splits exactly into vacuum plus comb. -/
theorem energy_eq_vacuum_add_comb (x : ℝ) (g : ℝ → ℝ) :
    GroundState.energy x g = vacuumEnergy g + combEnergy x g := by
  unfold GroundState.energy vacuumEnergy; ring

/-- **The comb-discarding cap.** Suppose a bound proves `V ≤ groundEnergy x` using only a vacuum
floor `V·‖g‖² ≤ vacuumEnergy g` together with `combEnergy ≥ 0` — that is exactly the shape of
`groundEnergy_ge_levyFloor`. If the vacuum has failed at width `x`, meaning the best such `V` cannot
reach `−k(0)` (measured: it cannot, for every `x ≥ 2.3`), then the resulting bound is at most
`−2·combMass x`, hence STRICTLY NEGATIVE. No sharpening of the archimedean side rescues it: the deficit
is `2S_x`, the entire prime mass that was thrown away. -/
theorem comb_discarding_cap {x V : ℝ} (hvac : V + archKernel 0 ≤ 0) :
    V - GroundState.kappa x ≤ -(2 * combMass x) := by
  unfold GroundState.kappa; linarith

/-- The cap is strictly negative at every width above 1, since the prime mass is positive there
(`Λ(2)/√2 > 0` already). So a comb-discarding bound can never certify `0 ≤ groundEnergy x`. -/
theorem comb_discarding_cap_neg {x V : ℝ} (hvac : V + archKernel 0 ≤ 0)
    (hS : 0 < combMass x) : V - GroundState.kappa x < 0 :=
  lt_of_le_of_lt (comb_discarding_cap hvac) (by linarith)

end

end RHClose.LevyFloor
