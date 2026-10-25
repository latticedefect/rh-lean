/-
# KappaNoncollapsing — the ground-state energy as an infimum of Rayleigh quotients,
# and κ-non-collapsing along a width ladder

2026-09-02. The physics reading of the residual (thesis §15.10, Perelman/Lee–Yang
dictionary): the ground-state energy of the Weil form at width `x` is the infimum of
the Rayleigh quotient `W_x(g)/‖g‖²` over nonzero windows at level `x`. Stability at `x`
is exactly its nonnegativity. It is antitone in `x` (windows nest — a narrower window
is also a wider one, so the infimum over the bigger class can only fall). Its
positivity at every rung of the width ladder is the **κ-non-collapsing** statement of
the width flow: the ground state never collapses to zero as the window inflates. The
measured law is `λ_min(x) ≈ C·e^{−αx}` (ledger: `e^{−2πx}`; the fit
`10^{−5(x−1.5)}`). A lower bound of that shape at every width is `TheClose.
StepClosure`'s content and is RH — this file does not attempt that bound; it only
builds the ground-state-energy object and shows what nonnegativity/positivity of it
(as a hypothesis) buys.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or
has REDUCED what you are about to build. Before any build, derivation, or agent
dispatch: (1) search the corpus under MATHEMATICAL names (not our project names — the
nomenclature differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search. Absence
claims require an exhaustive SHOWN search (terms listed). THE THIRD CORPUS: our own
sibling namespaces — `ClassicalRH/` (incl. `Confluence/`), `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` under `lean_rh_final` — are corpora under the SAME rule.
Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "groundEnergy|rayleighSet|
KappaNoncollapsing|KappaLaw" RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd` — 0
hits anywhere in the tree before this file (confirmed new). `grep -rln "Rayleigh|
rayleigh|groundState|GroundState|infRQ" SpherePacking` — 0 hits (confirmed absence in
the vendored corpus; it carries no notion of a ground-state energy or an infimum of
Rayleigh quotients at all, matching `SpectralBridge.lean`'s own standing audit that the
corpus has no eigenvalue min–max theory of any kind). The house idiom this file stands
on for an infimum of Rayleigh quotients as an `sInf` over an explicit set is
`RiemannHypothesis/SpectralBridge.lean` lines 152–158 (`infRQ`, built as
`sInf {q | ∃ x ∈ V, x ≠ 0 ∧ q = rq T x}`) together with its boundedness lemmas
(`infRQ_set_bddBelow`, lines 179–182, the exact `⟨bound, by rintro q ⟨x, -, hx, rfl⟩;
…⟩` shape copied below for `rayleighSet_bddBelow`). Mathlib's own reduction for the
nonempty witness is `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`
(`Mathlib/MeasureTheory/Integral/Bochner/Set.lean:978`, top-level, not under
`namespace MeasureTheory` — checked by locating the enclosing `namespace`/`end` pairs):
a continuous, compactly-supported, nonnegative function nonzero at one point has
strictly positive integral, applied to `g²` for the same `ContDiffBump` window
`WeilForm.exists_window` (`RiemannHypothesis/WeilForm.lean:186-198`) already builds,
with `ContDiffBump.pos_of_mem_ball` supplying the nonzero point.

## The five corpus files this file stands on (read whole, reused verbatim, none
## reproved)

* `RiemannHypothesis/GroundState.lean` — `GroundState.kappa`, `GroundState.energy`,
  `GroundState.energy_nonneg` (`2M₀² + E + C_x ≥ 0`, every term nonnegative), and
  `GroundState.weilForm_eq_energy_sub` (`weilForm x g = energy x g − kappa x · ∫ g²`).
* `RiemannHypothesis/WeilForm.lean` — `IsWindow`, `weilForm`, `StabilityHypothesis`,
  and the `ContDiffBump` construction of `exists_window` (radii `log x / 8, log x / 4`),
  whose shape `rayleighSet_nonempty` below reruns to expose the concrete window and
  prove its mass nonzero (`exists_window` itself only returns the existential, so it
  cannot supply that).
* `RiemannHypothesis/FlankStep.lean` — `isWindow_mono`, `weilForm_eq_of_isWindow_le`
  (level monotonicity of the window class and of the Weil form on a narrower window),
  used for `groundEnergy_antitone`.
* `RiemannHypothesis/WidthInduction.lean` — `StabilityAt`, `rung`, `exists_rung_ge`.
* `RiemannHypothesis/TheClose.lean` — `stability_unconditional_band` (the certificate-
  and Sage-free base region), and, transitively, `RiemannHypothesis/TheSwing.lean`
  line 153 — `stability_iff_rh` (`StabilityHypothesis ↔ RiemannHypothesis`, the price).

## What is proved here (pure trio, no `sorry`, additive — no existing file touched)

* `mass`, `rayleighSet`, `groundEnergy` — the ground-state energy as `sInf` of the
  Rayleigh-quotient set at level `x`, exactly the `SpectralBridge.infRQ` idiom.
* `mass_nonneg`, `rayleighSet_bddBelow`, `rayleighSet_nonempty`, `groundEnergy_le` —
  the boundedness/witness package the `sInf` needs to be well-behaved.
* `stabilityAt_iff_groundEnergy_nonneg` — Stability at one width is exactly
  nonnegativity of the ground-state energy there (the mass-zero window is handled
  directly from `GroundState.energy_nonneg`, since it never enters `rayleighSet`).
* `groundEnergy_antitone` — the ground state falls (or holds) as the window inflates.
* `stabilityHypothesis_iff_groundEnergy_nonneg` — Stability itself, i.e. RH, is exactly
  nonnegativity of `groundEnergy` at every level.
* `KappaNoncollapsing`, `stabilityHypothesis_of_kappa`, `rh_of_kappa` — the named
  κ-non-collapsing hypothesis on a geometric ladder and what it buys: RH.
* `KappaLaw`, `rh_of_kappaLaw` — the measured decay law `λ_min(x) ≥ C·e^{−αx}`, stated
  as a hypothesis, and what it buys: RH (strictly weaker a hypothesis to carry than
  `KappaNoncollapsing`, since `C·e^{−αx} > 0` already forces every term positive).
* `groundEnergy_nonneg_of_rh` — the converse direction: RH gives nonnegativity (not
  positivity, not any decay rate) of the ground state at every level, from
  `stability_iff_rh.mpr`. `kappaLaw_of_rh` is **not attempted**, per the task brief:
  RH gives `groundEnergy x ≥ 0` only; no strict positivity or decay rate is implied by
  RH alone, so no such converse for `KappaLaw` is claimed.
* `groundEnergy_nonneg_of_unconditional_band` — on `TheClose.
  stability_unconditional_band`'s certificate-free range the ground state is `≥ 0`
  (**not** `> 0`; the band theorem itself only supplies nonnegativity of the Weil form,
  so that is the honest content transported here).

## Tier

Theorem-grade: every declaration below is pure trio (`propext, Classical.choice,
Quot.sound`), no `sorry`, no new `axiom`. Additive only.
-/
import RiemannHypothesis.GroundState
import RiemannHypothesis.FlankStep
import RiemannHypothesis.TheClose
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option maxHeartbeats 400000

namespace RiemannHypothesis.KappaNoncollapsing

open MeasureTheory

/-! ## The L² mass of a window, the Rayleigh set at level `x`, and the ground-state
energy -/

/-- The L² mass of a window. -/
noncomputable def mass (g : ℝ → ℝ) : ℝ := ∫ w, g w ^ 2

/-- The Rayleigh set at level `x`: the Weil-form-over-mass quotient, ranged over
nonzero-mass windows at that level. -/
def rayleighSet (x : ℝ) : Set ℝ :=
  {q | ∃ g : ℝ → ℝ, IsWindow x g ∧ mass g ≠ 0 ∧ q = weilForm x g / mass g}

/-- **The ground-state energy** `λ_min(x)`: the infimum of the Rayleigh quotient over
nonzero windows at level `x`. -/
noncomputable def groundEnergy (x : ℝ) : ℝ := sInf (rayleighSet x)

/-! ## Boundedness and the witness package -/

theorem mass_nonneg (g : ℝ → ℝ) : 0 ≤ mass g :=
  MeasureTheory.integral_nonneg fun w => sq_nonneg (g w)

/-- Every Rayleigh quotient at level `x` is bounded below by `−κ(x)`: from
`GroundState.weilForm_eq_energy_sub`, `W/mass = energy/mass − κ(x) ≥ −κ(x)` since
`energy ≥ 0` and `mass > 0`. -/
theorem rayleighSet_bddBelow {x : ℝ} (hx : 1 < x) : BddBelow (rayleighSet x) :=
  ⟨-(GroundState.kappa x), by
    rintro q ⟨g, hg, hm, rfl⟩
    have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
    have heng : 0 ≤ GroundState.energy x g := GroundState.energy_nonneg hx hg
    have hweil : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
      GroundState.weilForm_eq_energy_sub hx hg
    have hsplit : weilForm x g / mass g
        = GroundState.energy x g / mass g - GroundState.kappa x := by
      rw [hweil, sub_div, mul_div_assoc, div_self hmpos.ne', mul_one]
    rw [hsplit]
    have hqnn := div_nonneg heng hmpos.le
    linarith⟩

/-- The window class at level `x` contains a function with nonzero mass: the same
`ContDiffBump` `WeilForm.exists_window` builds (radii `log x / 8, log x / 4`), whose
square is continuous, compactly supported, nonnegative and nonzero at `0`
(`ContDiffBump.pos_of_mem_ball`), so its integral is strictly positive
(`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`, Mathlib). -/
theorem rayleighSet_nonempty {x : ℝ} (hx : 1 < x) : (rayleighSet x).Nonempty := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hrin : (0 : ℝ) < Real.log x / 8 := by linarith
  have hlt : Real.log x / 8 < Real.log x / 4 := by linarith
  set f : ContDiffBump (0 : ℝ) := ⟨Real.log x / 8, Real.log x / 4, hrin, hlt⟩ with hf
  have hwin : IsWindow x (⇑f) := ⟨f.contDiff, f.neg, fun w hw => by
    refine f.zero_of_le_dist ?_
    show Real.log x / 4 ≤ dist w (0 : ℝ)
    rw [Real.dist_eq, sub_zero]
    linarith⟩
  have hf0pos : 0 < f 0 := f.pos_of_mem_ball (by
    show (0 : ℝ) ∈ Metric.ball (0 : ℝ) (Real.log x / 4)
    rw [Metric.mem_ball, dist_self]
    linarith)
  have hcomp : HasCompactSupport (⇑f) := f.hasCompactSupport
  have heq : (fun w => (⇑f : ℝ → ℝ) w ^ 2) = (⇑f) * (⇑f) := by
    funext w; rw [Pi.mul_apply, sq]
  have hcomp2 : HasCompactSupport (fun w => (⇑f : ℝ → ℝ) w ^ 2) := by
    rw [heq]; exact hcomp.mul_right
  have hmass_pos : 0 < mass (⇑f) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (f.continuous.pow 2) hcomp2 (fun w => sq_nonneg _) (pow_ne_zero 2 hf0pos.ne')
  exact ⟨weilForm x (⇑f) / mass (⇑f), (⇑f), hwin, hmass_pos.ne', rfl⟩

theorem groundEnergy_le {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hm : mass g ≠ 0) : groundEnergy x ≤ weilForm x g / mass g :=
  csInf_le (rayleighSet_bddBelow hx) ⟨g, hg, hm, rfl⟩

/-! ## Stability at one width is nonnegativity of the ground state there -/

theorem stabilityAt_iff_groundEnergy_nonneg {x : ℝ} (hx : 1 < x) :
    WidthInduction.StabilityAt x ↔ 0 ≤ groundEnergy x := by
  constructor
  · intro hstab
    refine le_csInf (rayleighSet_nonempty hx) ?_
    rintro q ⟨g, hg, hm, rfl⟩
    have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
    exact div_nonneg (hstab g hg) hmpos.le
  · intro hge g hg
    by_cases hm : mass g = 0
    · have hweil : weilForm x g = GroundState.energy x g - GroundState.kappa x * mass g :=
        GroundState.weilForm_eq_energy_sub hx hg
      rw [hm, mul_zero, sub_zero] at hweil
      rw [hweil]
      exact GroundState.energy_nonneg hx hg
    · have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
      have hnn : 0 ≤ weilForm x g / mass g := le_trans hge (groundEnergy_le hx hg hm)
      have hzc : (0 : ℝ) * mass g ≤ weilForm x g := (le_div_iff₀ hmpos).mp hnn
      simpa using hzc

/-! ## Antitonicity: the ground state falls (or holds) as the window inflates -/

theorem groundEnergy_antitone {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h12 : x₁ ≤ x₂) :
    groundEnergy x₂ ≤ groundEnergy x₁ := by
  have hx₂ : 1 < x₂ := lt_of_lt_of_le hx₁ h12
  refine csInf_le_csInf (rayleighSet_bddBelow hx₂) (rayleighSet_nonempty hx₁) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  exact ⟨g, isWindow_mono hx₁ h12 hg, hm, by rw [weilForm_eq_of_isWindow_le hx₁ h12 hg]⟩

/-! ## Stability itself — i.e. RH — is nonnegativity of the ground state everywhere -/

theorem stabilityHypothesis_iff_groundEnergy_nonneg :
    StabilityHypothesis ↔ ∀ x : ℝ, 1 < x → 0 ≤ groundEnergy x := by
  constructor
  · intro h x hx
    exact (stabilityAt_iff_groundEnergy_nonneg hx).mp (h x hx)
  · intro h x hx g hg
    exact (stabilityAt_iff_groundEnergy_nonneg hx).mpr (h x hx) g hg

/-! ## κ-non-collapsing on a ladder -/

-- the file carries the library's own name by design (matches `Zeros.lean`'s
-- `RiemannHypothesis.RiemannHypothesis` precedent)
set_option linter.dupNamespace false in
/-- **κ-non-collapsing on a ladder.** The ground-state energy stays strictly positive
at every rung of the geometric width ladder `x₀ · c^n`: the width flow never collapses
the ground state to zero. -/
def KappaNoncollapsing (x₀ c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < groundEnergy (WidthInduction.rung x₀ c n)

theorem stabilityHypothesis_of_kappa {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c)
    (h : KappaNoncollapsing x₀ c) : StabilityHypothesis := by
  rw [stabilityHypothesis_iff_groundEnergy_nonneg]
  intro x hx
  obtain ⟨n, hn⟩ := WidthInduction.exists_rung_ge (lt_trans one_pos hx₀) hc x
  have hanti := groundEnergy_antitone hx hn
  have hpos := h n
  linarith

theorem rh_of_kappa {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c) (h : KappaNoncollapsing x₀ c) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  TheSwing.stability_iff_rh.mp (stabilityHypothesis_of_kappa hx₀ hc h)

/-! ## The decay law as a hypothesis -/

/-- **The decay law as a hypothesis**: `λ_min(x) ≥ C·e^{−αx}` (the measured shape,
ledger `e^{−2πx}`, fit `10^{−5(x−1.5)}`). -/
def KappaLaw (C α : ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → C * Real.exp (-(α * x)) ≤ groundEnergy x

theorem rh_of_kappaLaw {C : ℝ} (hC : 0 < C) (α : ℝ) (h : KappaLaw C α) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  apply TheSwing.stability_iff_rh.mp
  rw [stabilityHypothesis_iff_groundEnergy_nonneg]
  intro x hx
  exact le_trans (mul_pos hC (Real.exp_pos _)).le (h x hx)

/-! ## The converse direction: RH gives nonnegativity, nothing more -/

theorem groundEnergy_nonneg_of_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    0 ≤ groundEnergy x :=
  stabilityHypothesis_iff_groundEnergy_nonneg.mp (TheSwing.stability_iff_rh.mpr hRH) x hx

/-- On `TheClose.stability_unconditional_band`'s certificate-free range the ground
state is `≥ 0` — **not** `> 0`: the band theorem only supplies nonnegativity of the
Weil form there, so that is the honest content this transports. -/
theorem groundEnergy_nonneg_of_unconditional_band :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ x : ℝ, 1 < x → x < X₀ → 0 ≤ groundEnergy x := by
  obtain ⟨X₀, hX₀, hband⟩ := TheClose.stability_unconditional_band
  exact ⟨X₀, hX₀, fun x hx hxX₀ => (stabilityAt_iff_groundEnergy_nonneg hx).mp (hband x hx hxX₀)⟩

end RiemannHypothesis.KappaNoncollapsing
