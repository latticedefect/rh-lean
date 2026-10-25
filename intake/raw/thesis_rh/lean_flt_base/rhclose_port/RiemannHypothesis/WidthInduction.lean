import RiemannHypothesis.FlankStep
import RiemannHypothesis.StabilityBand
import RiemannHypothesis.TheSwing
import RiemannHypothesis.Phi4Scalar

/-!
# WidthInduction — the width induction close

The width induction close: a certified base on (1, x₀] plus the flank step at every rung of a
geometric width ladder gives Stability at every width, hence RH. The percolation shape — family
indexed by the width, first member certified, step proved once. 2026-09-02.

## The rebuild rule, discharged (terms shown)

Stood on directly, not reproved: `RiemannHypothesis/FlankStep.lean` (read whole) —
`RiemannHypothesis.isWindow_mono`, `RiemannHypothesis.weilForm_eq_of_isWindow_le`,
`RiemannHypothesis.stability_step` and **`RiemannHypothesis.stability_step_of_exists`**
(line 200), whose `hex` block is copied verbatim below as `StepCondition`; `RiemannHypothesis/
WeilForm.lean` (read whole) — `RiemannHypothesis.IsWindow`, `RiemannHypothesis.weilForm`,
`RiemannHypothesis.StabilityHypothesis`; `RiemannHypothesis/TheSwing.lean` (read whole) —
`RiemannHypothesis.TheSwing.stability_iff_rh`; `RiemannHypothesis/Zeros.lean` (read whole) —
`RiemannHypothesis.RiemannHypothesis`, `RiemannHypothesis.IsNontrivialZero`; `RiemannHypothesis/
StabilityBand.lean` (read whole) — `RiemannHypothesis.StabilityBand.HeadCertificate` and
**`RiemannHypothesis.StabilityBand.stability_band_of_certificate'`** (the general-`x₁` band
theorem, reused as the base-range supplier); `RiemannHypothesis/Phi4Scalar.lean` (read whole) —
`RiemannHypothesis.Phi4Scalar.levelForm`; `RiemannHypothesis/BrandtTowerWitness.lean` (read
whole, pulled in transitively by `Phi4Scalar`) — `RiemannHypothesis.BrandtTowerWitness.
BrandtLevel`; `RiemannHypothesis/TowerLimit.lean` (read whole) —
`RiemannHypothesis.TowerLimit.TowerLimitIdentity`,
`RiemannHypothesis.TowerLimit.stability_of_tower_limit`.

Every name resolved above is reused verbatim, none reproved: the induction shape itself
(`StabilityAt`, `rung`, `stabilityAt_rung`, `stabilityAt_of_le`) is the only new content of this
file, and it is pure bookkeeping over the corpus's own `stability_step_of_exists` /
`isWindow_mono` / `weilForm_eq_of_isWindow_le`.

**New-content search (terms shown).** `grep -rn "StabilityAt\|StepCondition\|WidthInduction\|
\brung\b" RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd` — 0 hits anywhere in the tree
before this file (confirmed new). Mathlib: the geometric-growth witness is
`pow_unbounded_of_one_lt : ∀ (x : α), 1 < y → ∃ n, x < y ^ n`
(`Mathlib.Algebra.Order.Archimedean.Basic`, found via `lean_loogle`), used in `exists_rung_ge`;
`one_le_pow₀` (`Mathlib.Algebra.Order.GroupWithZero.Basic`) and `div_lt_iff₀`
(`Mathlib.Algebra.Order.GroupWithZero.Basic`) supply the two remaining monotonicity/algebra
facts. No sphere-packing analogue exists for a geometric width ladder over the Weil form (the
packing corpus has no notion of "window level" at all — confirmed absent by the same grep, run
also over `SpherePacking`).

## Tier

Every declaration below is theorem-grade: pure trio (`propext, Classical.choice, Quot.sound`),
no `sorry`, no new `axiom`. Additive only — no existing file is touched.
-/

set_option maxHeartbeats 400000

namespace RiemannHypothesis.WidthInduction

/-! ## Stability at one width, and the step condition -/

/-- Stability at one width. -/
def StabilityAt (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

/-- The step condition from `x₁` to `x₂`: exactly the `hex` block of
`FlankStep.stability_step_of_exists` (`RiemannHypothesis.stability_step_of_exists`), copied
verbatim. -/
def StepCondition (x₁ x₂ : ℝ) : Prop :=
  ∃ χ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ w, χ (-w) = χ w) ∧
      (∀ w, Real.log x₁ / 2 < |w| → χ w = 0) ∧ (∀ w, |w| ≤ Real.log x₁ / 4 → χ w = 1)) ∧
    (∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w))) ∧
    (∀ g : ℝ → ℝ, IsWindow x₂ g →
      PairGram.weilFormBilinear x₂ (fun w => g w * χ w) (fun w => g w * (1 - χ w)) ^ 2
        ≤ weilForm x₂ (fun w => g w * χ w) * weilForm x₂ (fun w => g w * (1 - χ w)))

/-! ## The rung ladder -/

/-- The rung ladder `x₀ · c^n`. -/
noncomputable def rung (x₀ c : ℝ) (n : ℕ) : ℝ := x₀ * c ^ n

theorem rung_zero (x₀ c : ℝ) : rung x₀ c 0 = x₀ := by
  unfold rung; simp

theorem rung_succ (x₀ c : ℝ) (n : ℕ) : rung x₀ c (n + 1) = rung x₀ c n * c := by
  unfold rung; rw [pow_succ]; ring

theorem rung_mono {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 1 ≤ c) (n : ℕ) :
    rung x₀ c n ≤ rung x₀ c (n + 1) := by
  have hcpos : (0 : ℝ) ≤ c := by linarith
  have hrn : (0 : ℝ) ≤ rung x₀ c n := by
    unfold rung; positivity
  have hfin : 0 ≤ rung x₀ c n * (c - 1) := mul_nonneg hrn (by linarith)
  rw [rung_succ]
  nlinarith [hfin]

theorem rung_gt_one {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 ≤ c) (n : ℕ) : 1 < rung x₀ c n := by
  unfold rung
  have hcn : (1 : ℝ) ≤ c ^ n := one_le_pow₀ hc
  nlinarith

theorem exists_rung_ge {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 1 < c) (y : ℝ) :
    ∃ n : ℕ, y ≤ rung x₀ c n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / x₀) hc
  refine ⟨n, ?_⟩
  have h2 : y < c ^ n * x₀ := (div_lt_iff₀ hx₀).mp hn
  unfold rung
  rw [mul_comm]
  exact h2.le

/-! ## Stability climbs the ladder, and descends below any stable width -/

/-- Stability climbs the ladder. -/
theorem stabilityAt_rung {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 ≤ c) (hbase : StabilityAt x₀)
    (hstep : ∀ n, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))) :
    ∀ n, StabilityAt (rung x₀ c n) := by
  have hx₀' : (0 : ℝ) < x₀ := by linarith
  intro n
  induction n with
  | zero => rw [rung_zero]; exact hbase
  | succ n ih =>
      have hx₁ : 1 < rung x₀ c n := rung_gt_one hx₀ hc n
      have h12 : rung x₀ c n ≤ rung x₀ c (n + 1) := rung_mono hx₀' hc n
      exact stability_step_of_exists hx₁ h12 ih (hstep n)

/-- Stability descends from a rung to every width below it. -/
theorem stabilityAt_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (hy : StabilityAt y) :
    StabilityAt x := by
  intro g hg
  have hgy : IsWindow y g := isWindow_mono hx hxy hg
  have hWy : 0 ≤ weilForm y g := hy g hgy
  rwa [weilForm_eq_of_isWindow_le hx hxy hg] at hWy

/-! ## Base + step ⟹ Stability everywhere ⟹ RH -/

/-- **Base + step ⟹ Stability everywhere.** -/
theorem stabilityHypothesis_of_base_and_step {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c)
    (hbase : ∀ x, 1 < x → x ≤ x₀ → StabilityAt x)
    (hstep : ∀ n, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))) :
    StabilityHypothesis := by
  intro x hx g hg
  have hbase₀ : StabilityAt x₀ := hbase x₀ hx₀ le_rfl
  have hladder : ∀ n, StabilityAt (rung x₀ c n) := stabilityAt_rung hx₀ hc.le hbase₀ hstep
  obtain ⟨n, hn⟩ := exists_rung_ge (lt_trans one_pos hx₀) hc x
  exact stabilityAt_of_le hx hn (hladder n) g hg

/-- **Base + step ⟹ RH.** -/
theorem rh_of_base_and_step {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c)
    (hbase : ∀ x, 1 < x → x ≤ x₀ → StabilityAt x)
    (hstep : ∀ n, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  TheSwing.stability_iff_rh.mp (stabilityHypothesis_of_base_and_step hx₀ hc hbase hstep)

/-- **Certificate + step ⟹ RH**: the base discharged by a head certificate. -/
theorem rh_of_certificate_and_step {x₀ c T : ℝ} (hx₀ : 1 < x₀) (hT : 0 < T)
    (hcert : StabilityBand.HeadCertificate x₀ T) (hc : 1 < c)
    (hstep : ∀ n, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  rh_of_base_and_step hx₀ hc (StabilityBand.stability_band_of_certificate' hx₀ hT hcert) hstep

/-! ## The level identity with the width as the tower (H-283) -/

/-- **The level identity with the width as the tower** (H-283): the sequence index in
`Phi4Scalar.rh_of_level_identity` is the rung, at a fixed level `bl` — the width `rung x₀ c n`
varies while the Brandt level itself is held fixed. -/
theorem rh_of_level_identity_width (bl : BrandtTowerWitness.BrandtLevel)
    (S : ℝ → (ℝ → ℝ) → ℝ) {x₀ c : ℝ} (hx₀ : 1 < x₀) (hc : 1 < c)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      (∀ n, 0 ≤ Phi4Scalar.levelForm bl S (rung x₀ c n) g) ∧
        Filter.Tendsto (fun n => Phi4Scalar.levelForm bl S (rung x₀ c n) g) Filter.atTop
          (nhds (weilForm x g))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 := by
  refine TheSwing.stability_iff_rh.mp (TowerLimit.stability_of_tower_limit ?_)
  intro x hx g hg
  obtain ⟨hnn, hlim⟩ := h x hx g hg
  exact ⟨fun n => Phi4Scalar.levelForm bl S (rung x₀ c n) g, hnn, hlim⟩

end RiemannHypothesis.WidthInduction
