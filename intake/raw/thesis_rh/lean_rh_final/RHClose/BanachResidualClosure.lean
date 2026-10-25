import RHClose.InvoluteQToP
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# BanachResidualClosure — a contraction route for the exact golden-prime gap

`InvoluteQToP.GoldenPrimeWaveResidualMatch` asks that, for every Pólya window,
the complete prime-wave Gram minus the already established analytic cutoff
residual tend to zero along all golden levels.  This file replaces that raw
limit with a checkable Banach-style sufficient condition: the absolute
discrepancy contracts at one uniform geometric rate `κ < 1` from one rung to
the next.

The theorem here does not assert the contraction estimate.  It proves that
such an estimate is exactly strong enough to discharge the existing residual
match and hence RH.  No Deligne-circle, Weil positivity, or RH hypothesis is
used in the reduction.
-/

namespace RHClose.BanachResidualClosure

open RHClose.InvoluteQToP

noncomputable section

/-- A real sequence whose absolute value contracts uniformly by `κ < 1`
converges to the unique fixed residual `0`. -/
theorem tendsto_zero_of_uniform_contraction
    (d : ℕ → ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hstep : ∀ k, |d (k + 1)| ≤ κ * |d k|) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, |d k| ≤ κ ^ k * |d 0| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          |d (k + 1)| ≤ κ * |d k| := hstep k
          _ ≤ κ * (κ ^ k * |d 0|) := mul_le_mul_of_nonneg_left ih hκ0
          _ = κ ^ (k + 1) * |d 0| := by rw [pow_succ]; ring
  have hgeom : Filter.Tendsto (fun k : ℕ => κ ^ k * |d 0|)
      Filter.atTop (nhds 0) :=
    by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const |d 0|
  have habs : Filter.Tendsto (fun k : ℕ => |d k|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => abs_nonneg (d k)) hbound hgeom
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

/-- The actual graph-to-analytic discrepancy at one golden rung. -/
def goldenPrimeWaveDiscrepancy {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (x : ℝ) (f : ℝ → ℝ)
    (inner : (k : ℕ) →
      RHClose.DeBruijnBudget.HeckeInnerProduct
        (G.tower (rung k)).toHeckeTower)
    (v : (k : ℕ) → Fin (G.height (rung k)) → ℝ)
    (c : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  primeWaveGram G (rung k) (inner k) (v k) (c k) -
    goldenPolyaCutoffResidual G rung x f k

/-- Banach replacement for `GoldenPrimeWaveResidualMatch`.

For each window, it asks for the same concrete finite data as the residual
match, plus one nonnegative `κ < 1` which contracts the *actual complete*
graph-to-Pólya discrepancy at every successive golden rung. -/
def GoldenPrimeWaveBanachMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k))
    Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ inner : (k : ℕ) →
        RHClose.DeBruijnBudget.HeckeInnerProduct
          (G.tower (rung k)).toHeckeTower,
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
    ∃ c : ℕ → ℕ → ℝ,
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
      ∀ k,
        |goldenPrimeWaveDiscrepancy G rung x f inner v c (k + 1)| ≤
          κ * |goldenPrimeWaveDiscrepancy G rung x f inner v c k|

/-- A uniform Banach contraction of the exact discrepancies supplies the
previously isolated vanishing-discrepancy limit. -/
theorem residualMatch_of_banachMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hbanach : GoldenPrimeWaveBanachMatch G rung) :
    GoldenPrimeWaveResidualMatch G rung := by
  rcases hbanach with ⟨hsurj, hlevels, hbanach⟩
  refine ⟨hsurj, hlevels, ?_⟩
  intro x hx f hf
  obtain ⟨inner, v, c, κ, hκ0, hκ1, hstep⟩ := hbanach x hx f hf
  refine ⟨inner, v, c, ?_⟩
  exact tendsto_zero_of_uniform_contraction
    (goldenPrimeWaveDiscrepancy G rung x f inner v c) hκ0 hκ1 hstep

/-- **Banach route to RH.** Once the complete golden-prime discrepancies are
uniformly contracting, the existing finite positivity and analytic cutoff
limit close RH. -/
theorem rh_of_golden_prime_wave_banachMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hbanach : GoldenPrimeWaveBanachMatch G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_prime_wave_residualMatch G rung p₀ i₀
    (residualMatch_of_banachMatch G rung hbanach)

/-! ## A literal Banach fixed-map formulation -/

/-- A genuine Banach-map supplier for the golden-prime discrepancy.

For each window, the successive finite discrepancies must be iterates of one
strict contraction `T : ℝ → ℝ`, and the analytic target `0` must be a fixed
point of `T`.  The latter condition identifies Banach's unique fixed point with
the required vanishing graph-to-analytic error; without it, a contraction could
converge to the wrong residual. -/
def GoldenPrimeWaveFixedPointMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k))
    Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ inner : (k : ℕ) →
        RHClose.DeBruijnBudget.HeckeInnerProduct
          (G.tower (rung k)).toHeckeTower,
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
    ∃ c : ℕ → ℕ → ℝ,
    ∃ K : NNReal, ∃ T : ℝ → ℝ,
      ContractingWith K T ∧ T 0 = 0 ∧
      ∀ k,
        goldenPrimeWaveDiscrepancy G rung x f inner v c (k + 1) =
          T (goldenPrimeWaveDiscrepancy G rung x f inner v c k)

/-- A literal contracting self-map with fixed point zero supplies the geometric
step estimate used by `GoldenPrimeWaveBanachMatch`. -/
theorem banachMatch_of_fixedPointMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hfixed : GoldenPrimeWaveFixedPointMatch G rung) :
    GoldenPrimeWaveBanachMatch G rung := by
  rcases hfixed with ⟨hsurj, hlevels, hfixed⟩
  refine ⟨hsurj, hlevels, ?_⟩
  intro x hx f hf
  obtain ⟨inner, v, c, K, T, hT, hT0, hiterate⟩ := hfixed x hx f hf
  refine ⟨inner, v, c, (K : ℝ), K.coe_nonneg, NNReal.coe_lt_one.2 hT.1, ?_⟩
  intro k
  rw [hiterate k]
  simpa only [Real.dist_eq, hT0, sub_zero] using
    hT.toLipschitzWith.dist_le_mul
      (goldenPrimeWaveDiscrepancy G rung x f inner v c k) 0

/-- **Literal Banach fixed-point route to RH.**  The remaining mathematical
task is now exactly to construct the level-transition map `T`, prove it is a
strict contraction, prove that the actual golden discrepancies are its
iterates, and prove that its fixed residual is zero. -/
theorem rh_of_golden_prime_wave_fixedPointMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hfixed : GoldenPrimeWaveFixedPointMatch G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_prime_wave_banachMatch G rung p₀ i₀
    (banachMatch_of_fixedPointMatch G rung hfixed)

/-! ## Complex-time Ricci scaling as the contraction supplier -/

/-- The exact interface suggested by a uniformly forward complex-time Ricci
flow.  `flowStep k` is the positive real complex-time increment from golden
rung `k` to `k+1`; covariance of the complete discrepancy says that it is
multiplied by the corresponding fiber-scale ratio `exp (-flowStep k)`.

The definition deliberately asks for covariance of the *whole* discrepancy,
not merely contraction of the geometric fiber or of the Pólya energy alone. -/
def GoldenPrimeWaveRicciScalingMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k))
    Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ inner : (k : ℕ) →
        RHClose.DeBruijnBudget.HeckeInnerProduct
          (G.tower (rung k)).toHeckeTower,
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
    ∃ c : ℕ → ℕ → ℝ,
    ∃ δ : ℝ, 0 < δ ∧
    ∃ flowStep : ℕ → ℝ,
      (∀ k, δ ≤ flowStep k) ∧
      ∀ k,
        goldenPrimeWaveDiscrepancy G rung x f inner v c (k + 1) =
          Real.exp (-flowStep k) *
            goldenPrimeWaveDiscrepancy G rung x f inner v c k

/-- A positive lower bound on every complex-time step turns exact Ricci-scale
covariance into the uniform Banach factor `exp (-δ) < 1`. -/
theorem banachMatch_of_ricciScalingMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hricci : GoldenPrimeWaveRicciScalingMatch G rung) :
    GoldenPrimeWaveBanachMatch G rung := by
  rcases hricci with ⟨hsurj, hlevels, hricci⟩
  refine ⟨hsurj, hlevels, ?_⟩
  intro x hx f hf
  obtain ⟨inner, v, c, δ, hδ, flowStep, hstepLower, hcov⟩ := hricci x hx f hf
  refine ⟨inner, v, c, Real.exp (-δ), (Real.exp_pos _).le, ?_, ?_⟩
  · simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (neg_neg_of_pos hδ))
  · intro k
    rw [hcov k, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (hstepLower k)))
      (abs_nonneg _)

/-- **Complex-time Ricci/Banach route to RH.**  It suffices to prove uniform
positive complex-time advance and exact scale covariance of the actual
golden-prime graph-to-Pólya discrepancy. -/
theorem rh_of_golden_prime_wave_ricciScalingMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hricci : GoldenPrimeWaveRicciScalingMatch G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_prime_wave_banachMatch G rung p₀ i₀
    (banachMatch_of_ricciScalingMatch G rung hricci)

end

end RHClose.BanachResidualClosure
