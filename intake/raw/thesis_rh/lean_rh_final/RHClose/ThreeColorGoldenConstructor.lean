import RHClose.ThreeColorHalfClose
import RHClose.GoldenWaveShellBridge
import RHClose.KreinHeckeTwistedMoment

/-!
# ThreeColorGoldenConstructor -- the constructor of `ThreeColorHorizonLimits`

The target named by `CURRENT_GOLDEN_DEPENDENCY_AUDIT_2026-09-13.md`: the
golden prime wave family, its metric packet family, one window coefficient map,
and the color classes applied to the inner Hecke index, assembled into the
live terminal supplier `ThreeColorHorizonLimits`.

A color class multiplies the coherent coefficient by `(1 + eps chi)/2`.  The
colored complete trace square expands exactly as

`(1/4) (M(1) + 2 eps M(chi) + eps^2 N(chi))`,

where `M(chi)` is the twisted complete moment (killed by a Krein swap) and
`N(chi)` is the trace square of the `chi`-twisted wave.  Each color half is
therefore exactly `M(chi) = 0` together with `N(chi) = M(1)`.  The constructor
takes those two finite identities per color and the two continuum limits as
its inputs.
-/

namespace RHClose.ThreeColorGoldenConstructor

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenMetricTraceTransport
open RHClose.GoldenWaveShellBridge
open RHClose.KreinHeckeTwistedMoment
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.ThreeColorHalfClose

noncomputable section

/-- Binary color class `(1 + eps chi)/2` applied to a coefficient on the inner
Hecke index. -/
def colorSelect (eps : ℝ) (chi : ℕ → ℝ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 + eps * chi n) / 2 * c n

theorem waveTraceProduct_comm {H p : ℕ} (S : InvolutedHeckeTower H p)
    (m n : ℕ) : waveTraceProduct S m n = waveTraceProduct S n m := by
  unfold waveTraceProduct
  exact Matrix.trace_mul_comm _ _

theorem coherentHorizonCoefficient_colorSelect (p : ℕ) (eps : ℝ)
    (chi c : ℕ → ℝ) (n : ℕ) :
    coherentHorizonCoefficient p (colorSelect eps chi c) n =
      (1 + eps * chi n) / 2 * coherentHorizonCoefficient p c n := by
  unfold coherentHorizonCoefficient forwardHorizonCoefficient
    reflectedHorizonCoefficient colorSelect
  ring

/-- **Color expansion of the coherent trace square.** -/
theorem coherentHorizonTraceSquare_colorSelect {H p : ℕ}
    (S : InvolutedHeckeTower H p) (eps : ℝ) (chi c : ℕ → ℝ) :
    coherentHorizonTraceSquare S (colorSelect eps chi c) =
      (1 / 4 : ℝ) *
        (twistedTraceMoment S (Finset.Ico 1 p)
            (coherentHorizonCoefficient p c) (fun _ ↦ 1) +
          2 * eps * twistedTraceMoment S (Finset.Ico 1 p)
            (coherentHorizonCoefficient p c) chi +
          eps ^ 2 * twistedTraceMoment S (Finset.Ico 1 p)
            (fun n ↦ chi n * coherentHorizonCoefficient p c n) (fun _ ↦ 1)) := by
  have hsym :
      ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          chi n * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n) =
        ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          chi m * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [waveTraceProduct_comm S n m]
    ring
  have hlhs : coherentHorizonTraceSquare S (colorSelect eps chi c) =
      ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        ((1 / 4 : ℝ) * (1 * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n)) +
          (1 / 4 : ℝ) * eps * (chi m * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n)) +
          (1 / 4 : ℝ) * eps * (chi n * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n)) +
          (1 / 4 : ℝ) * eps ^ 2 *
            (1 * (chi m * coherentHorizonCoefficient p c m *
              (chi n * coherentHorizonCoefficient p c n) *
                waveTraceProduct S m n))) := by
    unfold coherentHorizonTraceSquare
    rw [trace_completeHeckeOperator_sq]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coherentHorizonCoefficient_colorSelect,
      coherentHorizonCoefficient_colorSelect]
    ring
  have hM : 2 * eps * twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) chi =
        eps * (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          chi m * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n)) +
        eps * (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          chi n * (coherentHorizonCoefficient p c m *
            coherentHorizonCoefficient p c n * waveTraceProduct S m n)) := by
    simp only [twistedTraceMoment]
    rw [hsym]
    ring
  rw [hlhs, hM]
  simp only [twistedTraceMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **One color half.**  With `eps^2 = 1`, restricting the complete wave to a
color class halves its coherent trace square exactly when the twisted moment
vanishes and the twisted wave keeps the trace square. -/
theorem coherentHorizonTraceSquare_colorSelect_eq_half {H p : ℕ}
    (S : InvolutedHeckeTower H p) {eps : ℝ} {chi : ℕ → ℝ} (c : ℕ → ℝ)
    (heps : eps ^ 2 = 1)
    (htwist : twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) chi = 0)
    (hcross : twistedTraceMoment S (Finset.Ico 1 p)
        (fun n ↦ chi n * coherentHorizonCoefficient p c n) (fun _ ↦ 1) =
      twistedTraceMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p c) (fun _ ↦ 1)) :
    coherentHorizonTraceSquare S (colorSelect eps chi c) =
      (1 / 2 : ℝ) * coherentHorizonTraceSquare S c := by
  have h1 : twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) (fun _ ↦ 1) =
        coherentHorizonTraceSquare S c := by
    rw [twistedTraceMoment_one]
    rfl
  rw [coherentHorizonTraceSquare_colorSelect, htwist, hcross, heps, h1]
  ring

/-- The live three-color supplier from the golden packet family, one window
coefficient map, the two finite color identities per color, and the two
continuum limits. -/
def threeColorHorizonLimits_of_goldenPackets
    {Level : Type*} {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O) (rung : ℕ → Level)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    {eps2 eps3 : ℝ} (chi2 chi3 : ℕ → ℝ)
    (heps2 : eps2 ^ 2 = 1) (heps3 : eps3 ^ 2 = 1)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (htwist2 : ∀ x f k, twistedTraceMoment (G.tower (rung k))
      (Finset.Ico 1 (G.levelPrime (rung k)))
      (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k)) chi2 = 0)
    (hcross2 : ∀ x f k, twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (fun n ↦ chi2 n *
          coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k) n)
        (fun _ ↦ 1) =
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        (fun _ ↦ 1))
    (htwist3 : ∀ x f k, twistedTraceMoment (G.tower (rung k))
      (Finset.Ico 1 (G.levelPrime (rung k)))
      (coherentHorizonCoefficient (G.levelPrime (rung k))
        (colorSelect eps2 chi2 (window x f k))) chi3 = 0)
    (hcross3 : ∀ x f k, twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (fun n ↦ chi3 n * coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k)) n)
        (fun _ ↦ 1) =
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k)))
        (fun _ ↦ 1))
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (window x f k)) atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k))
        (T.metric (rung k))
        (colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))))
        atTop (nhds (polyaWeightedEnergy f))) :
    ThreeColorHorizonLimits G rung where
  metric k := T.metric (rung k)
  coefficient x f k :=
    colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))
  fullColorMoment x f k :=
    coherentHorizonTraceSquare (G.tower (rung k)) (window x f k)
  firstColorMoment x f k :=
    coherentHorizonTraceSquare (G.tower (rung k))
      (colorSelect eps2 chi2 (window x f k))
  levelPrime_tendsto := hlevels
  fullColorMoment_tendsto := hfull
  firstColor_half := fun x _ f _ k ↦
    coherentHorizonTraceSquare_colorSelect_eq_half (G.tower (rung k))
      (window x f k) heps2 (htwist2 x f k) (hcross2 x f k)
  secondColor_half := fun x _ f _ k ↦
    coherentHorizonTraceSquare_colorSelect_eq_half (G.tower (rung k))
      (colorSelect eps2 chi2 (window x f k)) heps3 (htwist3 x f k)
      (hcross3 x f k)
  orientationEnergy_tendsto := henergy

/-! ## The asymptotic supplier: color errors as twisted and cross-class moments -/

/-- The complete trace pairing between the `chi = +1` and `chi = -1` classes. -/
def crossClassMoment {H p : ℕ} (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient chi : ℕ → ℝ) : ℝ :=
  ∑ m ∈ support, ∑ n ∈ support,
    ((1 + chi m) / 2) * ((1 - chi n) / 2) *
      (coefficient m * coefficient n * waveTraceProduct S m n)

/-- Twisting the complete wave by `chi` changes its trace square by minus four
times the cross-class pairing. -/
theorem twistedWave_sub_eq_neg_four_crossClass {H p : ℕ}
    (S : InvolutedHeckeTower H p) (s : Finset ℕ) (b chi : ℕ → ℝ) :
    twistedTraceMoment S s (fun n ↦ chi n * b n) (fun _ ↦ 1) -
        twistedTraceMoment S s b (fun _ ↦ 1) =
      -4 * crossClassMoment S s b chi := by
  have hswap : crossClassMoment S s b chi =
      ∑ m ∈ s, ∑ n ∈ s, ((1 - chi m) / 2) * ((1 + chi n) / 2) *
        (b m * b n * waveTraceProduct S m n) := by
    unfold crossClassMoment
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [waveTraceProduct_comm S n m]
    ring
  have hsplit : twistedTraceMoment S s (fun n ↦ chi n * b n) (fun _ ↦ 1) -
        twistedTraceMoment S s b (fun _ ↦ 1) =
      -2 * crossClassMoment S s b chi +
        -2 * ∑ m ∈ s, ∑ n ∈ s, ((1 - chi m) / 2) * ((1 + chi n) / 2) *
          (b m * b n * waveTraceProduct S m n) := by
    unfold twistedTraceMoment crossClassMoment
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsplit, ← hswap]
  ring

/-- **Exact color error.**  With `eps^2 = 1`, the colored coherent trace minus
half the uncolored one is half the signed twisted moment minus the cross-class
pairing. -/
theorem coherentHorizonTraceSquare_colorSelect_sub_half {H p : ℕ}
    (S : InvolutedHeckeTower H p) {eps : ℝ} {chi : ℕ → ℝ} (c : ℕ → ℝ)
    (heps : eps ^ 2 = 1) :
    coherentHorizonTraceSquare S (colorSelect eps chi c) -
        (1 / 2 : ℝ) * coherentHorizonTraceSquare S c =
      (1 / 2 : ℝ) * eps * twistedTraceMoment S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p c) chi -
        crossClassMoment S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p c) chi := by
  have h1 : twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) (fun _ ↦ 1) =
        coherentHorizonTraceSquare S c := by
    rw [twistedTraceMoment_one]
    rfl
  have hx := twistedWave_sub_eq_neg_four_crossClass S (Finset.Ico 1 p)
    (coherentHorizonCoefficient p c) chi
  rw [coherentHorizonTraceSquare_colorSelect, heps, ← h1]
  linarith

/-- A sequence dominated in absolute value by a null sequence is null; this is
how the Krein pairing-defect bound feeds a twisted-moment limit. -/
theorem tendsto_zero_of_abs_le {M D : ℕ → ℝ} (hle : ∀ k, |M k| ≤ D k)
    (hD : Tendsto D atTop (nhds 0)) : Tendsto M atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using hle k) hD

/-- The live asymptotic three-color supplier from the golden packet family.
Its color inputs are exactly the vanishing of the two twisted complete moments
and the two cross-class pairings. -/
def asymptoticThreeColorHorizonLimits_of_goldenPackets
    {Level : Type*} {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O) (rung : ℕ → Level)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    {eps2 eps3 : ℝ} (chi2 chi3 : ℕ → ℝ)
    (heps2 : eps2 ^ 2 = 1) (heps3 : eps3 ^ 2 = 1)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (htwist2 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        chi2) atTop (nhds 0))
    (hcross2 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ crossClassMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        chi2) atTop (nhds 0))
    (htwist3 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k))) chi3) atTop (nhds 0))
    (hcross3 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ crossClassMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k))) chi3) atTop (nhds 0))
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (window x f k)) atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k))
        (T.metric (rung k))
        (colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))))
        atTop (nhds (polyaWeightedEnergy f))) :
    AsymptoticThreeColorHorizonLimits G rung where
  metric k := T.metric (rung k)
  coefficient x f k :=
    colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))
  fullColorMoment x f k :=
    coherentHorizonTraceSquare (G.tower (rung k)) (window x f k)
  firstColorMoment x f k :=
    coherentHorizonTraceSquare (G.tower (rung k))
      (colorSelect eps2 chi2 (window x f k))
  levelPrime_tendsto := hlevels
  fullColorMoment_tendsto := hfull
  firstColor_error_tendsto := by
    intro x hx f hf
    show Tendsto (fun k ↦
      coherentHorizonTraceSquare (G.tower (rung k))
          (colorSelect eps2 chi2 (window x f k)) -
        (1 / 2 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (window x f k)) atTop (nhds 0)
    have hfun := funext fun k ↦
      coherentHorizonTraceSquare_colorSelect_sub_half (G.tower (rung k))
        (chi := chi2) (window x f k) heps2
    rw [hfun]
    have hlim := ((htwist2 x hx f hf).const_mul ((1 / 2 : ℝ) * eps2)).sub
      (hcross2 x hx f hf)
    simp only [mul_zero, sub_zero] at hlim
    exact hlim
  secondColor_error_tendsto := by
    intro x hx f hf
    show Tendsto (fun k ↦
      coherentHorizonTraceSquare (G.tower (rung k))
          (colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))) -
        (1 / 2 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (colorSelect eps2 chi2 (window x f k))) atTop (nhds 0)
    have hfun := funext fun k ↦
      coherentHorizonTraceSquare_colorSelect_sub_half (G.tower (rung k))
        (chi := chi3) (colorSelect eps2 chi2 (window x f k)) heps3
    rw [hfun]
    have hlim := ((htwist3 x hx f hf).const_mul ((1 / 2 : ℝ) * eps3)).sub
      (hcross3 x hx f hf)
    simp only [mul_zero, sub_zero] at hlim
    exact hlim
  orientationEnergy_tendsto := henergy

/-- **RH from the golden packet family** through the live asymptotic
three-color consumer. -/
theorem riemannHypothesis_of_goldenPackets
    {Level : Type*} {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily O) (rung : ℕ → Level)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    {eps2 eps3 : ℝ} (chi2 chi3 : ℕ → ℝ)
    (heps2 : eps2 ^ 2 = 1) (heps3 : eps3 ^ 2 = 1)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (htwist2 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        chi2) atTop (nhds 0))
    (hcross2 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ crossClassMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        chi2) atTop (nhds 0))
    (htwist3 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k))) chi3) atTop (nhds 0))
    (hcross3 : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ crossClassMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps2 chi2 (window x f k))) chi3) atTop (nhds 0))
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (window x f k)) atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k))
        (T.metric (rung k))
        (colorSelect eps3 chi3 (colorSelect eps2 chi2 (window x f k))))
        atTop (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_asymptoticThreeColorHorizonLimits G rung
    (asymptoticThreeColorHorizonLimits_of_goldenPackets G rung T window chi2 chi3
      heps2 heps3 hlevels htwist2 hcross2 htwist3 hcross3 hfull henergy)

#print axioms waveTraceProduct_comm
#print axioms coherentHorizonCoefficient_colorSelect
#print axioms coherentHorizonTraceSquare_colorSelect
#print axioms coherentHorizonTraceSquare_colorSelect_eq_half
#print axioms threeColorHorizonLimits_of_goldenPackets
#print axioms twistedWave_sub_eq_neg_four_crossClass
#print axioms coherentHorizonTraceSquare_colorSelect_sub_half
#print axioms tendsto_zero_of_abs_le
#print axioms asymptoticThreeColorHorizonLimits_of_goldenPackets
#print axioms riemannHypothesis_of_goldenPackets

end

end RHClose.ThreeColorGoldenConstructor
