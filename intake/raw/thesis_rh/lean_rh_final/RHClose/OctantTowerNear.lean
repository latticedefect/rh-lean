import RHClose.OctantRealizationConverse
import PrimeNumberTheoremAnd.Consequences

/-!
# OctantTowerNear -- near-horizon prime teeth supply `hnear`

`OctantRealizationConverse.riemannHypothesis_of_octantStrictGap` assumes

`hnear : ∀ r > 1/8, ∀ᶠ k, ∃ a, 0 < coherent a ∧ energy a ≤ r · 4 · coherent a`.

A single prime tooth `q < P` (coefficient `δ_q`) has, with `u = log(P/q)`,

* `a₊(u)² + a₋(u)² = 1` and `a₊(u)·a₋(u) = 1/(2 cosh(u/2))`;
* `energy(δ_q) = tr(T_q²)` and `coherent(δ_q) = (1 + 1/cosh(u/2)) · tr(T_q²)`;
* `tr(T_q²) = tr(T_{q²}) + q·H > 0` when `H ≥ 1`.

So `energy/(4·coherent) = 1/(4(1 + sech(u/2)))`, which tends to `1/8` as
`u → 0`.  The prime number theorem (`prime_between`) supplies, at every large
level, a prime `q` with `P/q` as close to `1` as required.
-/

namespace RHClose.OctantTowerNear

open Filter Matrix
open scoped Topology BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GlobalWaveTraceEnergy

noncomputable section

/-- The coefficient of a single tooth. -/
def toothCoefficient (q : ℕ) (n : ℕ) : ℝ := if n = q then 1 else 0

/-- `a₊(u)² + a₋(u)² = 1`. -/
theorem horizonAmplitude_sq_add (u : ℝ) :
    forwardHorizonAmplitude u ^ 2 + reflectedHorizonAmplitude u ^ 2 = 1 := by
  unfold forwardHorizonAmplitude reflectedHorizonAmplitude
  have hc : (0 : ℝ) ≤ 2 * Real.cosh (u / 2) := by positivity
  have hcne : (2 : ℝ) * Real.cosh (u / 2) ≠ 0 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt hc, ← add_div]
  have h1 : Real.exp (u / 4) ^ 2 = Real.exp (u / 2) := by
    rw [pow_two, ← Real.exp_add, show u / 4 + u / 4 = u / 2 by ring]
  have h2 : Real.exp (-u / 4) ^ 2 = Real.exp (-(u / 2)) := by
    rw [pow_two, ← Real.exp_add, show -u / 4 + -u / 4 = -(u / 2) by ring]
  rw [h1, h2]
  have hcosh : Real.exp (u / 2) + Real.exp (-(u / 2)) = 2 * Real.cosh (u / 2) := by
    rw [Real.cosh_eq]; ring
  rw [hcosh]
  field_simp

/-- `(a₊(u) + a₋(u))² = 1 + 1/cosh(u/2)`. -/
theorem horizonAmplitude_add_sq (u : ℝ) :
    (forwardHorizonAmplitude u + reflectedHorizonAmplitude u) ^ 2 =
      1 + 1 / Real.cosh (u / 2) := by
  have hsq := horizonAmplitude_sq_add u
  have hc : (0 : ℝ) ≤ 2 * Real.cosh (u / 2) := by positivity
  have hab : forwardHorizonAmplitude u * reflectedHorizonAmplitude u =
      1 / (2 * Real.cosh (u / 2)) := by
    unfold forwardHorizonAmplitude reflectedHorizonAmplitude
    rw [div_mul_div_comm, ← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero,
      Real.mul_self_sqrt hc]
  have hexpand : (forwardHorizonAmplitude u + reflectedHorizonAmplitude u) ^ 2 =
      forwardHorizonAmplitude u ^ 2 + reflectedHorizonAmplitude u ^ 2 +
        2 * (forwardHorizonAmplitude u * reflectedHorizonAmplitude u) := by ring
  rw [hexpand, hsq, hab]
  have hcpos : (0 : ℝ) < Real.cosh (u / 2) := Real.cosh_pos _
  field_simp

/-- The coherent trace square of a single tooth. -/
theorem coherentHorizonTraceSquare_tooth {H p : ℕ} (S : InvolutedHeckeTower H p)
    {q : ℕ} (hq : q ∈ Finset.Ico 1 p) :
    coherentHorizonTraceSquare S (toothCoefficient q) =
      (forwardHorizonAmplitude (horizonDistance p q) +
          reflectedHorizonAmplitude (horizonDistance p q)) ^ 2 *
        waveTraceProduct S q q := by
  unfold RHClose.GoldenHorizonTraceClose.coherentHorizonTraceSquare
  rw [RHClose.CompleteWaveTraceStitch.trace_completeHeckeOperator_sq]
  have hcoeff : ∀ n, RHClose.CompleteWaveTraceStitch.coherentHorizonCoefficient p
      (toothCoefficient q) n =
      if n = q then
        forwardHorizonAmplitude (horizonDistance p q) +
          reflectedHorizonAmplitude (horizonDistance p q)
      else 0 := by
    intro n
    unfold RHClose.CompleteWaveTraceStitch.coherentHorizonCoefficient
      RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient
      RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient
      toothCoefficient
    by_cases h : n = q <;> simp [h]
  simp_rw [hcoeff]
  rw [Finset.sum_eq_single_of_mem q hq]
  · rw [Finset.sum_eq_single_of_mem q hq]
    · rw [if_pos rfl]; ring
    · intro n _ hne
      simp [hne]
  · intro m _ hme
    simp [hme]

/-- The orientation energy of a single tooth. -/
theorem horizonOrientationEnergy_tooth {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) {q : ℕ} (hq : q ∈ Finset.Ico 1 p) :
    horizonOrientationEnergy S M (toothCoefficient q) =
      (forwardHorizonAmplitude (horizonDistance p q) ^ 2 +
          reflectedHorizonAmplitude (horizonDistance p q) ^ 2) *
        waveTraceProduct S q q := by
  have hbase : ∀ psi : Fin H → ℝ,
      RHClose.InvolutedBornWave.completeHeckeWave S (Finset.Ico 1 p) (toothCoefficient q) psi =
        RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ psi := by
    intro psi
    unfold RHClose.InvolutedBornWave.completeHeckeWave
    rw [Finset.sum_eq_single_of_mem q hq]
    · unfold toothCoefficient; rw [if_pos rfl, one_smul]
    · intro n _ hne
      unfold toothCoefficient; rw [if_neg hne, zero_smul]
  have htrace :
      (∑ i, RHClose.GlobalBornSquareChannel.weightedNormSquare
        (fun j ↦ 1 / M.weight j)
        (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ eichlerCoordinate M i)) =
      waveTraceProduct S q q := by
    have h1 := RHClose.CompleteWaveTraceStitch.sum_completeWave_photonLoad_eq_traceProductGram
      S M (Finset.Ico 1 p) (toothCoefficient q)
    simp_rw [RHClose.GlobalBornSquareChannel.weightedPhotonLoad_eq_weightedNormSquare,
      hbase] at h1
    rw [h1]
    rw [Finset.sum_eq_single_of_mem q hq]
    · rw [Finset.sum_eq_single_of_mem q hq]
      · unfold toothCoefficient; simp
      · intro n _ hne
        unfold toothCoefficient; simp [hne]
    · intro m _ hme
      unfold toothCoefficient; simp [hme]
  have hfwd : ∀ psi : Fin H → ℝ,
      RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S (toothCoefficient q) psi =
        forwardHorizonAmplitude (horizonDistance p q) •
          (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ psi) := by
    intro psi
    unfold RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave
      RHClose.InvolutedBornWave.completeHeckeWave
    rw [Finset.sum_eq_single_of_mem q hq]
    · unfold RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient toothCoefficient
      rw [if_pos rfl, mul_one]
    · intro n _ hne
      unfold RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient toothCoefficient
      rw [if_neg hne, mul_zero, zero_smul]
  have hrefl : ∀ psi : Fin H → ℝ,
      RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S (toothCoefficient q) psi =
        reflectedHorizonAmplitude (horizonDistance p q) •
          (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ psi) := by
    intro psi
    unfold RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave
      RHClose.InvolutedBornWave.completeHeckeWave
    rw [Finset.sum_eq_single_of_mem q hq]
    · unfold RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient toothCoefficient
      rw [if_pos rfl, mul_one]
    · intro n _ hne
      unfold RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient toothCoefficient
      rw [if_neg hne, mul_zero, zero_smul]
  unfold RHClose.GoldenHorizonTraceClose.horizonOrientationEnergy
  simp_rw [hfwd, hrefl, RHClose.OctantRealizationConverse.weightedNormSquare_smul]
  have hcombine : ∀ i, forwardHorizonAmplitude (horizonDistance p q) ^ 2 *
        RHClose.GlobalBornSquareChannel.weightedNormSquare (fun j ↦ 1 / M.weight j)
          (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ eichlerCoordinate M i) +
      reflectedHorizonAmplitude (horizonDistance p q) ^ 2 *
        RHClose.GlobalBornSquareChannel.weightedNormSquare (fun j ↦ 1 / M.weight j)
          (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ eichlerCoordinate M i) =
      (forwardHorizonAmplitude (horizonDistance p q) ^ 2 +
          reflectedHorizonAmplitude (horizonDistance p q) ^ 2) *
        RHClose.GlobalBornSquareChannel.weightedNormSquare (fun j ↦ 1 / M.weight j)
          (RHClose.InvolutedBornWave.realHeckeMatrix S q *ᵥ eichlerCoordinate M i) := by
    intro i; ring
  simp_rw [hcombine]
  rw [← Finset.mul_sum, htrace]

/-- A prime tooth below the level has positive trace square once the Brandt
module is nonzero. -/
theorem waveTraceProduct_prime_pos {H p : ℕ} (S : InvolutedHeckeTower H p)
    {q : ℕ} (hq : Nat.Prime q) (hqp : q < p) (hH : 0 < H) :
    0 < waveTraceProduct S q q := by
  have hgood : ¬ q ∣ p := by
    intro hdvd
    rcases S.level_prime.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact hq.ne_one h1
    · exact (ne_of_lt hqp) h2
  rw [RHClose.CompleteWaveTraceStitch.waveTraceProduct_prime_sq S q hq hgood]
  have htrnn : 0 ≤ RHClose.InvoluteQToP.waveTrace S (q ^ 2) := by
    unfold RHClose.InvoluteQToP.waveTrace
    have hint : (0 : ℤ) ≤ (S.toHeckeTower.T (q ^ 2)).trace := by
      unfold Matrix.trace Matrix.diag
      exact Finset.sum_nonneg fun i _ => S.toHeckeTower.nonneg (q ^ 2) i i
    exact_mod_cast hint
  have hqHpos : 0 < (q : ℝ) * H := by
    have hq2 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hHR : (0 : ℝ) < H := by exact_mod_cast hH
    exact mul_pos hq2 hHR
  linarith

/-- **`hnear` along any cofinal tower with nonzero modules.** -/
theorem hnear_of_cofinal
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hH : ∀ᶠ k in atTop, 0 < G.height (rung k)) :
    ∀ r : ℝ, 1 / 8 < r → ∀ᶠ k in atTop, ∃ a : ℕ → ℝ,
      0 < coherentHorizonTraceSquare (G.tower (rung k)) a ∧
        horizonOrientationEnergy (G.tower (rung k)) (metric k) a ≤
          r * (4 * coherentHorizonTraceSquare (G.tower (rung k)) a) := by
  intro r hr
  have hr0 : (0 : ℝ) < r := lt_trans (by norm_num) hr
  have hr14 : (0 : ℝ) < 16 - 2 / r := by
    rw [sub_pos, div_lt_iff₀ hr0]
    linarith [hr]
  set u1 : ℝ := Real.sqrt (16 - 2 / r) with hu1_def
  have hu1pos : 0 < u1 := Real.sqrt_pos.mpr hr14
  set u0 : ℝ := min 1 u1 with hu0_def
  have hu0pos : 0 < u0 := lt_min one_pos hu1pos
  have hu0leu1 : u0 ≤ u1 := min_le_right _ _
  have hbound : ∀ u : ℝ, 0 ≤ u → u ≤ u0 → 1 ≤ 4 * r * (1 + 1 / Real.cosh (u / 2)) := by
    intro u hu0nn hule
    have huu1 : u ≤ u1 := le_trans hule hu0leu1
    have h1 : u * u ≤ u1 * u1 := mul_self_le_mul_self hu0nn huu1
    have h2 : u ^ 2 ≤ u1 ^ 2 := by rw [pow_two, pow_two]; exact h1
    have h3 : u1 ^ 2 = 16 - 2 / r := Real.sq_sqrt hr14.le
    have husq : u ^ 2 ≤ 16 - 2 / r := h3 ▸ h2
    have hru2 : r * u ^ 2 ≤ 16 * r - 2 := by
      have hm := mul_le_mul_of_nonneg_left husq hr0.le
      have heq : r * (16 - 2 / r) = 16 * r - 2 := by
        have hrne : r ≠ 0 := hr0.ne'
        field_simp
      linarith [hm, heq]
    have hcoshle : Real.cosh (u / 2) ≤ Real.exp (u ^ 2 / 8) := by
      have hc := Real.cosh_le_exp_half_sq (u / 2)
      have heq : (u / 2) ^ 2 / 2 = u ^ 2 / 8 := by ring
      rwa [heq] at hc
    have hexple : Real.exp (-(u ^ 2 / 8)) ≤ 1 / Real.cosh (u / 2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.cosh_pos _) hcoshle
    have hexplin : 1 - u ^ 2 / 8 ≤ Real.exp (-(u ^ 2 / 8)) := by
      have hae := Real.add_one_le_exp (-(u ^ 2 / 8))
      linarith [hae]
    have hcoshlb : 1 - u ^ 2 / 8 ≤ 1 / Real.cosh (u / 2) := le_trans hexplin hexple
    have hstep : 4 * r * (1 - u ^ 2 / 8) ≤ 4 * r * (1 / Real.cosh (u / 2)) :=
      mul_le_mul_of_nonneg_left hcoshlb (by linarith [hr0])
    nlinarith [hstep, hru2]
  set ε : ℝ := Real.exp u0 - 1 with hε_def
  have hε0 : 0 < ε := by
    have h := Real.exp_lt_exp.mpr hu0pos
    rw [Real.exp_zero] at h
    linarith [h]
  have h1eps : (0 : ℝ) < 1 + ε := by linarith [hε0]
  have hPcast : Tendsto (fun k ↦ (G.levelPrime (rung k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlevels
  have hxk : Tendsto (fun k ↦ (G.levelPrime (rung k) : ℝ) / (1 + ε)) atTop atTop :=
    hPcast.atTop_div_const h1eps
  have hev_prime : ∀ᶠ k in atTop, ∃ q : ℕ, Nat.Prime q ∧
      (G.levelPrime (rung k) : ℝ) / (1 + ε) < (q : ℝ) ∧
        (q : ℝ) < (1 + ε) * ((G.levelPrime (rung k) : ℝ) / (1 + ε)) :=
    hxk.eventually (prime_between hε0)
  filter_upwards [hev_prime, hH] with k hk hHk
  obtain ⟨q, hqprime, hq_lb, hq_ub⟩ := hk
  have heq2 : (1 + ε) * ((G.levelPrime (rung k) : ℝ) / (1 + ε)) =
      (G.levelPrime (rung k) : ℝ) := by
    have hεne : (1 : ℝ) + ε ≠ 0 := h1eps.ne'
    field_simp
  rw [heq2] at hq_ub
  have hqltP : q < G.levelPrime (rung k) := by exact_mod_cast hq_ub
  have hqpos : 0 < q := hqprime.pos
  have hqmem : q ∈ Finset.Ico 1 (G.levelPrime (rung k)) := Finset.mem_Ico.mpr ⟨hqpos, hqltP⟩
  set u : ℝ := horizonDistance (G.levelPrime (rung k)) q with hu_def
  have hu_pos : 0 < u := horizonDistance_pos hqpos hqltP
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hPlt : (G.levelPrime (rung k) : ℝ) < (q : ℝ) * (1 + ε) :=
    (div_lt_iff₀ h1eps).mp hq_lb
  have hPq_lt : (G.levelPrime (rung k) : ℝ) / (q : ℝ) < 1 + ε := by
    rw [div_lt_iff₀ hqR]
    linarith [hPlt]
  have hPQpos : (0 : ℝ) < (G.levelPrime (rung k) : ℝ) / (q : ℝ) :=
    div_pos (by exact_mod_cast (lt_trans hqpos hqltP)) hqR
  have hulog : u < Real.log (1 + ε) := by
    rw [hu_def]
    exact Real.log_lt_log hPQpos hPq_lt
  have hlogeps : Real.log (1 + ε) = u0 := by
    rw [show (1 : ℝ) + ε = Real.exp u0 by rw [hε_def]; ring]
    exact Real.log_exp u0
  have hult : u < u0 := hlogeps ▸ hulog
  have hcoh := coherentHorizonTraceSquare_tooth (G.tower (rung k)) hqmem
  have hen := horizonOrientationEnergy_tooth (G.tower (rung k)) (metric k) hqmem
  have hcoh2 : coherentHorizonTraceSquare (G.tower (rung k)) (toothCoefficient q) =
      (1 + 1 / Real.cosh (u / 2)) * waveTraceProduct (G.tower (rung k)) q q := by
    rw [hcoh, horizonAmplitude_add_sq]
  have hen2 : horizonOrientationEnergy (G.tower (rung k)) (metric k) (toothCoefficient q) =
      waveTraceProduct (G.tower (rung k)) q q := by
    rw [hen, horizonAmplitude_sq_add, one_mul]
  have htpos : 0 < waveTraceProduct (G.tower (rung k)) q q :=
    waveTraceProduct_prime_pos (G.tower (rung k)) hqprime hqltP hHk
  refine ⟨toothCoefficient q, ?_, ?_⟩
  · rw [hcoh2]
    have hpos1 : 0 < 1 + 1 / Real.cosh (u / 2) := by
      have := Real.cosh_pos (u / 2)
      positivity
    exact mul_pos hpos1 htpos
  · rw [hen2, hcoh2]
    have hb := hbound u hu_pos.le hult.le
    nlinarith [hb, htpos, mul_le_mul_of_nonneg_right hb htpos.le]

#print axioms horizonAmplitude_sq_add
#print axioms horizonAmplitude_add_sq
#print axioms coherentHorizonTraceSquare_tooth
#print axioms horizonOrientationEnergy_tooth
#print axioms waveTraceProduct_prime_pos
#print axioms hnear_of_cofinal

end

end RHClose.OctantTowerNear
