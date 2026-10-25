import RHClose.BrandtMassLink
import RHClose.OctantTowerNull

/-!
# BrandtSerreTrace -- equidistribution of Brandt traces in trace-square form

For a sequence of Brandt towers `S k` of prime levels `p k → ∞`, each satisfying the
Eichler trace formula (`EichlerTraceTower`), and any finitely supported coefficient,

`(12/(p − 1)) · tr(A_c²) → ∑_{m,n} c_m c_n massInner m n`.

The class-number part of every Brandt trace is bounded independently of the level
(`0 ≤ H_p(M) ≤ H(M)`), while the mass part is `(p−1)/12 · massInner`
(`BrandtMassLink`).  This is Serre's equidistribution of Hecke eigenvalues toward the
Plancherel measure, read on trace squares; the mass inner product is that Plancherel
form (`BrandtMassInner`: diagonal `σ₁(n)`, orthogonal elements `T_{q^a} − T_{q^{a−2}}`).

Applied to the octant forms: for a fixed finite support, `u = log(p/n) → ∞`, so the
horizon amplitudes tend to `a₊ → 1`, `a₋ → 0`, and both the normalized coherent trace
square and the normalized orientation energy converge to the same mass form.  On any
fixed support the octant ratio tends to `1`; the octant factor lives only in the teeth
near the horizon.
-/

namespace RHClose.BrandtSerreTrace

open Filter
open scoped Topology BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.BrandtEichlerTrace
open RHClose.BrandtMassInner
open RHClose.BrandtMassLink

noncomputable section

/-- The Hurwitz class number is nonnegative. -/
theorem hurwitzClassNumber_nonneg (N : ℕ) : 0 ≤ hurwitzClassNumber N := by
  unfold hurwitzClassNumber
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact ite_nonneg (by unfold reducedFormWeight; split_ifs <;> norm_num) le_rfl

/-- The level weight is bounded by the class number, independently of the level. -/
theorem levelHurwitz_abs_le (p : ℕ) {M : ℕ} (hM : 0 < M) :
    |levelHurwitz p M| ≤ hurwitzClassNumber M := by
  unfold levelHurwitz
  rw [if_neg hM.ne']
  have hHnn : 0 ≤ hurwitzClassNumber M := hurwitzClassNumber_nonneg M
  have htri := jacobiSym.trichotomy (-(M : ℤ)) p
  have habs : |1 - (jacobiSym (-(M : ℤ)) p : ℚ)| ≤ 2 :=
    (by rcases htri with h | h | h <;> rw [h] <;> norm_num)
  rw [abs_div, abs_mul, abs_of_nonneg hHnn, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2),
    div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
  exact mul_le_mul_of_nonneg_left habs hHnn

/-- A level-independent bound for the class-number term. -/
def classBound (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
    if s ^ 2 < 4 * (N : ℤ) then ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0

theorem abs_classTerm_le (p N : ℕ) : |classTerm p N| ≤ classBound N := by
  unfold classTerm classBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro s _
  split_ifs with h
  · have h2 : ((s.natAbs : ℤ)) ^ 2 < 4 * (N : ℤ) := by rw [Int.natAbs_sq]; exact h
    have hlt : s.natAbs ^ 2 < 4 * N := by exact_mod_cast h2
    have hM : 0 < 4 * N - s.natAbs ^ 2 := by omega
    have hbound := levelHurwitz_abs_le p hM
    exact_mod_cast hbound
  · simp

/-- **Brandt–Serre equidistribution, trace-square form**, for coefficient sequences
converging on a fixed finite support. -/
theorem normalized_trace_sq_tendsto_mass
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (c : ℕ → ℕ → ℝ) (c₀ : ℕ → ℝ) (hc : ∀ n ∈ s, Tendsto (fun k ↦ c k n) atTop (nhds (c₀ n))) :
    Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) s (c k) *
          completeHeckeOperator (S k) s (c k)))
      atTop (nhds (∑ m ∈ s, ∑ n ∈ s, c₀ m * c₀ n * (massInner m n : ℝ))) := by
  classical
  -- the level denominator tends to infinity, hence the normalization tends to `0`.
  have hcast : Tendsto (fun k ↦ (pk k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hden : Tendsto (fun k ↦ (pk k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have hzero : Tendsto (fun k ↦ (12 : ℝ) / ((pk k : ℝ) - 1)) atTop (nhds 0) :=
    hden.const_div_atTop 12
  -- pointwise limit of the normalized wave-trace product, on a fixed pair of indices.
  have hInner : ∀ m ∈ s, ∀ n ∈ s,
      Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) * waveTraceProduct (S k) m n)
        atTop (nhds (massInner m n : ℝ)) := by
    intro m hm n hn
    have hm0 : 0 < m := hs m hm
    have hn0 : 0 < n := hs n hn
    set C : ℝ := ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classBound (m * n / d ^ 2) with hCdef
    have hCbound : ∀ p : ℕ,
        |∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm p (m * n / d ^ 2)| ≤ C := by
      intro p
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro d _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_left (abs_classTerm_le p (m * n / d ^ 2)) (Nat.cast_nonneg d)
    have htail : Tendsto
        (fun k ↦ 12 / ((pk k : ℝ) - 1) *
          ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm (pk k) (m * n / d ^ 2))
        atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun k ↦ |12 / ((pk k : ℝ) - 1)| * C) ?_ ?_
      · intro k
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hCbound (pk k)) (abs_nonneg _)
      · simpa using hzero.abs.mul_const C
    have heq : ∀ᶠ k in atTop, 12 / ((pk k : ℝ) - 1) * waveTraceProduct (S k) m n =
        (massInner m n : ℝ) + 12 / ((pk k : ℝ) - 1) *
          ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm (pk k) (m * n / d ^ 2) := by
      filter_upwards [hp.eventually_gt_atTop m, hp.eventually_gt_atTop n] with k hkm hkn
      have hmp : Nat.Coprime m (pk k) :=
        ((S k).level_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm0 hkm)).symm
      have hnp : Nat.Coprime n (pk k) :=
        ((S k).level_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn0 hkn)).symm
      have hpk1 : (pk k : ℝ) - 1 ≠ 0 := by
        have h2 : 2 ≤ pk k := by omega
        have h2' : (2 : ℝ) ≤ (pk k : ℝ) := by exact_mod_cast h2
        have : (0 : ℝ) < (pk k : ℝ) - 1 := by linarith
        exact this.ne'
      rw [waveTraceProduct_eq_massInner_add_class (S k) (hE k) hm0 hn0 hmp hnp, mul_add]
      congr 1
      field_simp
    refine Tendsto.congr' (heq.mono fun k h => h.symm) ?_
    simpa using (tendsto_const_nhds (x := (massInner m n : ℝ))).add htail
  -- assemble the double finite sum.
  have hSum : Tendsto (fun k ↦ ∑ m ∈ s, ∑ n ∈ s,
      c k m * c k n * (12 / ((pk k : ℝ) - 1) * waveTraceProduct (S k) m n))
      atTop (nhds (∑ m ∈ s, ∑ n ∈ s, c₀ m * c₀ n * (massInner m n : ℝ))) := by
    apply tendsto_finset_sum
    intro m hm
    apply tendsto_finset_sum
    intro n hn
    exact ((hc m hm).mul (hc n hn)).mul (hInner m hm n hn)
  have hFeq : (fun k ↦ 12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) s (c k) *
          completeHeckeOperator (S k) s (c k))) =
      (fun k ↦ ∑ m ∈ s, ∑ n ∈ s,
        c k m * c k n * (12 / ((pk k : ℝ) - 1) * waveTraceProduct (S k) m n)) := by
    funext k
    rw [trace_completeHeckeOperator_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hFeq]
  exact hSum

/-- The forward horizon amplitude in logistic form: `1/sqrt(1 + exp(-u))`. -/
theorem forwardHorizonAmplitude_eq (u : ℝ) :
    forwardHorizonAmplitude u = 1 / Real.sqrt (1 + Real.exp (-u)) := by
  unfold forwardHorizonAmplitude
  rw [Real.cosh_eq]
  have h1 : (2 : ℝ) * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) =
      Real.exp (u / 2) * (1 + Real.exp (-u)) := by
    have he : Real.exp (-(u / 2)) = Real.exp (u / 2) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  have hsq : Real.exp (u / 4) ^ 2 = Real.exp (u / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt : Real.sqrt (Real.exp (u / 2)) = Real.exp (u / 4) := by
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [h1, Real.sqrt_mul (Real.exp_pos _).le, hsqrt,
    div_mul_eq_div_div, div_self (Real.exp_pos (u / 4)).ne']

/-- The forward amplitude tends to `1` at infinite horizon distance. -/
theorem forwardHorizonAmplitude_tendsto_one :
    Tendsto forwardHorizonAmplitude atTop (nhds 1) := by
  have hfun : forwardHorizonAmplitude = fun u : ℝ ↦ 1 / Real.sqrt (1 + Real.exp (-u)) :=
    funext forwardHorizonAmplitude_eq
  rw [hfun]
  have h1 : Tendsto (fun u : ℝ ↦ (1 : ℝ) + Real.exp (-u)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun u : ℝ ↦ Real.sqrt (1 + Real.exp (-u))) atTop (nhds 1) := by
    have := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp h1
    simpa using this
  have h3 : Tendsto (fun u : ℝ ↦ (Real.sqrt (1 + Real.exp (-u)))⁻¹) atTop (nhds 1) := by
    have := h2.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa using this
  simpa [one_div] using h3

/-- The reflected amplitude is the forward amplitude boosted by `exp(-u/2)`. -/
theorem reflectedHorizonAmplitude_eq (u : ℝ) :
    reflectedHorizonAmplitude u = Real.exp (-u / 2) * forwardHorizonAmplitude u := by
  unfold reflectedHorizonAmplitude forwardHorizonAmplitude
  have hexp_eq : Real.exp (-u / 4) = Real.exp (-u / 2) * Real.exp (u / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq, mul_div_assoc]

/-- The reflected amplitude tends to `0` at infinite horizon distance. -/
theorem reflectedHorizonAmplitude_tendsto_zero :
    Tendsto reflectedHorizonAmplitude atTop (nhds 0) := by
  have hfun : reflectedHorizonAmplitude = fun u ↦ Real.exp (-u / 2) * forwardHorizonAmplitude u :=
    funext reflectedHorizonAmplitude_eq
  rw [hfun]
  have hd : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hd
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u / 2)) atTop (nhds 0) := by
    have heq : (fun u : ℝ ↦ Real.exp (-u / 2)) = (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun u : ℝ ↦ u / 2) := by
      funext u
      show Real.exp (-u / 2) = Real.exp (-(u / 2))
      congr 1
      ring
    rw [heq]; exact hcomp
  simpa using hexp.mul forwardHorizonAmplitude_tendsto_one

/-- **The normalized coherent trace square of a fixed-support coefficient tends to the mass
form.** -/
theorem coherent_tendsto_mass
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (b : ℕ → ℝ) (hb : ∀ n, n ∉ s → b n = 0) :
    Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) * coherentHorizonTraceSquare (S k) b)
      atTop (nhds (∑ m ∈ s, ∑ n ∈ s, b m * b n * (massInner m n : ℝ))) := by
  classical
  have hc : ∀ n ∈ s, Tendsto (fun k ↦ coherentHorizonCoefficient (pk k) b n) atTop (nhds (b n)) := by
    intro n hn
    have hn0 : 0 < n := hs n hn
    have hHD : Tendsto (fun k ↦ horizonDistance (pk k) n) atTop atTop := by
      have hcast : Tendsto (fun k ↦ (pk k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
      have hdiv : Tendsto (fun k ↦ (pk k : ℝ) / n) atTop atTop :=
        hcast.atTop_div_const (by exact_mod_cast hn0)
      exact Real.tendsto_log_atTop.comp hdiv
    have hsum : Tendsto (fun k ↦ forwardHorizonAmplitude (horizonDistance (pk k) n) +
        reflectedHorizonAmplitude (horizonDistance (pk k) n)) atTop (nhds 1) := by
      have hf := forwardHorizonAmplitude_tendsto_one.comp hHD
      have hr := reflectedHorizonAmplitude_tendsto_zero.comp hHD
      simpa using hf.add hr
    have hcn : (fun k ↦ coherentHorizonCoefficient (pk k) b n) =
        fun k ↦ (forwardHorizonAmplitude (horizonDistance (pk k) n) +
          reflectedHorizonAmplitude (horizonDistance (pk k) n)) * b n := by
      funext k
      unfold coherentHorizonCoefficient forwardHorizonCoefficient reflectedHorizonCoefficient
      ring
    rw [hcn]
    simpa using hsum.mul_const (b n)
  have hsubset : ∀ᶠ k in atTop, s ⊆ Finset.Ico 1 (pk k) := by
    filter_upwards [s.eventually_all.mpr (fun n hn ↦ hp.eventually_gt_atTop n)] with k hk
    intro n hn
    exact Finset.mem_Ico.mpr ⟨hs n hn, hk n hn⟩
  have heqOp : ∀ᶠ k in atTop,
      coherentHorizonTraceSquare (S k) b =
        Matrix.trace (completeHeckeOperator (S k) s (fun n ↦ coherentHorizonCoefficient (pk k) b n) *
          completeHeckeOperator (S k) s (fun n ↦ coherentHorizonCoefficient (pk k) b n)) := by
    filter_upwards [hsubset] with k hk
    unfold coherentHorizonTraceSquare
    have hopeq : completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coherentHorizonCoefficient (pk k) b) =
        completeHeckeOperator (S k) s (coherentHorizonCoefficient (pk k) b) := by
      unfold completeHeckeOperator
      refine (Finset.sum_subset hk ?_).symm
      intro n _ hn
      have hz0 : coherentHorizonCoefficient (pk k) b n = 0 := by
        unfold coherentHorizonCoefficient forwardHorizonCoefficient reflectedHorizonCoefficient
        rw [hb n hn]; ring
      rw [hz0, zero_smul]
    rw [hopeq]
  have hmain := normalized_trace_sq_tendsto_mass S hE hp s hs
      (fun k n ↦ coherentHorizonCoefficient (pk k) b n) b hc
  have heq2 : ∀ᶠ k in atTop,
      12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) s (fun n ↦ coherentHorizonCoefficient (pk k) b n) *
          completeHeckeOperator (S k) s (fun n ↦ coherentHorizonCoefficient (pk k) b n)) =
      12 / ((pk k : ℝ) - 1) * coherentHorizonTraceSquare (S k) b := by
    filter_upwards [heqOp] with k h
    rw [h]
  exact Tendsto.congr' heq2 hmain

/-- Reduction lemma: a normalized trace square over the growing shell `Ico 1 (pk k)` tends to
the mass form, provided the coefficient family vanishes off the fixed support `s` and converges
pointwise there.  This is the common core of `coherent_tendsto_mass` and the difference-orientation
half of `orientationEnergy_tendsto_mass`. -/
theorem completeHeckeOperator_ico_tendsto_mass
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (coeff : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hvanish : ∀ k n, n ∉ s → coeff k n = 0)
    (hlim : ∀ n ∈ s, Tendsto (fun k ↦ coeff k n) atTop (nhds (b n))) :
    Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k) *
          completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k)))
      atTop (nhds (∑ m ∈ s, ∑ n ∈ s, b m * b n * (massInner m n : ℝ))) := by
  classical
  have hsubset : ∀ᶠ k in atTop, s ⊆ Finset.Ico 1 (pk k) := by
    filter_upwards [s.eventually_all.mpr (fun n hn ↦ hp.eventually_gt_atTop n)] with k hk
    intro n hn
    exact Finset.mem_Ico.mpr ⟨hs n hn, hk n hn⟩
  have heqOp : ∀ᶠ k in atTop,
      Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k) *
        completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k)) =
      Matrix.trace (completeHeckeOperator (S k) s (coeff k) * completeHeckeOperator (S k) s (coeff k)) := by
    filter_upwards [hsubset] with k hk
    have hopeq : completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k) =
        completeHeckeOperator (S k) s (coeff k) := by
      unfold completeHeckeOperator
      refine (Finset.sum_subset hk ?_).symm
      intro n _ hn
      rw [hvanish k n hn, zero_smul]
    rw [hopeq]
  have hmain := normalized_trace_sq_tendsto_mass S hE hp s hs coeff b hlim
  have heq2 : ∀ᶠ k in atTop,
      12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) s (coeff k) * completeHeckeOperator (S k) s (coeff k)) =
      12 / ((pk k : ℝ) - 1) *
        Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k) *
          completeHeckeOperator (S k) (Finset.Ico 1 (pk k)) (coeff k)) := by
    filter_upwards [heqOp] with k h
    rw [h]
  exact Tendsto.congr' heq2 hmain

/-- **The normalized orientation energy of a fixed-support coefficient tends to the same mass
form**: on a fixed support the octant ratio tends to `1`. -/
theorem orientationEnergy_tendsto_mass
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (b : ℕ → ℝ) (hb : ∀ n, n ∉ s → b n = 0) :
    Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) * horizonOrientationEnergy (S k) (M k) b)
      atTop (nhds (∑ m ∈ s, ∑ n ∈ s, b m * b n * (massInner m n : ℝ))) := by
  classical
  set L : ℝ := ∑ m ∈ s, ∑ n ∈ s, b m * b n * (massInner m n : ℝ) with hLdef
  have heq : ∀ k, 12 / ((pk k : ℝ) - 1) * horizonOrientationEnergy (S k) (M k) b =
      12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) * coherentHorizonTraceSquare (S k) b) +
        12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) *
          Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
              (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) *
            completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
              (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n))) := by
    intro k
    rw [RHClose.OctantTowerNull.horizonOrientationEnergy_eq_half_add_half (S k) (M k) b, mul_add]
  have hCoh : Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) * coherentHorizonTraceSquare (S k) b))
      atTop (nhds ((1 / 2 : ℝ) * L)) := by
    have hbase := coherent_tendsto_mass S hE hp s hs b hb
    have heqmul : (fun k ↦ 12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) * coherentHorizonTraceSquare (S k) b)) =
        (fun k ↦ (1 / 2 : ℝ) * (12 / ((pk k : ℝ) - 1) * coherentHorizonTraceSquare (S k) b)) := by
      funext k; ring
    rw [heqmul]
    exact hbase.const_mul (1 / 2 : ℝ)
  have hDiff : Tendsto (fun k ↦ 12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) *
      Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
          (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) *
        completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
          (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n))))
      atTop (nhds ((1 / 2 : ℝ) * L)) := by
    have hvanish : ∀ k n, n ∉ s →
        forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n = 0 := by
      intro k n hn
      unfold forwardHorizonCoefficient reflectedHorizonCoefficient
      rw [hb n hn]; ring
    have hlim : ∀ n ∈ s, Tendsto
        (fun k ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n)
        atTop (nhds (b n)) := by
      intro n hn
      have hn0 : 0 < n := hs n hn
      have hHD : Tendsto (fun k ↦ horizonDistance (pk k) n) atTop atTop := by
        have hcast : Tendsto (fun k ↦ (pk k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
        have hdiv : Tendsto (fun k ↦ (pk k : ℝ) / n) atTop atTop :=
          hcast.atTop_div_const (by exact_mod_cast hn0)
        exact Real.tendsto_log_atTop.comp hdiv
      have hsub : Tendsto (fun k ↦ forwardHorizonAmplitude (horizonDistance (pk k) n) -
          reflectedHorizonAmplitude (horizonDistance (pk k) n)) atTop (nhds 1) := by
        have hf := forwardHorizonAmplitude_tendsto_one.comp hHD
        have hr := reflectedHorizonAmplitude_tendsto_zero.comp hHD
        simpa using hf.sub hr
      have hcn : (fun k ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) =
          fun k ↦ (forwardHorizonAmplitude (horizonDistance (pk k) n) -
            reflectedHorizonAmplitude (horizonDistance (pk k) n)) * b n := by
        funext k
        unfold forwardHorizonCoefficient reflectedHorizonCoefficient
        ring
      rw [hcn]
      simpa using hsub.mul_const (b n)
    have hbase := completeHeckeOperator_ico_tendsto_mass S hE hp s hs
        (fun k n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) b
        hvanish hlim
    have heqmul : (fun k ↦ 12 / ((pk k : ℝ) - 1) * ((1 / 2 : ℝ) *
        Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
            (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) *
          completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
            (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n)))) =
        (fun k ↦ (1 / 2 : ℝ) * (12 / ((pk k : ℝ) - 1) *
          Matrix.trace (completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
              (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n) *
            completeHeckeOperator (S k) (Finset.Ico 1 (pk k))
              (fun n ↦ forwardHorizonCoefficient (pk k) b n - reflectedHorizonCoefficient (pk k) b n)))) := by
      funext k; ring
    rw [heqmul]
    exact hbase.const_mul (1 / 2 : ℝ)
  have hSum := hCoh.add hDiff
  have heqL : (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L = L := by ring
  rw [heqL] at hSum
  exact Tendsto.congr (fun k ↦ (heq k).symm) hSum

#print axioms hurwitzClassNumber_nonneg
#print axioms levelHurwitz_abs_le
#print axioms abs_classTerm_le
#print axioms normalized_trace_sq_tendsto_mass
#print axioms forwardHorizonAmplitude_tendsto_one
#print axioms reflectedHorizonAmplitude_tendsto_zero
#print axioms coherent_tendsto_mass
#print axioms orientationEnergy_tendsto_mass

end

end RHClose.BrandtSerreTrace
