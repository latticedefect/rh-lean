-- MOVED from intake/raw/plans_2026-12-12/von_koch/FFVonKoch.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Thesis_RHCurves_riemann_hypothesis_hec
import Mathlib

/-!
# Von Koch over a function field

Over a curve `C/F_q` the `lcm` criterion is exact. Places are Frobenius orbits; the `lcm` of all effective divisors of
degree `≤ n` takes each place of degree `d` with multiplicity `⌊n/d⌋`, and its degree is the sum of the point counts
`Σ_{m ≤ n} #C(F_{q^m})` (`lcmDeg_eq_sum_fixCount`). With the Frobenius eigenvalues in pairs `a, b`, `ab = q`, its error
against the genus-0 count is minus the exponent ladder `a^m + b^m` summed over the rungs `m ≤ n` (`lcmDeg_sub_eq_ladder`).
The error is `O(q^{n/2})` exactly when every rung is on the light cone `|a| = |b| = √q` (`lcmBound_iff_lightCone`): von
Koch's criterion for the curve, both directions. For `y² = f(x)` of odd degree the bound comes from the record's Stepanov
theorem `RH.Thesis.RHCurves.riemann_hypothesis_hec` (`lcmBound_of_stepanov`), and with the curve's pairs it puts every rung
on the light cone (`lightCone_of_stepanov`).
-/

set_option autoImplicit false

namespace RH.FFVonKoch

open Finset Filter Topology

/-! ## The `lcm` is the sum of the point counts -/

section lcm

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X)

/-- The points fixed by `σ^m`. For `σ` the `q`-Frobenius on the points of a curve over `F_{q^M}` and `m ∣ M`, these are the
points over `F_{q^m}`. -/
def fixCount (m : ℕ) : ℕ := #{x | σ^[m] x = x}

/-- The degree of the `lcm` of all effective divisors of degree `≤ n`. A place is a `σ`-orbit, of degree its size
`minimalPeriod σ x`; a place of degree `d` enters the `lcm` with multiplicity `⌊n/d⌋` (`lcm_multiplicity`) and has `d`
points, so the degree is `Σ_x ⌊n / deg x⌋` over the points. -/
noncomputable def lcmDeg (n : ℕ) : ℕ := ∑ x, n / Function.minimalPeriod σ x

/-- The `lcm`'s multiplicity at a place of degree `d ≥ 1`: the largest `k` with `k d ≤ n` is `⌊n/d⌋`. -/
theorem lcm_multiplicity {d : ℕ} (hd : 0 < d) (n : ℕ) : IsGreatest {k : ℕ | k * d ≤ n} (n / d) :=
  ⟨Nat.div_mul_le_self n d, fun _ hk => (Nat.le_div_iff_mul_le hd).2 hk⟩

/-- `#{m ∈ [1, n] : d ∣ m} = ⌊n/d⌋`. -/
theorem card_dvd_Icc (d n : ℕ) : #{m ∈ Icc 1 n | d ∣ m} = n / d := by
  have : Icc 1 n = Ioc 0 n := by ext; simp; omega
  rw [this]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

/-- **The `lcm` is the product of the point counts**: `deg lcm_n = Σ_{m ≤ n} #Fix(σ^m)`. -/
theorem lcmDeg_eq_sum_fixCount (n : ℕ) : lcmDeg σ n = ∑ m ∈ Icc 1 n, fixCount σ m := by
  unfold lcmDeg fixCount
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_dvd_Icc]
  congr 1
  ext m
  simp only [mem_filter]
  exact and_congr_right fun _ => Function.isPeriodicPt_iff_minimalPeriod_dvd.symm

end lcm

/-! ## The error is the exponent ladder summed over the rungs -/

/-- The rung-`m` quantity of a Frobenius pair `a, b`: `a^m + b^m`, the record's exponent ladder
(`RH.ExponentLadder.pw a b m`, the same expression). -/
def rung (a b : ℂ) (m : ℕ) : ℂ := a ^ m + b ^ m

/-- The `lcm`'s error against the genus-0 count, `E_n = Σ_{m ≤ n} (N_m − q^m − 1)`, for point counts `N`. -/
noncomputable def lcmError (q : ℝ) (N : ℕ → ℕ) (n : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 n, ((N m : ℂ) - (q : ℂ) ^ m - 1)

/-- Lefschetz data for point counts `N` over `F_q`: Frobenius pairs `(a i, b i)` with `a i b i = q` and
`N_m = q^m + 1 − Σ_i (a_i^m + b_i^m)` for every `m ≥ 1`. -/
def Lefschetz {g : ℕ} (q : ℝ) (N : ℕ → ℕ) (a b : Fin g → ℂ) : Prop :=
  (∀ i, a i * b i = q) ∧ ∀ m, 1 ≤ m → (N m : ℂ) = (q : ℂ) ^ m + 1 - ∑ i, rung (a i) (b i) m

theorem lcmError_eq_ladder {g : ℕ} {q : ℝ} {N : ℕ → ℕ} {a b : Fin g → ℂ} (h : Lefschetz q N a b) (n : ℕ) :
    lcmError q N n = -∑ m ∈ Icc 1 n, ∑ i, rung (a i) (b i) m := by
  unfold lcmError
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [h.2 m (mem_Icc.1 hm).1]
  ring

theorem lcmError_succ (q : ℝ) (N : ℕ → ℕ) (n : ℕ) :
    lcmError q N (n + 1) = lcmError q N n + ((N (n + 1) : ℂ) - (q : ℂ) ^ (n + 1) - 1) := by
  unfold lcmError
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- **The `lcm`'s error is the ladder**: `deg lcm_n − Σ_{m ≤ n} (q^m + 1) = −Σ_{m ≤ n} Σ_i (a_i^m + b_i^m)`. -/
theorem lcmDeg_sub_eq_ladder {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X) {g : ℕ} {q : ℝ}
    {a b : Fin g → ℂ} (h : Lefschetz q (fixCount σ) a b) (n : ℕ) :
    (lcmDeg σ n : ℂ) - ∑ m ∈ Icc 1 n, ((q : ℂ) ^ m + 1) = -∑ m ∈ Icc 1 n, ∑ i, rung (a i) (b i) m := by
  rw [← lcmError_eq_ladder h, lcmDeg_eq_sum_fixCount, lcmError]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

/-! ## Power sums bounded by `C R^m` have every root inside `R` -/

/-- If `‖Σ_i α_i^m‖ ≤ C R^m` for every `m ≥ 1`, then every `‖α_i‖ ≤ R`. At a root `α` of largest norm, the series
`Σ_m (Σ_i α_i^m) T^m = Σ_i 1/(1 − α_i T)` stays bounded on `T = t/α`, `0 ≤ t < 1`, by the bound, while `(1 − t)` times it
tends to the number of roots equal to `α`. -/
theorem norm_le_of_powerSum_le {ι : Type*} [Fintype ι] (α : ι → ℂ) {C R : ℝ} (hR : 0 < R)
    (h : ∀ m, 1 ≤ m → ‖∑ i, α i ^ m‖ ≤ C * R ^ m) (j : ι) : ‖α j‖ ≤ R := by
  classical
  by_contra hj
  push Not at hj
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖α i‖) ⟨j, mem_univ j⟩
  set R' := ‖α i0‖ with hR'
  have hR'R : R < R' := lt_of_lt_of_le hj (hi0 j (mem_univ j))
  have hR'0 : 0 < R' := hR.trans hR'R
  have hα0 : α i0 ≠ 0 := norm_pos_iff.1 hR'0
  set T0 : ℂ := (α i0)⁻¹ with hT0def
  have hT0 : ‖T0‖ = R'⁻¹ := by rw [hT0def, norm_inv]
  have hsmall : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ i, ‖α i * ((t : ℂ) * T0)‖ < 1 := by
    intro t ht0 ht1 i
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hT0]
    have hi := hi0 i (mem_univ i)
    calc ‖α i‖ * (t * R'⁻¹) ≤ R' * (t * R'⁻¹) :=
          mul_le_mul_of_nonneg_right hi (mul_nonneg ht0 (inv_nonneg.2 hR'0.le))
      _ = t := by field_simp
      _ < 1 := ht1
  set ρ := R / R' with hρdef
  have hρ0 : 0 ≤ ρ := div_nonneg hR.le hR'0.le
  have hρ1 : ρ < 1 := (div_lt_one hR'0).2 hR'R
  set B : ℝ := ((Fintype.card ι : ℝ) + |C|) / (1 - ρ) with hB
  have hbound : ∀ t : ℝ, 0 ≤ t → t < 1 → ‖∑ i, (1 - α i * ((t : ℂ) * T0))⁻¹‖ ≤ B := by
    intro t ht0 ht1
    have hs : HasSum (fun m : ℕ => ∑ i, (α i * ((t : ℂ) * T0)) ^ m) (∑ i, (1 - α i * ((t : ℂ) * T0))⁻¹) :=
      hasSum_sum fun i _ => hasSum_geometric_of_norm_lt_one (hsmall t ht0 ht1 i)
    have hg : HasSum (fun m : ℕ => ((Fintype.card ι : ℝ) + |C|) * ρ ^ m) B := by
      rw [hB, div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left _
    refine hs.norm_le_of_bounded hg fun m => ?_
    have e : ∑ i, (α i * ((t : ℂ) * T0)) ^ m = (∑ i, α i ^ m) * ((t : ℂ) * T0) ^ m := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun i _ => mul_pow _ _ _
    rw [e, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hT0]
    have hC : 0 ≤ |C| := abs_nonneg C
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have htR : t * R'⁻¹ ≤ R'⁻¹ := by
      have := inv_pos.2 hR'0
      nlinarith
    have htR0 : 0 ≤ t * R'⁻¹ := mul_nonneg ht0 (inv_nonneg.2 hR'0.le)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      linarith
    · have hsm : ‖∑ i, α i ^ m‖ ≤ |C| * R ^ m :=
        (h m hm).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hR.le m))
      calc ‖∑ i, α i ^ m‖ * (t * R'⁻¹) ^ m ≤ (|C| * R ^ m) * (R'⁻¹) ^ m :=
            mul_le_mul hsm (pow_le_pow_left₀ htR0 htR m) (pow_nonneg htR0 m) (by positivity)
        _ = |C| * ρ ^ m := by rw [hρdef, div_eq_mul_inv, mul_pow]; ring
        _ ≤ ((Fintype.card ι : ℝ) + |C|) * ρ ^ m :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0 m)
  set k : ℕ := #{i | α i * T0 = 1} with hkdef
  have hk : 0 < k := card_pos.2 ⟨i0, by simp [hT0def, hα0]⟩
  have hlim : Tendsto (fun t : ℝ => ∑ i, (1 - (t : ℂ)) * (1 - α i * ((t : ℂ) * T0))⁻¹) (𝓝[<] 1)
      (𝓝 (k : ℂ)) := by
    have hk' : (k : ℂ) = ∑ i, (if α i * T0 = 1 then (1 : ℂ) else 0) := by
      rw [hkdef, card_filter]
      push_cast
      rfl
    rw [hk']
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with hi
    · have heq : ∀ t : ℝ, t < 1 → (1 - (t : ℂ)) * (1 - α i * ((t : ℂ) * T0))⁻¹ = 1 := by
        intro t ht
        have e : α i * ((t : ℂ) * T0) = t := by
          rw [mul_comm (t : ℂ), ← mul_assoc, hi, one_mul]
        rw [e, mul_inv_cancel₀]
        exact sub_ne_zero.2 (by exact_mod_cast (ne_of_lt ht).symm)
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (heq t ht).symm)
    · have hne : (1 : ℂ) - α i * ((((1 : ℝ) : ℂ)) * T0) ≠ 0 := by
        rw [Complex.ofReal_one, one_mul]
        exact sub_ne_zero.2 (Ne.symm hi)
      have hc : ContinuousAt (fun t : ℝ => (1 - (t : ℂ)) * (1 - α i * ((t : ℂ) * T0))⁻¹) 1 :=
        ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) hne)
      have ht := hc.tendsto
      simp only [Complex.ofReal_one, sub_self, zero_mul] at ht
      exact ht.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun t : ℝ => ∑ i, (1 - (t : ℂ)) * (1 - α i * ((t : ℂ) * T0))⁻¹) (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun t : ℝ => (1 - t) * B) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => (1 - t) * B) (𝓝 1) (𝓝 ((1 - 1) * B)) :=
        ((continuous_const.sub continuous_id).mul continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlin
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with t ht
    rw [← mul_sum, norm_mul]
    have hn : ‖1 - (t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    rw [hn]
    exact mul_le_mul_of_nonneg_left (hbound t ht.1.le ht.2) (by linarith [ht.2])
  have h0 := tendsto_nhds_unique hlim hzero
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact this h0

/-- **Along a progression.** If `‖Σ_i α_i^{Mj}‖ ≤ C R^{Mj}` for all large `j`, every `‖α_i‖ ≤ R`: apply
`norm_le_of_powerSum_le` to the `α_i^M`, absorbing the finitely many small `j` into the constant. -/
theorem norm_le_of_powerSum_le_progression {ι : Type*} [Fintype ι] (α : ι → ℂ) {M : ℕ} (hM : 0 < M) {C R : ℝ}
    (hR : 0 < R) {j0 : ℕ} (h : ∀ j, j0 ≤ j → ‖∑ i, α i ^ (M * j)‖ ≤ C * R ^ (M * j)) (i : ι) : ‖α i‖ ≤ R := by
  set β : ι → ℂ := fun i => α i ^ M with hβ
  have hR' : 0 < R ^ M := pow_pos hR M
  set K : ℝ := |C| + ∑ j ∈ Finset.range j0, ‖∑ i, β i ^ j‖ / (R ^ M) ^ j with hK
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range j0, ‖∑ i, β i ^ j‖ / (R ^ M) ^ j :=
    sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (pow_pos hR' _).le
  have hb : ∀ j, 1 ≤ j → ‖∑ i, β i ^ j‖ ≤ K * (R ^ M) ^ j := by
    intro j _
    have e : ∑ i, β i ^ j = ∑ i, α i ^ (M * j) := by simp only [hβ, ← pow_mul]
    have hRj : 0 < (R ^ M) ^ j := pow_pos hR' j
    by_cases hj0 : j0 ≤ j
    · rw [e]
      calc ‖∑ i, α i ^ (M * j)‖ ≤ C * R ^ (M * j) := h j hj0
        _ ≤ |C| * (R ^ M) ^ j := by
            rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_pos hR _).le
        _ ≤ K * (R ^ M) ^ j := mul_le_mul_of_nonneg_right (by linarith) hRj.le
    · push Not at hj0
      have hterm : ‖∑ i, β i ^ j‖ / (R ^ M) ^ j ≤ ∑ j ∈ Finset.range j0, ‖∑ i, β i ^ j‖ / (R ^ M) ^ j :=
        Finset.single_le_sum (f := fun j => ‖∑ i, β i ^ j‖ / (R ^ M) ^ j)
          (fun _ _ => div_nonneg (norm_nonneg _) (pow_pos hR' _).le) (Finset.mem_range.2 hj0)
      have e2 : ‖∑ i, β i ^ j‖ = (‖∑ i, β i ^ j‖ / (R ^ M) ^ j) * (R ^ M) ^ j := by
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hRj.le
  have hβi := norm_le_of_powerSum_le β hR' hb i
  simp only [hβ, norm_pow] at hβi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le hM.ne').1 hβi

/-- A pair with `ab = q` and both `|a|, |b| ≤ √q` is on the light cone: `|a| = |b| = √q`. -/
theorem lightCone_of_pair {a b : ℂ} {q : ℝ} (hq : 0 < q) (hab : a * b = q) (ha : ‖a‖ ≤ Real.sqrt q)
    (hb : ‖b‖ ≤ Real.sqrt q) : ‖a‖ = Real.sqrt q ∧ ‖b‖ = Real.sqrt q := by
  have hprod : ‖a‖ * ‖b‖ = q := by
    rw [← norm_mul, hab, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hs := Real.mul_self_sqrt hq.le
  have hs0 := Real.sqrt_nonneg q
  have ha0 := norm_nonneg a
  have hb0 := norm_nonneg b
  constructor <;> nlinarith [mul_le_mul ha hb hb0 hs0]

/-! ## Von Koch for the curve: the `lcm` bound is the light cone -/

/-- The `lcm` bound: `‖E_n‖ ≤ C (√q)^n` for every `n ≥ 1`. -/
def LcmBound (q : ℝ) (N : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ n, 1 ≤ n → ‖lcmError q N n‖ ≤ C * Real.sqrt q ^ n

/-- `Σ_{m ≤ n} R^m ≤ R^{n+1}/(R − 1)` for `R > 1`. -/
theorem sum_pow_le {R : ℝ} (hR : 1 < R) (n : ℕ) : ∑ m ∈ Icc 1 n, R ^ m ≤ R ^ (n + 1) / (R - 1) := by
  have hR1 : 0 < R - 1 := by linarith
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [le_div_iff₀ hR1] at ih ⊢
    have : R ^ (n + 1 + 1) = R ^ (n + 1) * R := pow_succ _ _
    nlinarith [pow_pos (show (0 : ℝ) < R by linarith) (n + 1)]

/-- **The implication (von Koch's direction for the curve).** If the `lcm`'s error is `O(q^{n/2})`, every Frobenius pair
is on the light cone `|a| = |b| = √q`: each rung `a^m + b^m` is the difference of two consecutive errors, so the power sums
of all the eigenvalues are `O(q^{m/2})` (`norm_le_of_powerSum_le`). -/
theorem lightCone_of_lcmBound {g : ℕ} {q : ℝ} (hq : 1 ≤ q) {N : ℕ → ℕ} {a b : Fin g → ℂ}
    (hL : Lefschetz q N a b) (hB : LcmBound q N) (i : Fin g) :
    ‖a i‖ = Real.sqrt q ∧ ‖b i‖ = Real.sqrt q := by
  obtain ⟨C, hC⟩ := hB
  have hR : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hR1 : 1 ≤ Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq
  set R := Real.sqrt q
  let α : Fin g ⊕ Fin g → ℂ := Sum.elim a b
  have hsum : ∀ m, ∑ j, α j ^ m = ∑ i, rung (a i) (b i) m := by
    intro m
    rw [Fintype.sum_sum_type]
    simp only [α, Sum.elim_inl, Sum.elim_inr, rung, sum_add_distrib]
  have hpow : ∀ m, 1 ≤ m → ‖∑ j, α j ^ m‖ ≤ (2 * |C|) * R ^ m := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [hsum]
    have hstep : ∑ i, rung (a i) (b i) (n + 1) = -(lcmError q N (n + 1) - lcmError q N n) := by
      rw [lcmError_succ, hL.2 (n + 1) (by omega)]
      ring
    rw [hstep, norm_neg]
    have h1 : ‖lcmError q N (n + 1)‖ ≤ |C| * R ^ (n + 1) :=
      (hC (n + 1) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : ‖lcmError q N n‖ ≤ |C| * R ^ (n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [lcmError]; positivity
      · calc ‖lcmError q N n‖ ≤ |C| * R ^ n :=
              (hC n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          _ ≤ |C| * R ^ (n + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (abs_nonneg C)
    calc ‖lcmError q N (n + 1) - lcmError q N n‖ ≤ ‖lcmError q N (n + 1)‖ + ‖lcmError q N n‖ := norm_sub_le _ _
      _ ≤ (2 * |C|) * R ^ (n + 1) := by linarith
  have ha := norm_le_of_powerSum_le α hR hpow (Sum.inl i)
  have hb := norm_le_of_powerSum_le α hR hpow (Sum.inr i)
  exact lightCone_of_pair (by linarith) (hL.1 i) ha hb

/-- **The converse.** If every pair is inside the light cone, the `lcm`'s error is `O(q^{n/2})`. -/
theorem lcmBound_of_lightCone {g : ℕ} {q : ℝ} (hq : 1 < q) {N : ℕ → ℕ} {a b : Fin g → ℂ}
    (hL : Lefschetz q N a b) (h : ∀ i, ‖a i‖ ≤ Real.sqrt q ∧ ‖b i‖ ≤ Real.sqrt q) : LcmBound q N := by
  have hR1 : 1 < Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  set R := Real.sqrt q
  have hR0 : 0 ≤ R := Real.sqrt_nonneg q
  refine ⟨2 * g * (R / (R - 1)), fun n _ => ?_⟩
  rw [lcmError_eq_ladder hL, norm_neg]
  have hrung : ∀ m i, ‖rung (a i) (b i) m‖ ≤ 2 * R ^ m := by
    intro m i
    unfold rung
    calc ‖a i ^ m + b i ^ m‖ ≤ ‖a i‖ ^ m + ‖b i‖ ^ m := by
          rw [← norm_pow, ← norm_pow]; exact norm_add_le _ _
      _ ≤ R ^ m + R ^ m :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h i).1 m) (pow_le_pow_left₀ (norm_nonneg _) (h i).2 m)
      _ = 2 * R ^ m := by ring
  calc ‖∑ m ∈ Icc 1 n, ∑ i, rung (a i) (b i) m‖ ≤ ∑ m ∈ Icc 1 n, ∑ i : Fin g, 2 * R ^ m :=
        (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hrung m i))
    _ = 2 * g * ∑ m ∈ Icc 1 n, R ^ m := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ 2 * g * (R ^ (n + 1) / (R - 1)) := mul_le_mul_of_nonneg_left (sum_pow_le hR1 n) (by positivity)
    _ = 2 * g * (R / (R - 1)) * R ^ n := by rw [pow_succ]; ring

/-- **Von Koch's criterion for a curve over `F_q`.** With Lefschetz data, the `lcm`'s error is `O(q^{n/2})` exactly when
every Frobenius pair is on the light cone. -/
theorem lcmBound_iff_lightCone {g : ℕ} {q : ℝ} (hq : 1 < q) {N : ℕ → ℕ} {a b : Fin g → ℂ}
    (hL : Lefschetz q N a b) : LcmBound q N ↔ ∀ i, ‖a i‖ = Real.sqrt q ∧ ‖b i‖ = Real.sqrt q :=
  ⟨fun hB i => lightCone_of_lcmBound hq.le hL hB i,
    fun h => lcmBound_of_lightCone hq hL fun i => ⟨(h i).1.le, (h i).2.le⟩⟩

/-! ## The bound from Stepanov, for `y² = f(x)` of odd degree -/

/-- The affine points of `y² = f(x)` over `F`. -/
noncomputable def affCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : Polynomial F) : ℕ :=
  Fintype.card {p : F × F // p.2 ^ 2 = Polynomial.eval p.1 f}

/-- An odd-degree polynomial is not a square over any field: the non-square hypothesis of the Stepanov theorem. -/
theorem not_square_of_odd {F : Type*} [Field F] (f : Polynomial F) (hodd : Odd f.natDegree) :
    ¬ ∃ g : Polynomial (AlgebraicClosure F), g * g = f.map (algebraMap F (AlgebraicClosure F)) := by
  rintro ⟨g, hg⟩
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hodd
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, Polynomial.map_eq_zero_iff (algebraMap F _).injective] at hg
    exact hf hg
  have hdeg := congrArg Polynomial.natDegree hg
  rw [Polynomial.natDegree_map, Polynomial.natDegree_mul hg0 hg0] at hdeg
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The record's Stepanov theorem for `y² = f(x)` of odd degree `d ≥ 3` over `F_Q`, `Q > 6d`:
`|Q − #{y² = f(x)}| < 5 d √Q`. -/
theorem affCount_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : Polynomial F)
    (hd3 : 3 ≤ f.natDegree) (hodd : Odd f.natDegree) (hQ : 6 * f.natDegree < Fintype.card F) :
    |((Fintype.card F : ℕ) : ℝ) - (affCount f : ℝ)| < 5 * (f.natDegree : ℝ) * Real.sqrt (Fintype.card F : ℕ) :=
  RH.Thesis.RHCurves.riemann_hypothesis_hec F f _ rfl hd3 (not_square_of_odd f hodd) hQ

/-- **The `lcm` bound from Stepanov.** For `y² = f_m(x)` over fields `F_m` with `q^m` elements, `f_m` of one odd degree
`d ≥ 3`, the projective point counts `N_m = #{y² = f_m(x)} + 1` (one point at infinity) have `lcm` error `O(q^{n/2})`. -/
theorem lcmBound_of_stepanov (q d : ℕ) (hq : 2 ≤ q) (hd3 : 3 ≤ d) (hodd : Odd d)
    (F : ℕ → Type) [∀ m, Field (F m)] [∀ m, Fintype (F m)] [∀ m, DecidableEq (F m)]
    (hcard : ∀ m, 1 ≤ m → Fintype.card (F m) = q ^ m)
    (f : ∀ m, Polynomial (F m)) (hdeg : ∀ m, 1 ≤ m → (f m).natDegree = d) :
    LcmBound q (fun m => affCount (f m) + 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hR1 : 1 < Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq1
  set R := Real.sqrt (q : ℝ)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set t : ℕ → ℝ := fun m => (affCount (f m) : ℝ) - (q : ℝ) ^ m
  set C0 : ℝ := ∑ m ∈ Icc 1 (6 * d), |t m|
  have hC0 : 0 ≤ C0 := sum_nonneg fun _ _ => abs_nonneg _
  have hterm : ∀ m, 1 ≤ m → 6 * d < m → |t m| ≤ 5 * d * R ^ m := by
    intro m hm hmd
    have hQ : 6 * (f m).natDegree < Fintype.card (F m) := by
      rw [hdeg m hm, hcard m hm]
      calc 6 * d < m := hmd
        _ < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ q ^ m := Nat.pow_le_pow_left hq m
    have hb := affCount_bound (f m) (by rw [hdeg m hm]; exact hd3) (by rw [hdeg m hm]; exact hodd) hQ
    rw [hdeg m hm, hcard m hm] at hb
    have hsq : Real.sqrt ((q ^ m : ℕ) : ℝ) = R ^ m := by
      push_cast
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by positivity)]
    rw [hsq] at hb
    have : |t m| = |((q ^ m : ℕ) : ℝ) - (affCount (f m) : ℝ)| := by
      simp only [t]; push_cast; rw [abs_sub_comm]
    rw [this]
    exact hb.le
  refine ⟨C0 + 5 * d * (R / (R - 1)), fun n _ => ?_⟩
  have hE : lcmError q (fun m => affCount (f m) + 1) n = ((∑ m ∈ Icc 1 n, t m : ℝ) : ℂ) := by
    unfold lcmError
    push_cast
    exact sum_congr rfl fun m _ => by simp only [t]; push_cast; ring
  rw [hE, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : ∑ m ∈ Icc 1 n, |t m| ≤ C0 + 5 * d * ∑ m ∈ Icc 1 n, R ^ m := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 n) (fun m => m ≤ 6 * d)]
    refine add_le_add ?_ ?_
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
      intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      omega
    · rw [mul_sum]
      refine (sum_le_sum fun m hm => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      simp only [mem_filter, mem_Icc, not_le] at hm
      exact hterm m hm.1.1 hm.2
  calc |∑ m ∈ Icc 1 n, t m| ≤ ∑ m ∈ Icc 1 n, |t m| := abs_sum_le_sum_abs _ _
    _ ≤ C0 + 5 * d * ∑ m ∈ Icc 1 n, R ^ m := hsplit
    _ ≤ C0 + 5 * d * (R ^ (n + 1) / (R - 1)) := by gcongr; exact sum_pow_le hR1 n
    _ ≤ (C0 + 5 * d * (R / (R - 1))) * R ^ n := by
        have hRn : 1 ≤ R ^ n := one_le_pow₀ hR1.le
        have hR1' : 0 < R - 1 := by linarith
        rw [pow_succ, add_mul]
        have : 5 * (d : ℝ) * (R ^ n * R / (R - 1)) = 5 * d * (R / (R - 1)) * R ^ n := by ring
        rw [this]
        nlinarith [hC0]

/-- **Weil for the curve from Stepanov, through the `lcm`.** Under the hypotheses of `lcmBound_of_stepanov`, if the
projective counts have Lefschetz data (Frobenius pairs with `ab = q`), every pair is on the light cone `|a| = |b| = √q`. -/
theorem lightCone_of_stepanov (q d : ℕ) (hq : 2 ≤ q) (hd3 : 3 ≤ d) (hodd : Odd d)
    (F : ℕ → Type) [∀ m, Field (F m)] [∀ m, Fintype (F m)] [∀ m, DecidableEq (F m)]
    (hcard : ∀ m, 1 ≤ m → Fintype.card (F m) = q ^ m)
    (f : ∀ m, Polynomial (F m)) (hdeg : ∀ m, 1 ≤ m → (f m).natDegree = d)
    {g : ℕ} (a b : Fin g → ℂ) (hL : Lefschetz q (fun m => affCount (f m) + 1) a b) (i : Fin g) :
    ‖a i‖ = Real.sqrt q ∧ ‖b i‖ = Real.sqrt q :=
  lightCone_of_lcmBound (by exact_mod_cast (show 1 ≤ q by omega)) hL
    (lcmBound_of_stepanov q d hq hd3 hodd F hcard f hdeg) i

/-- **The `lcm` of a Frobenius system whose point counts are those of `y² = f_m(x)`.** One constant `C` serves every `n`
and every finite Frobenius system `σ` whose fixed points of `σ^m` are the projective points over `F_m` for `m ≤ n` (a curve's
points over `F_{q^M}` see `F_{q^m}` only for `m ∣ M`, so `σ` depends on `n`): the degree of the `lcm` of the effective
divisors of degree `≤ n` is `Σ_{m ≤ n} (q^m + 1) + O(q^{n/2})`. -/
theorem lcmDeg_bound_of_stepanov (q d : ℕ) (hq : 2 ≤ q) (hd3 : 3 ≤ d) (hodd : Odd d)
    (F : ℕ → Type) [∀ m, Field (F m)] [∀ m, Fintype (F m)] [∀ m, DecidableEq (F m)]
    (hcard : ∀ m, 1 ≤ m → Fintype.card (F m) = q ^ m)
    (f : ∀ m, Polynomial (F m)) (hdeg : ∀ m, 1 ≤ m → (f m).natDegree = d) :
    ∃ C : ℝ, ∀ n, 1 ≤ n → ∀ (X : Type) [Fintype X] [DecidableEq X] (σ : X → X),
      (∀ m ∈ Icc 1 n, fixCount σ m = affCount (f m) + 1) →
      ‖(lcmDeg σ n : ℂ) - ∑ m ∈ Icc 1 n, (((q : ℝ) : ℂ) ^ m + 1)‖ ≤ C * Real.sqrt q ^ n := by
  obtain ⟨C, hC⟩ := lcmBound_of_stepanov q d hq hd3 hodd F hcard f hdeg
  refine ⟨C, fun n hn X _ _ σ hfix => ?_⟩
  have e : (lcmDeg σ n : ℂ) - ∑ m ∈ Icc 1 n, (((q : ℝ) : ℂ) ^ m + 1)
      = lcmError q (fun m => affCount (f m) + 1) n := by
    rw [lcmDeg_eq_sum_fixCount, lcmError]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [hfix m hm]
    push_cast
    ring
  rw [e]
  exact hC n hn

/-! ## Lefschetz as a multiset: `2g` eigenvalues with product `q^g` -/

/-- Lefschetz data as the record's `L`-polynomial gives it: a multiset `S` of `2g` Frobenius eigenvalues with product `q^g`
and `N_m = q^m + 1 − Σ_{α ∈ S} α^m` for every `m ≥ 1`. No pairing is needed. -/
def LefschetzMS (q : ℝ) (N : ℕ → ℕ) (g : ℕ) (S : Multiset ℂ) : Prop :=
  S.card = 2 * g ∧ S.prod = (q : ℂ) ^ g ∧ ∀ m, 1 ≤ m → (N m : ℂ) = (q : ℂ) ^ m + 1 - (S.map (· ^ m)).sum

/-- With multiset data the `lcm`'s error is minus the power sums over the rungs. -/
theorem lcmError_eq_powerSums {q : ℝ} {N : ℕ → ℕ} {g : ℕ} {S : Multiset ℂ} (h : LefschetzMS q N g S) (n : ℕ) :
    lcmError q N n = -∑ m ∈ Icc 1 n, (S.map (· ^ m)).sum := by
  unfold lcmError
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [h.2.2 m (mem_Icc.1 hm).1]
  ring

/-- A multiset's power sums as a sum over the indices of its list. -/
theorem sum_get_pow (S : Multiset ℂ) (m : ℕ) :
    ∑ i : Fin S.toList.length, S.toList.get i ^ m = (S.map (· ^ m)).sum := by
  have h1 : ∑ i : Fin S.toList.length, S.toList.get i ^ m = (List.ofFn fun i => S.toList.get i ^ m).sum :=
    List.sum_ofFn.symm
  have h2 : (List.ofFn fun i => S.toList.get i ^ m) = S.toList.map (· ^ m) := by
    conv_rhs => rw [← List.ofFn_get S.toList]
    rw [List.map_ofFn]
    rfl
  rw [h1, h2, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]

/-- Nonnegative reals at most `c ≥ 0` have product at most `c^card`. -/
theorem prod_le_pow_card_of_le (s : Multiset ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ x ∈ s, 0 ≤ x) → (∀ x ∈ s, x ≤ c) → s.prod ≤ c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => intro _ _; simp
  | cons b u ih =>
    intro h0 hle
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have hb : b ∈ b ::ₘ u := Multiset.mem_cons_self b u
    have hu := ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx)) (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    have hu0 : 0 ≤ u.prod := Multiset.prod_nonneg fun x hx => h0 x (Multiset.mem_cons_of_mem hx)
    calc b * u.prod ≤ c * c ^ u.card := mul_le_mul (hle b hb) hu hu0 hc
      _ = c ^ u.card * c := by ring

/-- Nonnegative reals at most `c > 0` whose product is `c^card` are all `c`. -/
theorem eq_of_prod_eq_pow (s : Multiset ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ x ∈ s, 0 ≤ x) → (∀ x ∈ s, x ≤ c) → s.prod = c ^ s.card → ∀ x ∈ s, x = c := by
  induction s using Multiset.induction_on with
  | empty => intro _ _ _; simp
  | cons a t ih =>
    intro h0 hle hprod
    have ha : a ∈ a ::ₘ t := Multiset.mem_cons_self a t
    have ha0 : 0 ≤ a := h0 a ha
    have hac : a ≤ c := hle a ha
    have ht0 : ∀ x ∈ t, 0 ≤ x := fun x hx => h0 x (Multiset.mem_cons_of_mem hx)
    have htc : ∀ x ∈ t, x ≤ c := fun x hx => hle x (Multiset.mem_cons_of_mem hx)
    have hpt : t.prod ≤ c ^ t.card := prod_le_pow_card_of_le t hc.le ht0 htc
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ] at hprod
    have hcp : 0 < c ^ t.card := pow_pos hc _
    have hac' : a = c := by
      by_contra hne
      have hlt : a < c := lt_of_le_of_ne hac hne
      have : a * t.prod < c ^ t.card * c := by
        calc a * t.prod ≤ a * c ^ t.card := mul_le_mul_of_nonneg_left hpt ha0
          _ < c * c ^ t.card := mul_lt_mul_of_pos_right hlt hcp
          _ = c ^ t.card * c := by ring
      linarith
    have htp : t.prod = c ^ t.card := by
      rw [hac'] at hprod
      have : c * t.prod = c * c ^ t.card := by linarith
      exact mul_left_cancel₀ hc.ne' this
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hac'
    · exact ih ht0 htc htp x hx

/-- **Inside the cone with product `q^g` is on the cone.** If every one of the `2g` eigenvalues has `|α| ≤ √q` and their
product is `q^g`, every `|α| = √q`. -/
theorem lightConeMS_of_norm_le {q : ℝ} (hq : 1 ≤ q) {N : ℕ → ℕ} {g : ℕ} {S : Multiset ℂ}
    (hL : LefschetzMS q N g S) (hle : ∀ x ∈ S, ‖x‖ ≤ Real.sqrt q) : ∀ α ∈ S, ‖α‖ = Real.sqrt q := by
  have hR : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  set R := Real.sqrt q
  have hpn : ∀ T : Multiset ℂ, (T.map (‖·‖)).prod = ‖T.prod‖ := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have hprod : (S.map (‖·‖)).prod = R ^ (S.map (‖·‖)).card := by
    rw [Multiset.card_map, hL.1, hpn, hL.2.1, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      pow_mul, Real.sq_sqrt (by linarith)]
  intro x hx
  have := eq_of_prod_eq_pow (S.map (‖·‖)) hR (fun y hy => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy; exact norm_nonneg z)
    (fun y hy => by obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy; exact hle z hz) hprod
  exact this ‖x‖ (Multiset.mem_map_of_mem _ hx)

/-- **The implication, multiset form.** If the `lcm`'s error is `O(q^{n/2})`, every eigenvalue is on the light cone
`|α| = √q`: the power sums are `O(q^{m/2})`, so every `|α| ≤ √q` (`norm_le_of_powerSum_le`), and the product of the `2g`
norms is `q^g = (√q)^{2g}`. -/
theorem lightConeMS_of_lcmBound {q : ℝ} (hq : 1 ≤ q) {N : ℕ → ℕ} {g : ℕ} {S : Multiset ℂ}
    (hL : LefschetzMS q N g S) (hB : LcmBound q N) : ∀ α ∈ S, ‖α‖ = Real.sqrt q := by
  obtain ⟨C, hC⟩ := hB
  have hR : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hR1 : 1 ≤ Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq
  set R := Real.sqrt q
  let α : Fin S.toList.length → ℂ := fun i => S.toList.get i
  have hpow : ∀ m, 1 ≤ m → ‖∑ j, α j ^ m‖ ≤ (2 * |C|) * R ^ m := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [sum_get_pow]
    have hstep : (S.map (· ^ (n + 1))).sum = -(lcmError q N (n + 1) - lcmError q N n) := by
      rw [lcmError_succ, hL.2.2 (n + 1) (by omega)]
      ring
    rw [hstep, norm_neg]
    have h1 : ‖lcmError q N (n + 1)‖ ≤ |C| * R ^ (n + 1) :=
      (hC (n + 1) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : ‖lcmError q N n‖ ≤ |C| * R ^ (n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [lcmError]; positivity
      · calc ‖lcmError q N n‖ ≤ |C| * R ^ n :=
              (hC n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          _ ≤ |C| * R ^ (n + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (abs_nonneg C)
    calc ‖lcmError q N (n + 1) - lcmError q N n‖ ≤ ‖lcmError q N (n + 1)‖ + ‖lcmError q N n‖ := norm_sub_le _ _
      _ ≤ (2 * |C|) * R ^ (n + 1) := by linarith
  have hle : ∀ x ∈ S, ‖x‖ ≤ R := by
    intro x hx
    have hxl : x ∈ S.toList := Multiset.mem_toList.2 hx
    obtain ⟨i, hi⟩ := List.get_of_mem hxl
    have := norm_le_of_powerSum_le α hR hpow i
    change ‖S.toList.get i‖ ≤ R at this
    rwa [hi] at this
  exact lightConeMS_of_norm_le hq hL hle

/-- **The converse, multiset form.** -/
theorem lcmBound_of_lightConeMS {q : ℝ} (hq : 1 < q) {N : ℕ → ℕ} {g : ℕ} {S : Multiset ℂ}
    (hL : LefschetzMS q N g S) (h : ∀ α ∈ S, ‖α‖ ≤ Real.sqrt q) : LcmBound q N := by
  have hR1 : 1 < Real.sqrt q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  set R := Real.sqrt q
  refine ⟨S.card * (R / (R - 1)), fun n _ => ?_⟩
  rw [lcmError_eq_powerSums hL, norm_neg]
  have hm : ∀ m, ‖(S.map (· ^ m)).sum‖ ≤ S.card * R ^ m := by
    intro m
    calc ‖(S.map (· ^ m)).sum‖ ≤ ((S.map (· ^ m)).map (‖·‖)).sum := norm_multiset_sum_le _
      _ ≤ ((S.map (· ^ m)).map fun _ => R ^ m).sum := by
          refine Multiset.sum_map_le_sum_map _ _ fun y hy => ?_
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg z) (h z hz) m
      _ = S.card * R ^ m := by simp
  calc ‖∑ m ∈ Icc 1 n, (S.map (· ^ m)).sum‖ ≤ ∑ m ∈ Icc 1 n, (S.card : ℝ) * R ^ m :=
        (norm_sum_le _ _).trans (sum_le_sum fun m _ => hm m)
    _ = S.card * ∑ m ∈ Icc 1 n, R ^ m := by rw [mul_sum]
    _ ≤ S.card * (R ^ (n + 1) / (R - 1)) := mul_le_mul_of_nonneg_left (sum_pow_le hR1 n) (by positivity)
    _ = S.card * (R / (R - 1)) * R ^ n := by rw [pow_succ]; ring

/-- **Von Koch's criterion, multiset form.** -/
theorem lcmBound_iff_lightConeMS {q : ℝ} (hq : 1 < q) {N : ℕ → ℕ} {g : ℕ} {S : Multiset ℂ}
    (hL : LefschetzMS q N g S) : LcmBound q N ↔ ∀ α ∈ S, ‖α‖ = Real.sqrt q :=
  ⟨fun hB => lightConeMS_of_lcmBound hq.le hL hB,
    fun h => lcmBound_of_lightConeMS hq hL fun α hα => (h α hα).le⟩

/-- **Weil for the curve from Stepanov, multiset form.** -/
theorem lightConeMS_of_stepanov (q d : ℕ) (hq : 2 ≤ q) (hd3 : 3 ≤ d) (hodd : Odd d)
    (F : ℕ → Type) [∀ m, Field (F m)] [∀ m, Fintype (F m)] [∀ m, DecidableEq (F m)]
    (hcard : ∀ m, 1 ≤ m → Fintype.card (F m) = q ^ m)
    (f : ∀ m, Polynomial (F m)) (hdeg : ∀ m, 1 ≤ m → (f m).natDegree = d)
    {g : ℕ} {S : Multiset ℂ} (hL : LefschetzMS q (fun m => affCount (f m) + 1) g S) :
    ∀ α ∈ S, ‖α‖ = Real.sqrt q :=
  lightConeMS_of_lcmBound (by exact_mod_cast (show 1 ≤ q by omega)) hL
    (lcmBound_of_stepanov q d hq hd3 hodd F hcard f hdeg)

end RH.FFVonKoch
