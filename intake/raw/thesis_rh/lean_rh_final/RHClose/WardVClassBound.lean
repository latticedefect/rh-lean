import RHClose.WardTraceBound
import RHClose.BrandtVEdgeTrace

/-!
# Uniform V class-error bound from Ward and rank

This estimate uses no Eichler trace formula. It bounds the corrected V
packet by four ordinary trace products, and bounds the mass term by the
known diagonal Plancherel formula.
-/

namespace RHClose.WardVClassBound

open RHClose.InvoluteQToP RHClose.HeckeLOperator
open RHClose.CompleteWaveTraceStitch RHClose.WardTraceBound
open RHClose.BrandtVEdgeTrace RHClose.BrandtAllPrimePowerV

noncomputable section

private theorem four_abs_le (w x y z F : ℝ)
    (hw : |w| ≤ F) (hx : |x| ≤ F)
    (hy : |y| ≤ F) (hz : |z| ≤ F) :
    |w - x - y + z| ≤ 4 * F := by
  calc
    |w - x - y + z| ≤ |w - x - y| + |z| := abs_add_le _ _
    _ ≤ |w - x| + |y| + |z| := by
      have h : |w - x - y| ≤ |w - x| + |y| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (w - x) 0 y
      linarith
    _ ≤ |w| + |x| + |y| + |z| := by
      have h : |w - x| ≤ |w| + |x| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le w 0 x
      linarith
    _ ≤ 4 * F := by linarith

private theorem raw_trace_bound {H p : ℕ}
    (S : InvolutedHeckeTower H p) {q r a b e t : ℕ}
    (hq : q.Prime) (hr : r.Prime)
    (he : e ≤ a) (ht : t ≤ b)
    (hqa : q ^ a < p) (hrb : r ^ b < p)
    {C : ℝ} (hC : 0 ≤ C)
    (hRank : (12 / ((p : ℝ) - 1)) * H ≤ C) :
    |(12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ e) (r ^ t)| ≤
      C * (q ^ a : ℝ) ^ 2 * (r ^ b : ℝ) ^ 2 := by
  have hqe : 0 < q ^ e := pow_pos hq.pos _
  have hrt : 0 < r ^ t := pow_pos hr.pos _
  have hqea : q ^ e ≤ q ^ a := Nat.pow_le_pow_right hq.pos he
  have hrbt : r ^ t ≤ r ^ b := Nat.pow_le_pow_right hr.pos ht
  have hqep : q ^ e < p := lt_of_le_of_lt hqea hqa
  have hrtp : r ^ t < p := lt_of_le_of_lt hrbt hrb
  have hcopq : Nat.Coprime (q ^ e) p :=
    (S.level_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hqe hqep)).symm
  have hcopr : Nat.Coprime (r ^ t) p :=
    (S.level_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hrt hrtp)).symm
  have hbase := normalized_waveTraceProduct_le S hqe hrt hcopq hcopr hC hRank
  have hmajor : C * ((q ^ e : ℕ) : ℝ) ^ 2 * ((r ^ t : ℕ) : ℝ) ^ 2 ≤
      C * ((q ^ a : ℕ) : ℝ) ^ 2 * ((r ^ b : ℕ) : ℝ) ^ 2 := by
    gcongr
  simpa only [Nat.cast_pow] using hbase.trans hmajor

theorem normalized_vTraceProduct_bound {H p : ℕ}
    (S : InvolutedHeckeTower H p)
    {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqa : q ^ a < p) (hrb : r ^ b < p)
    {C : ℝ} (hC : 0 ≤ C)
    (hRank : (12 / ((p : ℝ) - 1)) * H ≤ C) :
    |(12 / ((p : ℝ) - 1)) * vTraceProduct S q r a b| ≤
      4 * C * (q ^ a : ℝ) ^ 2 * (r ^ b : ℝ) ^ 2 := by
  let F : ℝ := C * (q ^ a : ℝ) ^ 2 * (r ^ b : ℝ) ^ 2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hraw (e t : ℕ) (he : e ≤ a) (ht : t ≤ b) :
      |(12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ e) (r ^ t)| ≤ F :=
    raw_trace_bound S hq hr he ht hqa hrb hC hRank
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · have h := hraw a b le_rfl le_rfl
    simpa [vTraceProduct, ha, hb, F, mul_assoc] using
      (h.trans (by nlinarith : F ≤ 4 * F))
  · have h1 := hraw a b le_rfl le_rfl
    have h2 := hraw a (b - 2) le_rfl (Nat.sub_le _ _)
    have h : |(12 / ((p : ℝ) - 1)) *
        (waveTraceProduct S (q ^ a) (r ^ b) -
          waveTraceProduct S (q ^ a) (r ^ (b - 2)))| ≤ 4 * F := by
      rw [mul_sub]
      have ht := abs_sub_le
        ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ b)) 0
        ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ (b - 2)))
      simp only [sub_zero, zero_sub, abs_neg] at ht
      linarith
    simpa [vTraceProduct, ha, hb, F, mul_assoc] using h
  · have h1 := hraw a b le_rfl le_rfl
    have h2 := hraw (a - 2) b (Nat.sub_le _ _) le_rfl
    have h : |(12 / ((p : ℝ) - 1)) *
        (waveTraceProduct S (q ^ a) (r ^ b) -
          waveTraceProduct S (q ^ (a - 2)) (r ^ b))| ≤ 4 * F := by
      rw [mul_sub]
      have ht := abs_sub_le
        ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ b)) 0
        ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ (a - 2)) (r ^ b))
      simp only [sub_zero, zero_sub, abs_neg] at ht
      linarith
    simpa [vTraceProduct, ha, hb, F, mul_assoc] using h
  · have h1 := hraw a b le_rfl le_rfl
    have h2 := hraw a (b - 2) le_rfl (Nat.sub_le _ _)
    have h3 := hraw (a - 2) b (Nat.sub_le _ _) le_rfl
    have h4 := hraw (a - 2) (b - 2) (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h := four_abs_le
      ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ b))
      ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ (b - 2)))
      ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ (a - 2)) (r ^ b))
      ((12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ (a - 2)) (r ^ (b - 2)))
      F h1 h2 h3 h4
    calc
      |(12 / ((p : ℝ) - 1)) * vTraceProduct S q r a b| =
          |(12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ b) -
            (12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ a) (r ^ (b - 2)) -
            (12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ (a - 2)) (r ^ b) +
            (12 / ((p : ℝ) - 1)) * waveTraceProduct S (q ^ (a - 2)) (r ^ (b - 2))| := by
              congr 1
              simp only [vTraceProduct, if_neg ha, if_neg hb]
              ring
      _ ≤ 4 * F := h
      _ = _ := by dsimp [F]; ring

theorem massInnerVAll_bound {q r a b : ℕ}
    (hq : q.Prime) (hr : r.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(massInnerVAll q r a b : ℝ)| ≤
      2 * (q ^ a : ℝ) ^ 2 * (r ^ b : ℝ) ^ 2 := by
  by_cases hpair : (q, a) = (r, b)
  · have hqpow : 1 ≤ (q ^ a : ℝ) := by
      exact_mod_cast (one_le_pow₀ hq.one_le)
    have hlow : (q ^ (a - 1) : ℝ) ≤ (q ^ a : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right hq.one_le (Nat.sub_le a 1))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [massInnerVAll_self hq ha]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ((q ^ a : ℝ) - 1)]
  · rw [massInnerVAll_zero_of_pair_ne hq hr ha hb hpair]
    simp
    positivity

theorem vClassError_bound {H p : ℕ}
    (S : InvolutedHeckeTower H p)
    {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hqa : q ^ a < p) (hrb : r ^ b < p)
    {C : ℝ} (hC : 0 ≤ C)
    (hRank : (12 / ((p : ℝ) - 1)) * H ≤ C) :
    |vClassError S q r a b| ≤
      (4 * C + 2) * (q ^ a : ℝ) ^ 2 * (r ^ b : ℝ) ^ 2 := by
  have hv := normalized_vTraceProduct_bound S hq hr hqa hrb hC hRank
  have hm := massInnerVAll_bound hq hr ha hb
  have hsplit := normalized_vTraceProduct_eq_mass_add_error S q r a b
  have heq : vClassError S q r a b =
      (12 / ((p : ℝ) - 1)) * vTraceProduct S q r a b -
        (massInnerVAll q r a b : ℝ) := by linarith
  rw [heq]
  have ht := abs_sub_le
    ((12 / ((p : ℝ) - 1)) * vTraceProduct S q r a b) 0
    (massInnerVAll q r a b : ℝ)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  calc
    _ ≤ |(12 / ((p : ℝ) - 1)) * vTraceProduct S q r a b| +
        |(massInnerVAll q r a b : ℝ)| := ht
    _ ≤ _ := by nlinarith [hv, hm]

end
end RHClose.WardVClassBound

#print axioms RHClose.WardVClassBound.vClassError_bound
