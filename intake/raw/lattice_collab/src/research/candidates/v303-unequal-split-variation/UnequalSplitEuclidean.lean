import UnequalSplitPrefix

/-! Euclidean prefix representation and `4 * sqrt N` cost bound (V303 M2). -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

/-! ### Centered prefix definition and boundary helpers -/

def centeredPrefix (N a n : ℕ) : ℝ :=
  prefixInd a n - (a : ℝ) / (N : ℝ) * prefixInd N n

@[simp]
theorem centeredPrefix_zero_right (N n : ℕ) : centeredPrefix N 0 n = 0 := by
  unfold centeredPrefix
  rw [prefixInd_zero_left, Nat.cast_zero, zero_div, zero_mul, sub_zero]

theorem centeredPrefix_self {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    centeredPrefix N N n = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold centeredPrefix
  rw [div_self hN0, one_mul, sub_self]

theorem centeredPrefix_zero_repBounded (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    RepBounded N B (centeredPrefix N 0) :=
  (RepBounded.zero N hB).congr (fun n => (centeredPrefix_zero_right N n).symm)

theorem centeredPrefix_self_repBounded {N : ℕ} (hN : 1 ≤ N) {B : ℝ} (hB : 0 ≤ B) :
    RepBounded N B (centeredPrefix N N) :=
  (RepBounded.zero N hB).congr (fun n => (centeredPrefix_self hN n).symm)

/-! ### Euclidean stage sum and exact division identity -/

def euclideanStageSum (a q r n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range q, prefixRow a (r + j * a) n

theorem euclideanStageSum_eq {N a q r : ℕ} (hN : q * a + r = N) (n : ℕ) :
    euclideanStageSum a q r n =
      prefixInd N n - prefixInd r n - (q : ℝ) * prefixInd a n := by
  have hsum : ∑ j ∈ Finset.range q, prefixRow a (r + j * a) n =
      prefixInd (r + q * a) n - prefixInd r n - (q : ℝ) * prefixInd a n := by
    clear hN
    induction q with
    | zero =>
      rw [Finset.sum_range_zero, Nat.zero_mul, Nat.add_zero, Nat.cast_zero,
        zero_mul, sub_self, sub_zero]
    | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      have hadd : a + (r + q * a) = r + (q + 1) * a := by ring
      unfold prefixRow
      rw [hadd, Nat.cast_add, Nat.cast_one]
      ring
  have hrq : r + q * a = N := by omega
  unfold euclideanStageSum
  rw [hsum, hrq]

theorem centeredPrefix_eq_stage {N a : ℕ} (ha : 1 ≤ a) (haN : a < N) (n : ℕ) :
    centeredPrefix N a n =
      -((a : ℝ) / (N : ℝ)) *
        (euclideanStageSum a (N / a) (N % a) n + centeredPrefix a (N % a) n) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (N / a) * a + N % a = N := by
    rw [mul_comm, Nat.div_add_mod]
  have hdivR : ((N / a : ℕ) : ℝ) * (a : ℝ) + ((N % a : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast hdiv
  have ha_inv : (a : ℝ) * (a : ℝ)⁻¹ = 1 := by
    rw [← div_eq_mul_inv]
    exact div_self ha0
  have hN_inv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := by
    rw [← div_eq_mul_inv]
    exact div_self hN0
  rw [euclideanStageSum_eq hdiv n]
  unfold centeredPrefix
  simp only [div_eq_mul_inv]
  calc prefixInd a n - (a : ℝ) * (N : ℝ)⁻¹ * prefixInd N n
      = (1 : ℝ) * prefixInd a n - (a : ℝ) * (N : ℝ)⁻¹ * prefixInd N n := by ring
    _ = ((N : ℝ) * (N : ℝ)⁻¹) * prefixInd a n - (a : ℝ) * (N : ℝ)⁻¹ * prefixInd N n := by
          rw [hN_inv]
    _ = ((((N / a : ℕ) : ℝ) * (a : ℝ) + ((N % a : ℕ) : ℝ) * 1) * (N : ℝ)⁻¹) * prefixInd a n -
          (a : ℝ) * (N : ℝ)⁻¹ * prefixInd N n := by
          rw [mul_one, hdivR]
    _ = ((((N / a : ℕ) : ℝ) * (a : ℝ) + ((N % a : ℕ) : ℝ) * ((a : ℝ) * (a : ℝ)⁻¹)) *
          (N : ℝ)⁻¹) * prefixInd a n - (a : ℝ) * (N : ℝ)⁻¹ * prefixInd N n := by
          rw [ha_inv]
    _ = -((a : ℝ) * (N : ℝ)⁻¹) *
          ((prefixInd N n - prefixInd (N % a) n - ((N / a : ℕ) : ℝ) * prefixInd a n) +
            (prefixInd (N % a) n - ((N % a : ℕ) : ℝ) * (a : ℝ)⁻¹ * prefixInd a n)) := by
          ring

/-! ### Stage representation bound and step combinator -/

theorem euclideanStageSum_repBounded {N a : ℕ} (ha : 1 ≤ a) :
    RepBounded N (((N / a : ℕ) : ℝ) * Real.sqrt (N : ℝ))
      (euclideanStageSum a (N / a) (N % a)) := by
  have hdiv : (N / a) * a + N % a = N := by
    rw [mul_comm, Nat.div_add_mod]
  have hrow : ∀ j ∈ Finset.range (N / a),
      RepBounded N (Real.sqrt (N : ℝ)) (prefixRow a (N % a + j * a)) := by
    intro j hj
    have hj_lt : j < N / a := Finset.mem_range.mp hj
    have hj1 : j + 1 ≤ N / a := by omega
    have hsum_le : a + (N % a + j * a) ≤ N :=
      calc a + (N % a + j * a)
          = (j + 1) * a + N % a := by ring
        _ ≤ (N / a) * a + N % a :=
            Nat.add_le_add_right (Nat.mul_le_mul_right a hj1) (N % a)
        _ = N := hdiv
    by_cases hb0 : N % a + j * a = 0
    · exact (RepBounded.zero N (Real.sqrt_nonneg (N : ℝ))).congr
        (fun n => by rw [hb0, prefixRow_zero_mid])
    · have hb1 : 1 ≤ N % a + j * a := by omega
      have hp : (a, N % a + j * a) ∈ splitPairs N :=
        mk_mem_splitPairs.mpr ⟨ha, hb1, hsum_le⟩
      exact RepBounded.single_le hp (rho_le_sqrt_of_add_le hsum_le)
  have hB : ∑ _ ∈ Finset.range (N / a), Real.sqrt (N : ℝ) ≤
      ((N / a : ℕ) : ℝ) * Real.sqrt (N : ℝ) :=
    le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact (RepBounded.finset_sum_le (Finset.range (N / a))
    (fun _ => Real.sqrt (N : ℝ)) (fun j => prefixRow a (N % a + j * a))
    hrow hB).congr (fun _ => rfl)

theorem centeredPrefix_step {N a : ℕ} {B : ℝ}
    (ha : 1 ≤ a) (haN : a < N)
    (hrem : RepBounded a B (centeredPrefix a (N % a))) :
    RepBounded N (Real.sqrt (N : ℝ) + ((a : ℝ) / (N : ℝ)) * B) (centeredPrefix N a) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hdiv_nn : 0 ≤ (a : ℝ) / (N : ℝ) := div_nonneg ha_nn hN_nn
  have hqa_le : (N / a) * a ≤ N := by
    have hdiv : (N / a) * a + N % a = N := by rw [mul_comm, Nat.div_add_mod]
    omega
  have hqa_leR : ((N / a : ℕ) : ℝ) * (a : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hqa_le
  have hprod_le : ((a : ℝ) / (N : ℝ)) * ((N / a : ℕ) : ℝ) ≤ 1 := by
    calc ((a : ℝ) / (N : ℝ)) * ((N / a : ℕ) : ℝ)
        = ((a : ℝ) * (N : ℝ)⁻¹) * ((N / a : ℕ) : ℝ) := by rw [div_eq_mul_inv]
      _ = (((N / a : ℕ) : ℝ) * (a : ℝ)) * (N : ℝ)⁻¹ := by ring
      _ ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hqa_leR (inv_nonneg.mpr hN_nn)
      _ = (N : ℝ) / (N : ℝ) := (div_eq_mul_inv (N : ℝ) (N : ℝ)).symm
      _ = 1 := div_self hN0
  have hstage : RepBounded N (((N / a : ℕ) : ℝ) * Real.sqrt (N : ℝ))
      (euclideanStageSum a (N / a) (N % a)) :=
    euclideanStageSum_repBounded ha
  have hremN : RepBounded N B (centeredPrefix a (N % a)) :=
    RepBounded.mono_L (le_of_lt haN) hrem
  have hscaled := RepBounded.smul (-((a : ℝ) / (N : ℝ))) (hstage.add hremN)
  have hbound : |-((a : ℝ) / (N : ℝ))| *
      (((N / a : ℕ) : ℝ) * Real.sqrt (N : ℝ) + B) ≤
      Real.sqrt (N : ℝ) + ((a : ℝ) / (N : ℝ)) * B := by
    rw [abs_neg, abs_of_nonneg hdiv_nn]
    calc ((a : ℝ) / (N : ℝ)) * (((N / a : ℕ) : ℝ) * Real.sqrt (N : ℝ) + B)
        = (((a : ℝ) / (N : ℝ)) * ((N / a : ℕ) : ℝ)) * Real.sqrt (N : ℝ) +
            ((a : ℝ) / (N : ℝ)) * B := by ring
      _ ≤ 1 * Real.sqrt (N : ℝ) + ((a : ℝ) / (N : ℝ)) * B :=
          add_le_add
            (mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg (N : ℝ))) le_rfl
      _ = Real.sqrt (N : ℝ) + ((a : ℝ) / (N : ℝ)) * B := by ring
  exact (hscaled.mono_bound hbound).congr
    (fun n => (centeredPrefix_eq_stage ha haN n).symm)

/-! ### Uniform `4 * sqrt N` prefix representation bound -/

private theorem ratio_mul_sqrt_le {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    ((m : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmR : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
  have hratio_le : (m : ℝ) / (N : ℝ) ≤ 1 := by
    calc (m : ℝ) / (N : ℝ)
        = (m : ℝ) * (N : ℝ)⁻¹ := div_eq_mul_inv (m : ℝ) (N : ℝ)
      _ ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmR (inv_nonneg.mpr hN_nn)
      _ = (N : ℝ) / (N : ℝ) := (div_eq_mul_inv (N : ℝ) (N : ℝ)).symm
      _ = 1 := div_self hN0
  calc ((m : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ)
      ≤ 1 * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right hratio_le (Real.sqrt_nonneg (m : ℝ))
    _ = Real.sqrt (m : ℝ) := one_mul _
    _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hmR

private theorem ratio_mul_four_sqrt_le {N m : ℕ} (hN : 1 ≤ N) (h2m : 2 * m ≤ N) :
    ((m : ℝ) / (N : ℝ)) * (4 * Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm : m ≤ N := by omega
  have hmR : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
  have h2mR : 2 * (m : ℝ) ≤ (N : ℝ) := by
    calc 2 * (m : ℝ)
        = (m : ℝ) + (m : ℝ) := by ring
      _ = ((m + m : ℕ) : ℝ) := (Nat.cast_add m m).symm
      _ ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have h2ratio_le : (2 * (m : ℝ)) * (N : ℝ)⁻¹ ≤ 1 := by
    calc (2 * (m : ℝ)) * (N : ℝ)⁻¹
        ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h2mR (inv_nonneg.mpr hN_nn)
      _ = (N : ℝ) / (N : ℝ) := (div_eq_mul_inv (N : ℝ) (N : ℝ)).symm
      _ = 1 := div_self hN0
  have hprod_le : ((2 * (m : ℝ)) * (N : ℝ)⁻¹) * Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
    calc ((2 * (m : ℝ)) * (N : ℝ)⁻¹) * Real.sqrt (m : ℝ)
        ≤ 1 * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right h2ratio_le (Real.sqrt_nonneg (m : ℝ))
      _ = Real.sqrt (m : ℝ) := one_mul _
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hmR
  calc ((m : ℝ) / (N : ℝ)) * (4 * Real.sqrt (m : ℝ))
      = ((m : ℝ) * (N : ℝ)⁻¹) * (4 * Real.sqrt (m : ℝ)) := by rw [div_eq_mul_inv]
    _ = 2 * (((2 * (m : ℝ)) * (N : ℝ)⁻¹) * Real.sqrt (m : ℝ)) := by ring
    _ ≤ 2 * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_le (by norm_num)

theorem centeredPrefix_repBounded {N a : ℕ} (hN : 1 ≤ N) (ha : a ≤ N) :
    RepBounded N (4 * Real.sqrt (N : ℝ)) (centeredPrefix N a) := by
  suffices hmain : ∀ K M : ℕ, M ≤ K → 1 ≤ M → ∀ b : ℕ, b ≤ M →
      RepBounded M (4 * Real.sqrt (M : ℝ)) (centeredPrefix M b) from
    hmain N N le_rfl hN a ha
  intro K
  induction K with
  | zero =>
    intro M hMK hM
    omega
  | succ K ihK =>
    intro M hMK hM b hb
    have ih : ∀ M' : ℕ, M' < M → 1 ≤ M' → ∀ b' : ℕ, b' ≤ M' →
        RepBounded M' (4 * Real.sqrt (M' : ℝ)) (centeredPrefix M' b') :=
      fun M' hlt => ihK M' (by omega)
    have hB_nn : 0 ≤ 4 * Real.sqrt (M : ℝ) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg (M : ℝ))
    by_cases hb0 : b = 0
    · rw [hb0]
      exact centeredPrefix_zero_repBounded M hB_nn
    · by_cases hbM_eq : b = M
      · rw [hbM_eq]
        exact centeredPrefix_self_repBounded hM hB_nn
      · have hb1 : 1 ≤ b := by omega
        have hbM : b < M := by omega
        let r := M % b
        have hr_lt_b : r < b := Nat.mod_lt M (by omega)
        by_cases h2b : 2 * b ≤ M
        · have hrem : RepBounded b (4 * Real.sqrt (b : ℝ)) (centeredPrefix b r) :=
            ih b hbM hb1 r (le_of_lt hr_lt_b)
          have hstep : RepBounded M
              (Real.sqrt (M : ℝ) + ((b : ℝ) / (M : ℝ)) * (4 * Real.sqrt (b : ℝ)))
              (centeredPrefix M b) :=
            centeredPrefix_step hb1 hbM hrem
          have hcost : Real.sqrt (M : ℝ) +
              ((b : ℝ) / (M : ℝ)) * (4 * Real.sqrt (b : ℝ)) ≤
              4 * Real.sqrt (M : ℝ) := by
            calc Real.sqrt (M : ℝ) + ((b : ℝ) / (M : ℝ)) * (4 * Real.sqrt (b : ℝ))
                ≤ Real.sqrt (M : ℝ) + 2 * Real.sqrt (M : ℝ) :=
                  add_le_add le_rfl (ratio_mul_four_sqrt_le hM h2b)
              _ = 3 * Real.sqrt (M : ℝ) := by ring
              _ ≤ 4 * Real.sqrt (M : ℝ) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg (M : ℝ))
          exact hstep.mono_bound hcost
        · have hdiv : (M / b) * b + r = M := by
            change (M / b) * b + M % b = M
            rw [mul_comm, Nat.div_add_mod]
          have hq_pos : 1 ≤ M / b :=
            (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
              (by rw [one_mul]; exact le_of_lt hbM)
          have hq_lt2 : M / b < 2 := by
            by_contra hq2
            have h2le : 2 * b ≤ (M / b) * b :=
              Nat.mul_le_mul_right b (by omega : 2 ≤ M / b)
            omega
          have hq1 : M / b = 1 := by omega
          rw [hq1, one_mul] at hdiv
          have hr1 : 1 ≤ r := by omega
          have hr_lt_M : r < M := by omega
          have h2r : 2 * r ≤ M := by omega
          have hs_le_r : b % r ≤ r := le_of_lt (Nat.mod_lt b (by omega))
          have hres : RepBounded r (4 * Real.sqrt (r : ℝ)) (centeredPrefix r (b % r)) :=
            ih r hr_lt_M hr1 (b % r) hs_le_r
          have hrem : RepBounded b
              (Real.sqrt (b : ℝ) + ((r : ℝ) / (b : ℝ)) * (4 * Real.sqrt (r : ℝ)))
              (centeredPrefix b r) :=
            centeredPrefix_step hr1 hr_lt_b hres
          have hstep : RepBounded M
              (Real.sqrt (M : ℝ) + ((b : ℝ) / (M : ℝ)) *
                (Real.sqrt (b : ℝ) + ((r : ℝ) / (b : ℝ)) * (4 * Real.sqrt (r : ℝ))))
              (centeredPrefix M b) :=
            centeredPrefix_step hb1 hbM hrem
          have hcancel : ((b : ℝ) / (M : ℝ)) *
              (Real.sqrt (b : ℝ) + ((r : ℝ) / (b : ℝ)) * (4 * Real.sqrt (r : ℝ))) =
              ((b : ℝ) / (M : ℝ)) * Real.sqrt (b : ℝ) +
                ((r : ℝ) / (M : ℝ)) * (4 * Real.sqrt (r : ℝ)) := by
            have hb0R : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hb_inv : (b : ℝ) * (b : ℝ)⁻¹ = 1 := by
              rw [← div_eq_mul_inv]
              exact div_self hb0R
            simp only [div_eq_mul_inv]
            calc ((b : ℝ) * (M : ℝ)⁻¹) *
                  (Real.sqrt (b : ℝ) + ((r : ℝ) * (b : ℝ)⁻¹) * (4 * Real.sqrt (r : ℝ)))
                = ((b : ℝ) * (M : ℝ)⁻¹) * Real.sqrt (b : ℝ) +
                    ((b : ℝ) * (b : ℝ)⁻¹) *
                      (((r : ℝ) * (M : ℝ)⁻¹) * (4 * Real.sqrt (r : ℝ))) := by ring
              _ = ((b : ℝ) * (M : ℝ)⁻¹) * Real.sqrt (b : ℝ) +
                    1 * (((r : ℝ) * (M : ℝ)⁻¹) * (4 * Real.sqrt (r : ℝ))) := by rw [hb_inv]
              _ = ((b : ℝ) * (M : ℝ)⁻¹) * Real.sqrt (b : ℝ) +
                    ((r : ℝ) * (M : ℝ)⁻¹) * (4 * Real.sqrt (r : ℝ)) := by ring
          have hcost : Real.sqrt (M : ℝ) + ((b : ℝ) / (M : ℝ)) *
              (Real.sqrt (b : ℝ) + ((r : ℝ) / (b : ℝ)) * (4 * Real.sqrt (r : ℝ))) ≤
              4 * Real.sqrt (M : ℝ) := by
            rw [hcancel]
            have h1 : ((b : ℝ) / (M : ℝ)) * Real.sqrt (b : ℝ) ≤ Real.sqrt (M : ℝ) :=
              ratio_mul_sqrt_le hM hb
            have h2 : ((r : ℝ) / (M : ℝ)) * (4 * Real.sqrt (r : ℝ)) ≤
                2 * Real.sqrt (M : ℝ) :=
              ratio_mul_four_sqrt_le hM h2r
            calc Real.sqrt (M : ℝ) + (((b : ℝ) / (M : ℝ)) * Real.sqrt (b : ℝ) +
                    ((r : ℝ) / (M : ℝ)) * (4 * Real.sqrt (r : ℝ)))
                ≤ Real.sqrt (M : ℝ) + (Real.sqrt (M : ℝ) + 2 * Real.sqrt (M : ℝ)) :=
                  add_le_add le_rfl (add_le_add h1 h2)
              _ = 4 * Real.sqrt (M : ℝ) := by ring
          exact hstep.mono_bound hcost

end DesertTargetAudit.UnequalSplit

end
