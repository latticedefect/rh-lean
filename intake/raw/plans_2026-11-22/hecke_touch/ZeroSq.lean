import RH_ExplicitPull
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ZeroCountHolds
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.SumIndicatorLeZsumR

/-!
# Under GRH the zeros' `Σ 1/(|ρ| |ρ + 1|)` is bounded at every height

The outside tree counts the zeros of `L(s, χ)` in unit windows (`GlobalTheory.Mem.An.zeroCount_holds`: at most
`C log(q(|t| + 2))` with multiplicity in `|Im ρ − t| ≤ 1`). Splitting the zeros by the windows at heights `±k` as its
`zsumR_recip_le` does, but with weight `1/k²` instead of `1/k`, makes the sum converge. Under GRH every zero has `|ρ| ≥ ½`
and `|ρ + 1| ≥ 3/2`, which handles the zeros of height at most 1.
-/

set_option autoImplicit false

namespace RH.ZeroSq

open GlobalTheory.Mem.An

/-- `Σ_{k=1}^N (1 + log(k + 2))/k²` is bounded uniformly in `N`. On the deep RH route: the window sum of the zeros'
`Σ 1/(|ρ| |ρ + 1|)` converges. -/
theorem sum_log_div_sq_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ,
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) ≤ S := by
  set g : ℕ → ℝ := fun k => ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2)) with hg
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ k + 2)
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by linarith)
  have hgle : ∀ k, g k ≤ 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hg]
    · have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hx0 : (0 : ℝ) < k := by linarith
      have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt hx0.le
      have hs0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hx0
      have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one, Real.sqrt_eq_rpow]
      have hlog : 1 + Real.log (k + 2) ≤ 4 * Real.sqrt k := by
        have h1 : Real.log (Real.sqrt (k + 2)) ≤ Real.sqrt (k + 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
        rw [Real.log_sqrt (by linarith)] at h1
        have h2 : Real.sqrt (k + 2) ≤ 2 * Real.sqrt k := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        linarith
      have h3 : g k ≤ ((k : ℝ) ^ 2)⁻¹ * (4 * Real.sqrt k) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e : ((k : ℝ) ^ 2)⁻¹ * (4 * Real.sqrt k) = 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [hpow]
        field_simp
        nlinarith [hs]
      linarith
  have hsum : Summable g :=
    Summable.of_nonneg_of_le hg0 hgle ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4)
  refine ⟨∑' k, g k, tsum_nonneg hg0, fun N => ?_⟩
  exact hsum.sum_le_tsum _ (fun k _ => hg0 k)

open Classical in
/-- **One zero against the unit windows, weight `1/k²`**: under GRH, a zero `ρ` with `|Im ρ| ≤ T` has
`1/(|ρ| |ρ + 1|) ≤ 2 [|Im ρ| ≤ 1] + Σ_{k=1}^{⌊T⌋} k⁻² ([|Im ρ − k| ≤ 1] + [|Im ρ + k| ≤ 1])`. On the deep RH route: it
turns the zeros' `Σ 1/(|ρ| |ρ + 1|)` into the outside tree's unit-window zero counts. -/
theorem recip_sq_le_windows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ)
    (T : ℝ) (ρ : ℂ) (hρ : ρ ∈ zerosIn χ 0 T) :
    1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 2 * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) +
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) := by
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ ((j : ℝ) ^ 2)⁻¹ * ((if ρ ∈ zerosIn χ (j : ℝ) 1 then 1 else 0) +
      (if ρ ∈ zerosIn χ (-(j : ℝ)) 1 then 1 else 0)) := by
    intro j
    apply mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    apply add_nonneg <;> split_ifs <;> norm_num
  have hS : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) :=
    Finset.sum_nonneg (fun j _ => hnn j)
  have h0 : (0 : ℝ) ≤ 2 * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) := by split_ifs <;> norm_num
  obtain ⟨hre0, hre1, hT, hL⟩ := hρ
  rw [sub_zero] at hT
  have hre : ρ.re = 1 / 2 := hG ρ hre0 hre1 hL
  have hn1 : (1 : ℝ) / 2 ≤ ‖ρ‖ := by
    have h := Complex.abs_re_le_norm ρ
    rwa [hre, abs_of_pos (by norm_num)] at h
  have hn2 : (3 : ℝ) / 2 ≤ ‖ρ + 1‖ := by
    have h := Complex.abs_re_le_norm (ρ + 1)
    rw [Complex.add_re, Complex.one_re, hre, abs_of_pos (by norm_num)] at h
    linarith
  have hi1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have hi2 : |ρ.im| ≤ ‖ρ + 1‖ := by
    have h := Complex.abs_im_le_norm (ρ + 1)
    rwa [Complex.add_im, Complex.one_im, add_zero] at h
  by_cases h1 : |ρ.im| ≤ 1
  · have hmem : ρ ∈ zerosIn χ 0 1 := ⟨hre0, hre1, by rw [sub_zero]; exact h1, hL⟩
    rw [if_pos hmem]
    have hpos : (3 : ℝ) / 4 ≤ ‖ρ‖ * ‖ρ + 1‖ := by nlinarith
    have h2 : 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · replace h1 : 1 < |ρ.im| := not_le.mp h1
    have hk1 : 1 ≤ ⌊|ρ.im|⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact h1.le)
    have hkT : ⌊|ρ.im|⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono hT
    have hkle : (⌊|ρ.im|⌋₊ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
    have hklt : |ρ.im| < ⌊|ρ.im|⌋₊ + 1 := Nat.lt_floor_add_one _
    have hkpos : (0 : ℝ) < ⌊|ρ.im|⌋₊ := by exact_mod_cast hk1
    have hind : (1 : ℝ) ≤ (if ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 then 1 else 0) := by
      rcases le_or_gt 0 ρ.im with him | him
      · have hmem : ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im| = ρ.im := abs_of_nonneg him
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
      · have hmem : ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 := by
          refine ⟨hre0, hre1, ?_, hL⟩
          have hab : |ρ.im| = -ρ.im := abs_of_neg him
          rw [abs_le]
          constructor <;> linarith
        rw [if_pos hmem]
        split_ifs <;> norm_num
    calc 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [one_div, sq]
          exact inv_anti₀ (mul_pos hkpos hkpos)
            (mul_le_mul (hkle.trans hi1) (hkle.trans hi2) hkpos.le (by positivity))
      _ ≤ (((⌊|ρ.im|⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * ((if ρ ∈ zerosIn χ (⌊|ρ.im|⌋₊ : ℝ) 1 then 1 else 0) +
          (if ρ ∈ zerosIn χ (-(⌊|ρ.im|⌋₊ : ℝ)) 1 then 1 else 0)) :=
          le_mul_of_one_le_right (inv_nonneg.mpr (sq_nonneg _)) hind
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
          (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_Icc.mpr ⟨hk1, hkT⟩)
      _ ≤ _ := le_add_of_nonneg_left h0

/-- **The zeros' `Σ 1/(|ρ| |ρ + 1|)` is bounded uniformly in the height under GRH**: for every primitive `χ` mod `q` with
GRH and every height `T ≥ 0`, `Σ_{|γ| ≤ T} 1/(|ρ| |ρ + 1|) ≤ C (log(3q) + 1)`. On the deep RH route: what makes the
front-averaged prime sum's zero sum converge. -/
theorem zsumR_recip_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    RH.ExplicitPull.GRHChi χ → ∀ T : ℝ, 0 ≤ T →
      zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * ‖ρ + 1‖)) ≤ C * (Real.log (3 * q) + 1) := by
  classical
  obtain ⟨C0, hC0⟩ := GlobalTheory.Mem.An.zeroCount_holds
  set D := max C0 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have hZ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      zsumR χ t 1 (fun _ => 1) ≤ D * Real.log (q * (|t| + 2)) := by
    intro q _ χ hχ t
    refine (hC0 q χ hχ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg ?_))
    have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith [abs_nonneg t]
  obtain ⟨S, hS0, hS⟩ := sum_log_div_sq_le
  refine ⟨2 * D * (1 + S) + 1, by positivity, ?_⟩
  intro q _ χ hχ hG T hT
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set M := Real.log (3 * q) + 1 with hM
  have hL3 : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have hM0 : 0 ≤ M := by linarith
  have hfin := GlobalTheory.ExplicitFormulaRight.zfin χ 0 T
  have hfin' : ∀ t : ℝ, (zerosIn χ t 1).Finite := fun t => GlobalTheory.ExplicitFormulaRight.zfin χ t 1
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  set F := hfin.toFinset with hF
  have hsplit : ∀ k : ℕ, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) =
      ((k : ℝ) ^ 2)⁻¹ * (∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0)) := by
    intro k
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hlow : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) ≤ D * M := by
    refine (sum_indicator_le_zsumR χ 0 1 F (hfin' 0)).trans ((hZ q χ hχ 0).trans ?_)
    rw [abs_zero, zero_add]
    have h1 : Real.log (q * 2) ≤ Real.log (3 * q) := Real.log_le_log (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left h1 hD0
    nlinarith
  have hwin : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ *
      ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) ≤
      2 * D * M * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
    intro k _
    rw [hsplit k]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 := (sum_indicator_le_zsumR χ (k : ℝ) 1 F (hfin' _)).trans (hZ q χ hχ k)
    have e2 := (sum_indicator_le_zsumR χ (-(k : ℝ)) 1 F (hfin' _)).trans (hZ q χ hχ (-(k : ℝ)))
    rw [abs_neg] at e2
    rw [abs_of_nonneg hk0] at e1 e2
    have hlog : Real.log (q * (k + 2)) ≤ M * (1 + Real.log (k + 2)) := by
      rw [Real.log_mul (by linarith) (by linarith)]
      have h1 : Real.log q ≤ Real.log (3 * q) := Real.log_le_log (by linarith) (by linarith)
      have h2 : 0 ≤ Real.log (k + 2) := Real.log_nonneg (by linarith)
      nlinarith
    have hDl := mul_le_mul_of_nonneg_left hlog hD0
    have hinv : (0 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have hsum2 : ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
        ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0) ≤
        2 * (D * (M * (1 + Real.log (k + 2)))) := by linarith
    calc _ ≤ ((k : ℝ) ^ 2)⁻¹ * (2 * (D * (M * (1 + Real.log (k + 2))))) :=
          mul_le_mul_of_nonneg_left hsum2 hinv
      _ = _ := by ring
  calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))
      ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (2 * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact mul_le_mul_of_nonneg_left (recip_sq_le_windows χ hG T ρ (hfin.mem_toFinset.mp hρ))
          (Nat.cast_nonneg _)
    _ = 2 * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ 0 1 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (((k : ℝ) ^ 2)⁻¹ *
            ((if ρ ∈ zerosIn χ (k : ℝ) 1 then 1 else 0) + (if ρ ∈ zerosIn χ (-(k : ℝ)) 1 then 1 else 0))) := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [mul_add, Finset.mul_sum]
        ring
    _ ≤ 2 * (D * M) + ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, 2 * D * M * (((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
        have := Finset.sum_le_sum hwin
        linarith
    _ = 2 * D * M * (1 + ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ((k : ℝ) ^ 2)⁻¹ * (1 + Real.log (k + 2))) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ 2 * D * M * (1 + S) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hS ⌊T⌋₊]
    _ ≤ (2 * D * (1 + S) + 1) * M := by nlinarith

end RH.ZeroSq
