import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_posDef_continuous_extension -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "BochnerPD" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory Metric Topology Bochner
open scoped ENNReal NNReal BigOperators ComplexConjugate

/-
The uniform-grid Riemann-sum approximation below (`norm_intervalIntegral_sub_smul_le`
through `exists_close_double_sum`) follows the accepted proof of the real-valued twin
of this statement, `ClockRoPE.posDef_continuous_extension`, by PupAtlas. That machinery
is already stated for complex-valued kernels `H : ℝ → ℝ → ℂ` and says nothing about
positive-definiteness, so it transfers unchanged. What is new here is the complex-valued
positive-definiteness step: `Bochner.IsPositiveDefinite` constrains a Hermitian form in
`f` itself rather than in a real kernel read into `ℂ`.
-/

namespace BochnerPD

/-- One-cell rectangle estimate for interval integrals: if `G` is continuous on `[u,v]`
(with `u ≤ v`) and stays within `κ` of `G t` there, then the interval integral is within
`(v-u)·κ` of the rectangle value. -/
lemma norm_intervalIntegral_sub_smul_le {G : ℝ → ℂ} {u v t κ : ℝ} (hu : u ≤ v)
    (ht : t ∈ Set.Icc u v) (hGc : ContinuousOn G (Set.Icc u v))
    (hG : ∀ x ∈ Set.Icc u v, ‖G x - G t‖ ≤ κ) :
    ‖(∫ x in u..v, G x) - (v - u) • G t‖ ≤ (v - u) * κ := by
  have hI : IntervalIntegrable G volume u v := hGc.intervalIntegrable_of_Icc hu
  have h2 : (∫ x in u..v, (G x - G t)) = (∫ x in u..v, G x) - (v - u) • G t := by
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const]
    rw [intervalIntegral.integral_const]
  refine calc ‖(∫ x in u..v, G x) - (v - u) • G t‖
    _ = ‖∫ x in u..v, (G x - G t)‖ := congrArg norm h2.symm
    _ ≤ κ * |v - u| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun x hx => hG x (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hu ▸ hx)))
    _ = (v - u) * κ := by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; ring

/-- Split the integral over `[A 0, A n]` into the sum of integrals over the consecutive cells
`[A i, A (i+1)]`. -/
theorem integral_cells {g : ℝ → ℂ} (hg : Continuous g) (δ : ℝ) (A : ℕ → ℝ)
    (hA : ∀ i, A (i + 1) = A i + δ) : ∀ n : ℕ,
    ∫ x in A 0..(A n), g x = ∑ i ∈ Finset.range n, ∫ x in A i..A (i + 1), g x := by
  intro n
  induction' n with n ih
  · rw [Finset.sum_range_zero]
    exact intervalIntegral.integral_same
  · rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ih]

/-- Re-indexing a sum over `Finset.range n` as a sum over `Fin n`. -/
lemma range_sum_eq_fin_sum {α} [AddCommMonoid α] (n : ℕ) (F : ℕ → α) :
    ∑ i ∈ Finset.range n, F i = ∑ i : Fin n, F i.val := by
  classical
    have himg : ((Finset.univ : Finset (Fin n)).image Fin.val : Finset ℕ) = Finset.range n := by
      ext i
      rw [Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact a.2
      · intro hi
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [← himg]
    exact Finset.sum_image Fin.val_injective.injOn

/-- Two-variable version of `range_sum_eq_fin_sum`. -/
lemma range_double_sum_eq_fin_sum {α} [AddCommMonoid α] (n : ℕ) (F : ℕ → ℕ → α) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j =
      ∑ i : Fin n, ∑ j : Fin n, F i.val j.val := by
  classical
    refine (range_sum_eq_fin_sum n (fun i => ∑ j ∈ Finset.range n, F i j)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact range_sum_eq_fin_sum n (F ↑i)

/-- A continuous kernel's double integral over `[a,b]²` is arbitrarily close to diagonal
Riemann sums on the uniform grid. -/
lemma exists_close_double_sum {H : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (Hc : Continuous (Function.uncurry H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (δ : ℝ) (t : ℕ → ℝ), (0 : ℝ) < (n : ℝ) ∧ δ = (b - a) / (n : ℝ) ∧
      ‖(∫ x in a..b, ∫ y in a..b, H x y) -
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖ ≤ ε := by
  by_cases hlt : a < b
  · set g : ℝ → ℂ := fun x => ∫ y in a..b, H x y with hgdef
    have hg_cont : Continuous g := by
      show Continuous (fun x => ∫ y in a..b, H x y)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' Hc a b
    set L := b - a with hL
    have hL0 : 0 < L := sub_pos.mpr hlt
    obtain ⟨η₁, hη₁0, h1⟩ := Metric.uniformContinuousOn_iff_le.1
        (IsCompact.uniformContinuousOn_of_continuous
          (isCompact_Icc : IsCompact (Set.Icc a b)) hg_cont.continuousOn)
        (ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η₂, hη₂0, h2⟩ := Metric.uniformContinuousOn_iff_le.1
        (IsCompact.uniformContinuousOn_of_continuous
          ((isCompact_Icc : IsCompact (Set.Icc a b)).prod isCompact_Icc) Hc.continuousOn)
        (ε / (2 * L * L)) (div_pos hε (by positivity))
    set η := min η₁ η₂ with hηdef
    have hη0 : 0 < η := lt_min hη₁0 hη₂0
    obtain ⟨n, hn⟩ := exists_nat_gt (L / η)
    have hn0 : (0 : ℝ) < (n : ℝ) := div_pos hL0 hη0 |> lt_of_lt_of_le <| le_of_lt hn
    set δ := L / (n : ℝ) with hδdef
    have hδ0 : 0 < δ := div_pos hL0 hn0
    have hδlt : δ < η := by
      rw [hδdef]
      refine (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr ?_
      rw [mul_comm]
      have h'' := mul_lt_mul_of_pos_right hn hη0
      rwa [div_mul_cancel₀ L (ne_of_gt hη0)] at h''
    have hδlt₁ : δ < η₁ := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδlt₂ : δ < η₂ := lt_of_lt_of_le hδlt (min_le_right _ _)
    have hnb : a + (n : ℝ) * δ = b := by
      rw [hδdef, hL]
      field_simp [hn0.ne']
      linarith
    set t : ℕ → ℝ := fun i => a + (i : ℝ) * δ with htdef
    have ht_eq : ∀ i, t i = a + (i : ℝ) * δ := fun i => rfl
    have htA : ∀ i, t (i + 1) = t i + δ := by
      intro i
      rw [ht_eq, ht_eq]
      show a + ((i + 1 : ℕ) : ℝ) * δ = a + (i : ℝ) * δ + δ
      push_cast
      ring
    have ht0 : t 0 = a := by simp [htdef]
    have htn : t n = b := hnb
    have ht_le : ∀ i j : ℕ, i ≤ j → t i ≤ t j := by
      intro i j hij
      have hmul : (i : ℝ) * δ ≤ (j : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (le_of_lt hδ0)
      rw [ht_eq, ht_eq]
      linarith
    have htag : ∀ i ∈ Finset.range n, t i ∈ Set.Icc a b := by
      intro i hi
      have hinq := Finset.mem_range.mp hi
      rw [← ht0, ← htn]
      exact ⟨ht_le 0 i (Nat.zero_le i), ht_le i n (le_of_lt hinq)⟩
    have hcell_sub : ∀ j ∈ Finset.range n, Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b := by
      intro j hj z hz
      have hinj := Finset.mem_range.mp hj
      refine ⟨le_trans ?_ hz.1, le_trans hz.2 ?_⟩
      · rw [← ht0]
        exact ht_le 0 j (Nat.zero_le j)
      · rw [← htn]
        exact ht_le (j + 1) n (Nat.succ_le_of_lt hinj)
    /- The outer integral of the inner-integrated function is approximated by rectangle sums. -/
    have hκ₁ : ∀ i ∈ Finset.range n,
        ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖ ≤ δ * (ε / (2 * L)) := by
      intro i hi
      have hinq := Finset.mem_range.mp hi
      have hu : t i ≤ t (i + 1) := by rw [htA]; linarith
      have hdif : t (i + 1) - t i = δ := by rw [htA]; ring
      refine calc
        ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖
        _ = ‖(∫ x in t i..t (i + 1), g x) - (t (i + 1) - t i) • g (t i)‖ := by rw [hdif]
        _ ≤ (t (i + 1) - t i) * (ε / (2 * L)) := norm_intervalIntegral_sub_smul_le hu
              ⟨le_refl _, hu⟩ hg_cont.continuousOn fun x hx => ?_
        _ = δ * (ε / (2 * L)) := by rw [hdif]
      have hxi : x ∈ Set.Icc a b := hcell_sub i hi hx
      have hd : dist x (t i) ≤ δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have hx2 : x ≤ t i + δ := by rw [← htA]; exact hx.2
        linarith
      have h' := h1 x hxi (t i) (htag i hi) (le_trans hd (le_of_lt hδlt₁))
      rwa [dist_eq_norm] at h'
    have hA : ‖(∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i)‖ ≤ ε / 2 := by
      have hsplit : ∫ x in a..b, g x = ∑ i ∈ Finset.range n, ∫ x in t i..t (i + 1), g x := by
        rw [← ht0, ← htn]
        exact integral_cells hg_cont δ t htA n
      rw [hsplit, ← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ Finset.range n, ((∫ x in t i..t (i + 1), g x) - δ • g (t i))‖
        _ ≤ ∑ i ∈ Finset.range n, ‖(∫ x in t i..t (i + 1), g x) - δ • g (t i)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, δ * (ε / (2 * L)) :=
              Finset.sum_le_sum fun i hi => hκ₁ i hi
        _ ≤ ε / 2 := by
            have hnd : (n : ℝ) * δ = L := by
              rw [hδdef]
              field_simp [hn0.ne']
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
            field_simp
            norm_num
    /- Each rectangle value is in turn approximated by the inner Riemann sum. -/
    have hci : ∀ i, Continuous (fun y => H (t i) y) := by
      intro i
      have hpg : Continuous (fun y : ℝ => ((t i), y)) :=
        (continuous_const : Continuous (fun _ : ℝ => t i)).prodMk continuous_id
      have hcomp : (fun y : ℝ => H (t i) y) = Function.uncurry H ∘ fun y : ℝ => ((t i), y) := by
        funext y
        rfl
      exact (congrArg Continuous hcomp).mpr (Hc.comp hpg)
    have hκ₂ : ∀ (i : ℕ), i ∈ Finset.range n → ∀ j ∈ Finset.range n,
        ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖ ≤ δ * (ε / (2 * L * L)) := by
      intro i hi j hj
      have hinj := Finset.mem_range.mp hj
      have hu : t j ≤ t (j + 1) := by rw [htA]; linarith
      have hdif : t (j + 1) - t j = δ := by rw [htA]; ring
      refine calc
        ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖
        _ = ‖(∫ y in t j..t (j + 1), H (t i) y) - (t (j + 1) - t j) • H (t i) (t j)‖ := by
              rw [hdif]
        _ ≤ (t (j + 1) - t j) * (ε / (2 * L * L)) := norm_intervalIntegral_sub_smul_le hu
              ⟨le_refl _, hu⟩ (hci i).continuousOn fun y hy => ?_
        _ = δ * (ε / (2 * L * L)) := by rw [hdif]
      have hp : ((t i), y) ∈ Set.Icc a b ×ˢ Set.Icc a b :=
        ⟨htag i hi, hcell_sub j hj hy⟩
      have hq : ((t i), t j) ∈ Set.Icc a b ×ˢ Set.Icc a b := ⟨htag i hi, htag j hj⟩
      have hd : dist ((t i), y) ((t i), t j) ≤ δ := by
        have hy2 : y ≤ t j + δ := by rw [← htA]; exact hy.2
        have hd' : dist y (t j) ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
          linarith
        calc dist ((t i), y) ((t i), t j) = max (dist (t i) (t i)) (dist y (t j)) := Prod.dist_eq
          _ = dist y (t j) := by rw [dist_self, max_eq_right (dist_nonneg : (0 : ℝ) ≤ _)]
          _ ≤ δ := hd'
      have h'' := h2 ((t i), y) hp ((t i), t j) hq (le_trans hd (le_of_lt hδlt₂))
      have hgoal : ‖H (t i) y - H (t i) (t j)‖ ≤ ε / (2 * L * L) := by
        rw [← dist_eq_norm]
        exact h''
      exact hgoal
    have hinner : ∀ i ∈ Finset.range n, ‖g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)‖ ≤
        ε / (2 * L) := by
      intro i hi
      have hspliti : g (t i) = ∑ j ∈ Finset.range n, ∫ y in t j..t (j + 1), H (t i) y := by
        show ∫ y in a..b, H (t i) y = _
        rw [← ht0, ← htn]
        exact integral_cells (hci i) δ t htA n
      rw [hspliti, ← Finset.sum_sub_distrib]
      calc
        ‖∑ j ∈ Finset.range n, ((∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j))‖
        _ ≤ ∑ j ∈ Finset.range n, ‖(∫ y in t j..t (j + 1), H (t i) y) - δ • H (t i) (t j)‖ :=
              norm_sum_le _ _
        _ ≤ ε / (2 * L) := by
            refine calc (∑ j ∈ Finset.range n, ‖(∫ y in t j..t (j + 1), H (t i) y) -
                  δ • H (t i) (t j)‖) ≤ ∑ j ∈ Finset.range n, δ * (ε / (2 * L * L)) :=
                    Finset.sum_le_sum fun j hj => hκ₂ i hi j hj
                _ ≤ ε / (2 * L) := by
                    have hnd : (n : ℝ) * δ = L := by
                      rw [hδdef]
                      field_simp [hn0.ne']
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
                    field_simp
                    norm_num
    have hB : ‖(∑ i ∈ Finset.range n, δ • g (t i)) -
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖ ≤ ε / 2 := by
      have hper : ∀ i ∈ Finset.range n, ‖δ • g (t i) -
          ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖ ≤ δ * (ε / (2 * L)) := by
        intro i hi
        have hfac : δ • g (t i) - ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)) =
            δ • (g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)) := by
          rw [smul_sub]
          rw [Finset.smul_sum]
        calc
          ‖δ • g (t i) - ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖
          _ = ‖δ • (g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j))‖ :=
              congrArg norm hfac
          _ ≤ δ * ‖g (t i) - ∑ j ∈ Finset.range n, δ • H (t i) (t j)‖ :=
              (norm_smul_of_nonneg (le_of_lt hδ0) _).le
          _ ≤ δ * (ε / (2 * L)) :=
              mul_le_mul_of_nonneg_left (hinner i hi) (le_of_lt hδ0)
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ Finset.range n, (δ • g (t i) -
            ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))‖
        _ ≤ ∑ i ∈ Finset.range n, ‖δ • g (t i) -
              ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, δ * (ε / (2 * L)) :=
              Finset.sum_le_sum fun i hi => hper i hi
        _ ≤ ε / 2 := by
            have hnd : (n : ℝ) * δ = L := by
              rw [hδdef]
              field_simp [hn0.ne']
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnd]
            field_simp
            norm_num
    refine ⟨n, δ, t, hn0, hδdef, ?_⟩
    have hineq : (∫ x in a..b, ∫ y in a..b, H x y) -
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)) =
        ((∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i)) +
          (∑ i ∈ Finset.range n, δ • g (t i) -
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))) := by
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hineq]
    have htri := norm_add_le ((∫ x in a..b, g x) - ∑ i ∈ Finset.range n, δ • g (t i))
      ((∑ i ∈ Finset.range n, δ • g (t i)) -
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)))
    linarith [htri, hA, hB]
  · have hab' : a = b := by linarith
    refine ⟨1, (b - a) / ((1 : ℕ) : ℝ), fun _ => a, by norm_num, rfl, ?_⟩
    rw [← hab']
    have hI0 : (∫ x in a..a, ∫ y in a..a, H x y) = 0 := intervalIntegral.integral_same
    have hd0 : ((a - a) / ((1 : ℕ) : ℝ)) = (0 : ℝ) := by norm_num
    rw [hI0, hd0]
    simp only [Finset.sum_range_one, zero_smul, sub_self, norm_zero]
    exact hε.le

end BochnerPD

open BochnerPD

/-- **Continuous extension of positive-definiteness, complex-valued case.** -/
theorem solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f)
    (a b : ℝ) (φ : ℝ → ℂ) (hφ_cont : Continuous φ) :
    (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).im = 0 ∧
    0 ≤ (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).re := by
  set H : ℝ → ℝ → ℂ := fun x y => (starRingEnd ℂ) (φ x) * φ y * f (x - y) with hHdef
  have hHc : Continuous (Function.uncurry H) := by
    show Continuous (fun p : ℝ × ℝ => (starRingEnd ℂ) (φ p.1) * φ p.2 * f (p.1 - p.2))
    fun_prop
  have key : ∀ (u v : ℝ), u ≤ v →
      ((∫ x in u..v, ∫ y in u..v, H x y).im = 0 ∧
        0 ≤ (∫ x in u..v, ∫ y in u..v, H x y).re) := by
    intro u v huv
    have hall : ∀ ε : ℝ, 0 < ε → ∃ S : ℂ, S.im = 0 ∧ 0 ≤ S.re ∧
        ‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ ≤ ε := by
      intro ε hε
      obtain ⟨n, δ, t, hn0, hδeq, happ⟩ := exists_close_double_sum huv hHc hε
      set cvec : Fin n → ℂ := fun i => (δ : ℂ) * φ (t i.val)
      set xvec : Fin n → ℝ := fun i => t i.val
      obtain ⟨him, hre⟩ := hf_pd n xvec cvec
      have hstarδ : (starRingEnd ℂ) (δ : ℂ) = (δ : ℂ) := by simp
      have hterm : ∀ i j : Fin n,
          (δ : ℝ) • ((δ : ℝ) • H (t i.val) (t j.val)) =
            (starRingEnd ℂ) (cvec i) * cvec j * f (xvec i - xvec j) := by
        intro i j
        show (↑δ : ℂ) * (↑δ * ((starRingEnd ℂ) (φ (t ↑i)) * φ (t ↑j) *
            f (t ↑i - t ↑j))) =
          ((starRingEnd ℂ) ((↑δ : ℂ) * φ (t ↑i))) * ((↑δ : ℂ) * φ (t ↑j)) *
            f (t ↑i - t ↑j)
        rw [map_mul, hstarδ]
        ring
      have hsum : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))) =
          ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (cvec i) * cvec j *
            f (xvec i - xvec j) := by
        rw [range_double_sum_eq_fin_sum n (fun i j => (δ : ℝ) • ((δ : ℝ) • H (t i) (t j)))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      have himS : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))).im = 0 :=
        (congrArg Complex.im hsum).trans him
      have hreS : 0 ≤ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j))).re := by
        rw [congrArg Complex.re hsum]
        exact hre
      exact ⟨∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, δ • (δ • H (t i) (t j)),
        himS, hreS, happ⟩
    constructor
    · by_contra hne
      set w := ∫ x in u..v, ∫ y in u..v, H x y with hwdef
      have hz : 0 < |w.im| := abs_pos.mpr hne
      obtain ⟨S, hSim, _, hle⟩ := hall (|w.im| / 2) (half_pos hz)
      have h1' : (w - S).im = w.im := by rw [Complex.sub_im, hSim, sub_zero]
      have h2' : |(w - S).im| ≤ ‖w - S‖ := Complex.abs_im_le_norm _
      rw [h1'] at h2'
      rw [hwdef] at hz hle h2'
      linarith
    · by_contra hneg
      set z := (∫ x in u..v, ∫ y in u..v, H x y).re with hzdef
      have hz : z < 0 := not_le.mp hneg
      have hpos : 0 < -(z / 2) := by linarith
      obtain ⟨S, _, hSre, hle⟩ := hall (-(z / 2)) hpos
      have h1' : ((∫ x in u..v, ∫ y in u..v, H x y) - S).re = z - S.re := by
        rw [Complex.sub_re, hzdef]
      have h2' : |((∫ x in u..v, ∫ y in u..v, H x y) - S).re| ≤
          ‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ := Complex.abs_re_le_norm _
      rw [h1'] at h2'
      have h3' : z - S.re ≥ -‖(∫ x in u..v, ∫ y in u..v, H x y) - S‖ := by
        have htmp : -|z - S.re| ≤ z - S.re := neg_abs_le _
        linarith [h2', htmp]
      have h4' : z ≥ -( -(z / 2)) := by linarith [h3', hle, hSre]
      linarith [hz, h4']
  rcases le_total a b with hab | hba
  · exact key a b hab
  · have hinner : (fun x => ∫ y in a..b, H x y) = (fun x => -(∫ y in b..a, H x y)) := by
      funext x
      exact intervalIntegral.integral_symm b a
    have hsym : (∫ x in a..b, ∫ y in a..b, H x y) = (∫ x in b..a, ∫ y in b..a, H x y) := by
      calc (∫ x in a..b, ∫ y in a..b, H x y)
        _ = -(∫ x in b..a, ∫ y in a..b, H x y) := intervalIntegral.integral_symm b a
        _ = -(∫ x in b..a, -(∫ y in b..a, H x y)) :=
            congrArg (fun F => -(∫ x in b..a, F x)) hinner
        _ = -(-(∫ x in b..a, ∫ y in b..a, H x y)) := by rw [intervalIntegral.integral_neg]
        _ = ∫ x in b..a, ∫ y in b..a, H x y := neg_neg _
    obtain ⟨h1', h2'⟩ := key b a hba
    exact ⟨(congrArg Complex.im hsym).trans h1', by rw [congrArg Complex.re hsym]; exact h2'⟩
