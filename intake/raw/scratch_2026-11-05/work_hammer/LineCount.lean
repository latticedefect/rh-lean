import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Theorems.Thm_RH_Hardy_hardy_xiLine

/-! # Counting the zeros on the line against all the zeros

`N(T)` counts the zeros of `ξ` (with multiplicity) in the box `[−1, 2] × [−T, T]`, `N₀(T)` those on `Re s = ½`.
RH says the zeros are exactly the ones on the line: `RH ⟺ ∀ T, N₀(T) = N(T)`. By the argument principle
(`RH.ArgumentPrinciple`) `N(T)` is the boundary integral of `ξ′/ξ` whenever the boundary avoids the zeros. -/

open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

namespace RH.LineCount

/-- The lower-left and upper-right corners of the height-`T` box. -/
def boxLo (T : ℝ) : ℂ := -1 + (-T : ℝ) * I
def boxHi (T : ℝ) : ℂ := 2 + (T : ℝ) * I

theorem xi_ne_zero_somewhere : ∃ s, xi s ≠ 0 := by
  refine ⟨2, fun h => ?_⟩
  obtain ⟨-, -, h1⟩ := (xi_zero_iff 2).mp h
  norm_num at h1

/-- The zeros of `ξ` in the height-`T` box, a finite set. -/
noncomputable def boxZeros (T : ℝ) : Finset ℂ :=
  (finite_zeros_rect xi_differentiable xi_ne_zero_somewhere (boxLo T) (boxHi T)).toFinset

/-- `N(T)`: all zeros of `ξ` in the box, with multiplicity. -/
noncomputable def N (T : ℝ) : ℕ := ∑ ρ ∈ boxZeros T, analyticOrderNatAt xi ρ

/-- `N₀(T)`: the zeros on the critical line, with multiplicity. -/
noncomputable def N₀ (T : ℝ) : ℕ := ∑ ρ ∈ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2), analyticOrderNatAt xi ρ

theorem N₀_le_N (T : ℝ) : N₀ T ≤ N T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- At a zero of `ξ` the order is a positive natural number (`ξ` is entire and not identically zero). -/
theorem analyticOrderNatAt_xi_pos {ρ : ℂ} (h : xi ρ = 0) : 0 < analyticOrderNatAt xi ρ := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  obtain ⟨s₀, hs₀⟩ := xi_ne_zero_somewhere
  have hfin : analyticOrderAt xi ρ ≠ ⊤ := by
    intro htop
    have hloc := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    exact hs₀ (hloc (Set.mem_univ s₀))
  have hne : analyticOrderAt xi ρ ≠ 0 := by
    rw [Ne, (han ρ (Set.mem_univ _)).analyticOrderAt_eq_zero]; exact not_not.mpr h
  rw [analyticOrderNatAt]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hne ⊢
  simp only [ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne)

theorem mem_boxZeros {T : ℝ} {ρ : ℂ} : ρ ∈ boxZeros T ↔ ρ ∈ rect (boxLo T) (boxHi T) ∧ xi ρ = 0 := by
  simp [boxZeros]

/-- **The count reduction**: RH holds iff, at every height, the zeros on the line are all the zeros. -/
theorem riemannHypothesis_iff_count : RiemannHypothesis ↔ ∀ T : ℝ, N₀ T = N T := by
  constructor
  · intro hRH T
    unfold N₀ N
    congr 1
    refine Finset.filter_true_of_mem fun ρ hρ => ?_
    have hz := (mem_boxZeros.mp hρ).2
    obtain ⟨hζ, h0, h1⟩ := (xi_zero_iff ρ).mp hz
    refine hRH ρ hζ ?_ ?_
    · rintro ⟨n, rfl⟩
      have : ((-2 * ((n : ℂ) + 1)) : ℂ).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at h0; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · rintro rfl; norm_num at h1
  · intro hcount
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
    have hs1 : s.re < 1 := by
      by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    have hxi : xi s = 0 := (xi_zero_iff s).mpr ⟨hζ, by linarith, hs1⟩
    set T := |s.im|
    have hmem : s ∈ boxZeros T := by
      refine mem_boxZeros.mpr ⟨?_, hxi⟩
      simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
      refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;>
        linarith [neg_abs_le s.im, le_abs_self s.im]
    have hoff : ¬ s.re = 1 / 2 := by intro h; linarith
    have hlt : N₀ T < N T := by
      unfold N₀ N
      rw [← Finset.sum_filter_add_sum_filter_not (boxZeros T) (fun ρ => ρ.re = 1 / 2)]
      have hpos : 0 < ∑ ρ ∈ (boxZeros T).filter (fun ρ => ¬ ρ.re = 1 / 2), analyticOrderNatAt xi ρ :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨s, Finset.mem_filter.mpr ⟨hmem, hoff⟩, analyticOrderNatAt_xi_pos hxi⟩
      omega
    exact absurd (hcount T) hlt.ne

#print axioms riemannHypothesis_iff_count

/-- **`N(T)` by the argument principle**: when no zero of `ξ` lies on the box's boundary,
`N(T) = (2πi)⁻¹ ∮ ξ′/ξ`. -/
theorem N_eq_rectIntegral (T : ℝ) (hT : 0 ≤ T) (hbd : ∀ s ∈ bdry (boxLo T) (boxHi T), xi s ≠ 0) :
    (N T : ℂ) = (2 * π * I)⁻¹ * rectIntegral (fun s => 1 * logDeriv xi s) (boxLo T) (boxHi T) := by
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable xi_ne_zero_somewhere
    (by simp [boxLo, boxHi]; norm_num) (by simp [boxLo, boxHi]; linarith) hbd (fun _ _ => differentiableAt_const _)]
  simp [N, boxZeros]

#print axioms N_eq_rectIntegral

/-- Hardy's zeros, in increasing order: `t₀ > 0`, `t_{n+1} > t_n`, all with `ξ(½ + i t_n) = 0`. -/
noncomputable def hardySeq : ℕ → ℝ
  | 0 => Classical.choose (RH.Hardy.hardy_xiLine 0)
  | n + 1 => Classical.choose (RH.Hardy.hardy_xiLine (hardySeq n))

theorem hardySeq_zero_pos : 0 < hardySeq 0 := (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).1

theorem hardySeq_lt_succ (n : ℕ) : hardySeq n < hardySeq (n + 1) :=
  (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).1

theorem hardySeq_strictMono : StrictMono hardySeq := strictMono_nat_of_lt_succ hardySeq_lt_succ

theorem xi_hardySeq (n : ℕ) : xi (1 / 2 + (hardySeq n : ℂ) * I) = 0 := by
  cases n with
  | zero => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).2
  | succ n => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).2

/-- **Hardy, counted**: the zeros on the line, with multiplicity, are unbounded: `N₀(T) → ∞`. -/
theorem N₀_unbounded (M : ℕ) : M ≤ N₀ (hardySeq M) := by
  set T := hardySeq M
  set S : Finset ℂ := (Finset.range M).image fun k => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I
  have hinj : Set.InjOn (fun k : ℕ => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I) (Finset.range M) := by
    intro a _ b _ hab
    have := congrArg Complex.im hab
    simp at this
    exact hardySeq_strictMono.injective this
  have hcard : S.card = M := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2) := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    have hkM : hardySeq k < T := hardySeq_strictMono (Finset.mem_range.mp hk)
    have hk0 : 0 < hardySeq k := lt_of_lt_of_le hardySeq_zero_pos (hardySeq_strictMono.monotone (Nat.zero_le k))
    refine Finset.mem_filter.mpr ⟨mem_boxZeros.mpr ⟨?_, xi_hardySeq k⟩, by simp⟩
    simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  calc M = ∑ ρ ∈ S, 1 := by simp [hcard]
    _ ≤ ∑ ρ ∈ S, analyticOrderNatAt xi ρ := Finset.sum_le_sum fun ρ hρ => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρ
        exact analyticOrderNatAt_xi_pos (xi_hardySeq k)
    _ ≤ N₀ T := Finset.sum_le_sum_of_subset hsub

#print axioms N₀_unbounded

end RH.LineCount
