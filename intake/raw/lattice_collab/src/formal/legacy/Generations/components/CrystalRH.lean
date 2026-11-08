import Mathlib

/-!
# The Euler time crystal implies RH — the real theorem (V64)

The ETC ladder (`discovery-msm-2026-10-24/lean/EulerTimeCrystal.lean`) proved its Pairing Lemma for an
abstract list `g : Fin N → ℝ` and left the link to ζ as an "analytic premise (not formalized)". Here the
link is proved: the list is the ordinates of the actual zeros of Mathlib's `riemannZeta` in a window,
each repeated by its analytic multiplicity, and the conclusion is Mathlib's `RiemannHypothesis`.

* `stripZeros a b`: zeros of ζ with `0 < Re ρ < 1`, `a ≤ Im ρ ≤ b`; finite (`stripZeros_finite`).
* `ordinateMultiset a b`: their ordinates, each repeated `analyticOrderNatAt riemannZeta ρ` times.
* `one_le_zetaOrder`: every zero `ρ ≠ 1` has multiplicity `≥ 1` (identity theorem on `ℂ \ {1}`).
* `PerfectCrystal φ a b X`: the ordinates, listed in increasing order with multiplicity as `g 0 ≤ g 1 ≤ …`,
  sit strictly inside consecutive clock cells: `|φ X (g i)/π - (n₀ + i) - c| < 1/2`.
* `ETCConjecture φ`: every window is a perfect crystal at some finite depth.
* **`riemannHypothesis_of_ETC`** and **`zeros_simple_of_ETC`**: for ANY clock `φ`, the ETC conjecture implies RH
  and that every zero in the critical strip is simple.
* `eulerClock X t = θ(t) + Im L_X(1/2 + it)`, `L_X(s) = Σ_{2 ≤ n ≤ X} Λ(n) n^{-s} / log n`: the program's clock.
  `riemannHypothesis_of_eulerTimeCrystal` is the specialization.

Honest reading: the implication holds for every clock, so the clock's arithmetic plays no role in it. All the
content of the program sits in the ETC conjecture itself (issue I2), which is NOT proved.
-/

open Complex Real Filter Topology

namespace Generations

/-- Zeros of ζ in the open critical strip with ordinate in `[a, b]`. -/
def stripZeros (a b : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ a ≤ ρ.im ∧ ρ.im ≤ b}

theorem stripZeros_finite (a b : ℝ) : (stripZeros a b).Finite := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
  refine (zetaReg_zeros_finite hK).subset ?_
  rintro ρ ⟨hz, h0, h1, ha, hb⟩
  have hne : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  refine ⟨Complex.mem_reProdIm.mpr ⟨⟨h0.le, h1.le⟩, ⟨ha, hb⟩⟩, ?_⟩
  show zetaReg ρ = 0
  rw [zetaReg_of_ne hne, hz, mul_zero]

/-- ζ is not locally zero anywhere off its pole: its order at every `ρ ≠ 1` is finite. -/
theorem analyticOrderAt_zeta_ne_top {ρ : ℂ} (h1 : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  have hev : riemannZeta =ᶠ[𝓝 ρ] 0 := by
    have := analyticOrderAt_eq_top.mp htop
    filter_upwards [this] with z hz'
    simpa using hz'
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hAn : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz => loop_analyticAt_zeta hz
  have hEq := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h1 hev
  have h2 : riemannZeta 2 = 0 := hEq (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  rw [riemannZeta_two] at h2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have : (π : ℂ) ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hπ) (by norm_num)
  exact this h2

/-- Every zero of ζ other than `1` has multiplicity at least one (and finite). -/
theorem one_le_zetaOrder {ρ : ℂ} (hz : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have han : AnalyticAt ℂ riemannZeta ρ := loop_analyticAt_zeta h1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨han, hz⟩
  have hnetop := analyticOrderAt_zeta_ne_top h1
  by_contra hlt
  push_neg at hlt
  have h0 : analyticOrderNatAt riemannZeta ρ = 0 := by omega
  apply hne0
  rw [← Nat.cast_analyticOrderNatAt hnetop, h0]
  exact Nat.cast_zero

/-- The ordinates of the window's zeros, each repeated by its multiplicity. -/
noncomputable def ordinateMultiset (a b : ℝ) : Multiset ℝ :=
  ∑ ρ ∈ (stripZeros_finite a b).toFinset, Multiset.replicate (analyticOrderNatAt riemannZeta ρ) ρ.im

lemma count_ordinateMultiset (a b γ : ℝ) :
    (ordinateMultiset a b).count γ =
      ∑ ρ ∈ (stripZeros_finite a b).toFinset, if ρ.im = γ then analyticOrderNatAt riemannZeta ρ else 0 := by
  unfold ordinateMultiset
  rw [Multiset.count_sum']
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  rw [Multiset.count_replicate]

/-- **A perfect Euler time crystal** for the clock `φ` on `[a, b]` at depth `X`. -/
def PerfectCrystal (φ : ℕ → ℝ → ℝ) (a b : ℝ) (X : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Fin N → ℝ) (n₀ : ℤ) (c : ℝ), Monotone g ∧
    Multiset.map g Finset.univ.val = ordinateMultiset a b ∧
    ∀ i : Fin N, |φ X (g i) / π - ((n₀ : ℝ) + i.val) - c| < 1 / 2

/-- **The ETC conjecture** for the clock `φ`: every window becomes a perfect crystal at some finite depth. -/
def ETCConjecture (φ : ℕ → ℝ → ℝ) : Prop := ∀ a b : ℝ, a < b → ∃ X : ℕ, PerfectCrystal φ a b X

/-- A monotone list containing a value twice contains it at two consecutive places. -/
lemma consecutive_of_count {N : ℕ} {g : Fin N → ℝ} (hg : Monotone g) {γ : ℝ}
    (hc : 2 ≤ (Multiset.map g Finset.univ.val).count γ) :
    ∃ i j : Fin N, j.val = i.val + 1 ∧ g i = γ ∧ g j = γ := by
  classical
  rw [Multiset.count_map] at hc
  have hcard : 1 < (Finset.univ.filter (fun i : Fin N => γ = g i)).card := by
    have : (Multiset.filter (fun i : Fin N => γ = g i) Finset.univ.val).card =
        (Finset.univ.filter (fun i : Fin N => γ = g i)).card := rfl
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨i, ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt⟩, rfl, hi.symm, ?_⟩
    have h1 : g i ≤ g ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt⟩ :=
      hg (Fin.mk_le_mk.mpr (Nat.le_succ _) |>.trans_eq' rfl)
    have h2 : g ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt⟩ ≤ g j :=
      hg (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
    linarith
  · refine ⟨j, ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i.isLt⟩, rfl, hj.symm, ?_⟩
    have h1 : g j ≤ g ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i.isLt⟩ :=
      hg (Fin.mk_le_mk.mpr (Nat.le_succ _) |>.trans_eq' rfl)
    have h2 : g ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i.isLt⟩ ≤ g i :=
      hg (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
    linarith

/-- **The pairing step.** In a perfect crystal no ordinate is carried twice. -/
theorem count_le_one_of_perfect {φ : ℕ → ℝ → ℝ} {a b : ℝ} {X : ℕ} (h : PerfectCrystal φ a b X) (γ : ℝ) :
    (ordinateMultiset a b).count γ ≤ 1 := by
  obtain ⟨N, g, n₀, c, hg, hmap, hD⟩ := h
  by_contra hc
  push_neg at hc
  rw [← hmap] at hc
  obtain ⟨i, j, hij, hgi, hgj⟩ := consecutive_of_count hg (γ := γ) (by omega)
  have hi := hD i
  have hj := hD j
  rw [hgi] at hi
  rw [hgj, hij] at hj
  push_cast at hj
  rw [abs_lt] at hi hj
  linarith [hi.1, hi.2, hj.1, hj.2]

/-- The mirror zero: if `ρ` is a zero in the strip, so is `1 - conj ρ`, at the same ordinate. -/
lemma zero_mirror {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - (starRingEnd ℂ) ρ) = 0 := by
  have hc0 : 0 < ((starRingEnd ℂ) ρ).re := by simpa using h0
  have hcn : ∀ n : ℕ, (starRingEnd ℂ) ρ ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc1 : (starRingEnd ℂ) ρ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  rw [riemannZeta_one_sub hcn hc1, riemannZeta_conj hρ1, hz, map_zero, mul_zero]

/-- **The ETC conjecture implies the Riemann hypothesis**, for any clock. -/
theorem riemannHypothesis_of_ETC (φ : ℕ → ℝ → ℝ) (h : ETCConjecture φ) : RiemannHypothesis := by
  intro ρ hρ htriv h1
  by_contra hre
  obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
  have hlt := re_lt_one_of_zero hz'
  set ρ'' : ℂ := 1 - (starRingEnd ℂ) ρ' with hρ''
  have hz'' : riemannZeta ρ'' = 0 := zero_mirror hz' (by linarith) hlt
  have hre'' : ρ''.re = 1 - ρ'.re := by simp [hρ'']
  have him'' : ρ''.im = ρ'.im := by simp [hρ'']
  have hne : ρ' ≠ ρ'' := by
    intro h; have := congrArg Complex.re h; rw [hre''] at this; linarith
  obtain ⟨X, hX⟩ := h (ρ'.im - 1) (ρ'.im + 1) (by linarith)
  have hmem' : ρ' ∈ (stripZeros_finite (ρ'.im - 1) (ρ'.im + 1)).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨hz', by linarith, hlt, by linarith, by linarith⟩
  have hmem'' : ρ'' ∈ (stripZeros_finite (ρ'.im - 1) (ρ'.im + 1)).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hz'', by rw [hre'']; linarith, by rw [hre'']; linarith, by rw [him'']; linarith,
      by rw [him'']; linarith⟩
  have hcount := count_le_one_of_perfect hX ρ'.im
  rw [count_ordinateMultiset] at hcount
  have hsub : ({ρ', ρ''} : Finset ℂ) ⊆ (stripZeros_finite (ρ'.im - 1) (ρ'.im + 1)).toFinset := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hmem'
    · rw [Finset.mem_singleton.mp hz]; exact hmem''
  have hle := Finset.sum_le_sum_of_subset (f := fun ρ => if ρ.im = ρ'.im then analyticOrderNatAt riemannZeta ρ else 0)
    hsub
  rw [Finset.sum_pair hne] at hle
  simp only [him'', if_true] at hle
  have o1 := one_le_zetaOrder hz' h1'
  have o2 := one_le_zetaOrder hz'' (by intro h; have := congrArg Complex.re h; rw [hre''] at this; simp at this; linarith)
  omega

/-- **The ETC conjecture forces every zero in the critical strip to be simple**, for any clock. -/
theorem zeros_simple_of_ETC (φ : ℕ → ℝ → ℝ) (h : ETCConjecture φ) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : analyticOrderNatAt riemannZeta ρ = 1 := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  obtain ⟨X, hX⟩ := h (ρ.im - 1) (ρ.im + 1) (by linarith)
  have hmem : ρ ∈ (stripZeros_finite (ρ.im - 1) (ρ.im + 1)).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨hz, h0, h1, by linarith, by linarith⟩
  have hcount := count_le_one_of_perfect hX ρ.im
  rw [count_ordinateMultiset] at hcount
  have hle := Finset.single_le_sum (f := fun z => if z.im = ρ.im then analyticOrderNatAt riemannZeta z else 0)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [if_true] at hle
  have := one_le_zetaOrder hz hρ1
  omega

/-- The program's Euler clock: `φ_X(t) = θ(t) + Im L_X(1/2 + it)`, `L_X(s) = Σ_{2 ≤ n ≤ X} Λ(n) n^{-s}/log n`. -/
noncomputable def eulerClock (X : ℕ) (t : ℝ) : ℝ :=
  rsTheta t + (∑ n ∈ Finset.Icc 2 X,
    ((ArithmeticFunction.vonMangoldt n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))).im

/-- **The Euler time crystal implies the Riemann hypothesis and simple zeros.** -/
theorem riemannHypothesis_of_eulerTimeCrystal (h : ETCConjecture eulerClock) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt riemannZeta ρ = 1 :=
  ⟨riemannHypothesis_of_ETC eulerClock h, fun _ hz h0 h1 => zeros_simple_of_ETC eulerClock h hz h0 h1⟩

end Generations
