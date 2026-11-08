import Mathlib

/-!
# The counting carry: zeros in the middle of the strip are permanent height defects

Local data stop near both edges of the strip (the boundary layer on the line, the Euler layer far right).
The one exact transfer of information from the middle to the heights is counting. This file proves its core.

* `zetaOrder_mirror`: a zero `ρ` in the strip and its mirror `1 - conj ρ` have the same multiplicity
  (functional equation and conjugation symmetry of `ξ`, transported through orders).
* `heightDefect a b = Σ (multiplicity) - #(odd-order zeros on the line)` over the zeros with height in `[a, b]`:
  all zeros, counted with multiplicity, minus the sign changes of `Ξ`.
* **`even_heightDefect`**: the defect is always even (parity).
* **`two_le_heightDefect`**: every zero off the line in the window costs at least `2`.
* **`heightDefect_eq_zero_iff`**: the defect is `0` iff every zero in the window is on the line and simple.
* **`heightDefect_eq_zero_of_lt_two`**: integrality and parity upgrade any count accurate to `< 2` to an exact one.
* **`riemannHypothesis_of_heightDefect_lt_two`**: if every window has defect `< 2`, RH holds and all zeros are simple.

The de Branges clock on the line:
* `deBrangesLine c t = ξ(1/2 + it) + ξ'(1/2 + it)/c = Ξ(t) - i Ξ'(t)/c`.
* **`deBrangesClock_speed`**: its angular speed is `Im (E'/E) = c (Ξ'² - Ξ Ξ'')/(c² Ξ² + Ξ'²)`.
  The Laguerre expression of the boundary layer is exactly the speed of this clock.
* **`deBrangesClock_forward`**: under strict Laguerre the clock runs strictly forward.
-/

open Complex Real Filter Topology ComplexConjugate

namespace Generations

/-! ### Multiplicities are symmetric -/

lemma riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma riemannXi_eq_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  rw [riemannXi_eq hs0 h1, completed_eq_Gammaℝ_mul h0]
  ring

lemma riemannXi_conj_of_re_pos {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannXi (conj s) = conj (riemannXi s) := by
  have h0' : 0 < (conj s).re := by simpa using h0
  have h1' : conj s ≠ 1 := by
    intro h; apply h1; have := congrArg conj h; simpa using this
  rw [riemannXi_eq_strip h0' h1', riemannXi_eq_strip h0 h1, Gammaℝ_conj, riemannZeta_conj h1]
  simp [map_mul, map_sub, map_one]

/-- In `Re s > 0`, `s ≠ 1`, the orders of `ζ` and `ξ` agree. -/
lemma zetaOrder_eq_xiOrder {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderAt riemannXi ρ = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  set h : ℂ → ℂ := fun s => s * (s - 1) * Gammaℝ s with hh
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hev : riemannXi =ᶠ[𝓝 ρ] h * riemannZeta := by
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with z hz
    rw [riemannXi_eq_strip hz.1 hz.2]
    rfl
  have hpoly : AnalyticAt ℂ (fun s : ℂ => s * (s - 1)) ρ := by fun_prop
  have hha : AnalyticAt ℂ h ρ := hpoly.mul (loop_analyticAt_Gammaℝ h0)
  have hhne : h ρ ≠ 0 := by
    simp only [hh]
    exact mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos h0)
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hha (loop_analyticAt_zeta h1),
    analyticOrderAt_eq_zero.mpr (Or.inr hhne), zero_add]

lemma xiOrder_one_sub (w : ℂ) : analyticOrderAt riemannXi (1 - w) = analyticOrderAt riemannXi w := by
  have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun s : ℂ => 1 - s) w ≠ 0 := by
    rw [deriv_const_sub, deriv_id'']; norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) hg hg'
  have e : (riemannXi ∘ fun s : ℂ => 1 - s) = riemannXi := funext fun s => riemannXi_one_sub s
  rw [e] at h
  exact h.symm

lemma bl_analyticAt_conj_conj {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) :
    AnalyticAt ℂ (fun z => conj (g (conj z))) (conj w) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ (fun z => conj (g (conj z))) (Metric.ball (conj w) r) := by
    intro z hz
    have hz' : dist (conj z) w < r := by
      rw [Metric.mem_ball] at hz
      rw [dist_eq_norm] at hz ⊢
      have : conj z - w = conj (z - conj w) := by simp
      rw [this, Complex.norm_conj]; exact hz
    have h := (hball hz').differentiableAt.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  exact hd.analyticAt (Metric.ball_mem_nhds _ hr)

/-- Conjugation preserves the order of `ξ` at points of `Re > 0`, `≠ 1`. -/
lemma xiOrder_conj {w : ℂ} (h0 : 0 < w.re) (h1 : w ≠ 1) :
    analyticOrderAt riemannXi (conj w) = analyticOrderAt riemannXi w := by
  have hfin : analyticOrderAt riemannXi w ≠ ⊤ := by
    rw [zetaOrder_eq_xiOrder h0 h1]; exact analyticOrderAt_zeta_ne_top h1
  set n := analyticOrderNatAt riemannXi w
  have hn : analyticOrderAt riemannXi w = n := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨g, hga, hg0, hev⟩ := ((differentiable_riemannXi.analyticAt w).analyticOrderAt_eq_natCast).mp hn
  rw [hn, (differentiable_riemannXi.analyticAt (conj w)).analyticOrderAt_eq_natCast]
  refine ⟨fun z => conj (g (conj z)), bl_analyticAt_conj_conj hga, by simpa using hg0, ?_⟩
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hcw : conj w ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    refine ⟨by simpa using h0, ?_⟩
    intro h; apply h1; have := congrArg conj h; simpa using this
  have hev' : ∀ᶠ z in 𝓝 (conj w), riemannXi (conj z) = (conj z - w) ^ n • g (conj z) := by
    have ht : Tendsto (fun z : ℂ => conj z) (𝓝 (conj w)) (𝓝 w) := by
      have := (Complex.continuous_conj.tendsto (conj w)); simpa using this
    exact ht.eventually hev
  filter_upwards [hev', hU.mem_nhds hcw] with z hz hzU
  have hsym : riemannXi z = conj (riemannXi (conj z)) := by
    have hzc0 : 0 < (conj z).re := by simpa using hzU.1
    have hzc1 : conj z ≠ 1 := by
      intro h; apply hzU.2; have := congrArg conj h; simpa using this
    have := riemannXi_conj_of_re_pos hzc0 hzc1
    rw [Complex.conj_conj] at this
    exact this
  rw [hsym, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

/-- **Mirror zeros have equal multiplicity.** -/
theorem zetaOrder_mirror {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta (1 - conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hm0 : 0 < (1 - conj ρ).re := by simp; linarith
  have hm1 : 1 - conj ρ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc0 : 0 < (conj ρ).re := by simpa using h0
  have hc1 : conj ρ ≠ 1 := by intro h; apply hρ1; have := congrArg conj h; simpa using this
  have key : analyticOrderAt riemannZeta (1 - conj ρ) = analyticOrderAt riemannZeta ρ := by
    rw [← zetaOrder_eq_xiOrder hm0 hm1, xiOrder_one_sub, xiOrder_conj h0 hρ1,
      zetaOrder_eq_xiOrder h0 hρ1]
  unfold analyticOrderNatAt
  rw [key]

/-! ### The height defect -/

/-- Defect carried by one zero: its multiplicity, minus one if it is an odd-order zero on the line. -/
noncomputable def zeroDefect (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ - if ρ.re = 1 / 2 ∧ Odd (analyticOrderNatAt riemannZeta ρ) then 1 else 0

/-- **The height defect** of the window `[a, b]`: all zeros with multiplicity, minus the odd-order zeros on
the line (the sign changes of `Ξ`). -/
noncomputable def heightDefect (a b : ℝ) : ℕ := ∑ ρ ∈ (stripZeros_finite a b).toFinset, zeroDefect ρ

lemma zeroDefect_add (ρ : ℂ) (hz : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    zeroDefect ρ + (if ρ.re = 1 / 2 ∧ Odd (analyticOrderNatAt riemannZeta ρ) then 1 else 0)
      = analyticOrderNatAt riemannZeta ρ := by
  have := one_le_zetaOrder hz h1
  unfold zeroDefect
  split_ifs <;> omega

/-- The defect is all zeros counted with multiplicity minus the odd-order zeros on the line. -/
theorem heightDefect_add (a b : ℝ) :
    heightDefect a b + ∑ ρ ∈ (stripZeros_finite a b).toFinset,
        (if ρ.re = 1 / 2 ∧ Odd (analyticOrderNatAt riemannZeta ρ) then 1 else 0)
      = ∑ ρ ∈ (stripZeros_finite a b).toFinset, analyticOrderNatAt riemannZeta ρ := by
  rw [heightDefect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  have h1 : ρ ≠ 1 := by intro h; have := hρ.2.2.1; rw [h] at this; simp at this
  exact zeroDefect_add ρ hρ.1 h1

lemma mirror_mem {a b : ℝ} {ρ : ℂ} (hρ : ρ ∈ stripZeros a b) : 1 - conj ρ ∈ stripZeros a b := by
  obtain ⟨hz, h0, h1, ha, hb⟩ := hρ
  exact ⟨zero_mirror hz h0 h1, by simp; linarith, by simp; linarith, by simpa using ha, by simpa using hb⟩

/-- **Parity.** The height defect is even. -/
theorem even_heightDefect (a b : ℝ) : Even (heightDefect a b) := by
  classical
  set Z := (stripZeros_finite a b).toFinset with hZ
  rw [heightDefect, ← Finset.sum_filter_add_sum_filter_not Z (fun ρ => ρ.re = 1 / 2)]
  refine Even.add ?_ ?_
  · -- on the line: multiplicity minus its parity is even
    refine Finset.even_sum _ (fun ρ hρ => ?_)
    have hre : ρ.re = 1 / 2 := (Finset.mem_filter.mp hρ).2
    unfold zeroDefect
    rcases Nat.even_or_odd (analyticOrderNatAt riemannZeta ρ) with he | ho
    · have hno : ¬ Odd (analyticOrderNatAt riemannZeta ρ) := Nat.not_odd_iff_even.mpr he
      simp only [hno, and_false, if_false, Nat.sub_zero]
      exact he
    · simp only [hre, ho, and_self, if_true]
      obtain ⟨k, hk⟩ := ho
      rw [hk, Nat.add_sub_cancel]
      exact even_two_mul k
  · -- off the line: the mirror involution pairs zeros of equal multiplicity
    have hsum : (∑ ρ ∈ Z.filter (fun ρ => ¬ ρ.re = 1 / 2), ((zeroDefect ρ : ℕ) : ZMod 2)) = 0 := by
      refine Finset.sum_involution (fun ρ _ => 1 - conj ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨hρZ, hre⟩ := Finset.mem_filter.mp hρ
        have hρS : ρ ∈ stripZeros a b := (Set.Finite.mem_toFinset _).mp hρZ
        have hre' : ¬ (1 - conj ρ).re = 1 / 2 := by
          simp; intro h; apply hre; linarith
        unfold zeroDefect
        simp only [hre, hre', false_and, if_false, Nat.sub_zero]
        rw [zetaOrder_mirror hρS.2.1 hρS.2.2.1, ← two_mul]
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      · intro ρ hρ _ h
        obtain ⟨_, hre⟩ := Finset.mem_filter.mp hρ
        have := congrArg Complex.re h
        simp at this
        apply hre; linarith
      · intro ρ hρ
        obtain ⟨hρZ, hre⟩ := Finset.mem_filter.mp hρ
        have hρS : ρ ∈ stripZeros a b := (Set.Finite.mem_toFinset _).mp hρZ
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (mirror_mem hρS), ?_⟩
        simp; intro h; apply hre; linarith
      · intro ρ _
        simp
    rw [← Nat.cast_sum] at hsum
    exact (ZMod.natCast_eq_zero_iff_even).mp hsum

/-- **Every zero off the line costs at least two.** -/
theorem two_le_heightDefect {a b : ℝ} {ρ : ℂ} (hρ : ρ ∈ stripZeros a b) (hre : ρ.re ≠ 1 / 2) :
    2 ≤ heightDefect a b := by
  classical
  set Z := (stripZeros_finite a b).toFinset with hZ
  have hm := mirror_mem hρ
  have hne : 1 - conj ρ ≠ ρ := by
    intro h; have := congrArg Complex.re h; simp at this; apply hre; linarith
  have hρ1 : ρ ≠ 1 := by intro h; have := hρ.2.2.1; rw [h] at this; simp at this
  have hd1 : 1 ≤ zeroDefect ρ := by
    unfold zeroDefect; simp only [hre, false_and, if_false, Nat.sub_zero]
    exact one_le_zetaOrder hρ.1 hρ1
  have hm1 : 1 - conj ρ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [hρ.2.1]
  have hre' : (1 - conj ρ).re ≠ 1 / 2 := by simp; intro h; apply hre; linarith
  have hd2 : 1 ≤ zeroDefect (1 - conj ρ) := by
    unfold zeroDefect; simp only [hre', false_and, if_false, Nat.sub_zero]
    exact one_le_zetaOrder hm.1 hm1
  have hsub : ({ρ, 1 - conj ρ} : Finset ℂ) ⊆ Z := by
    intro z hz
    rw [hZ, Set.Finite.mem_toFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hρ
    · rw [Finset.mem_singleton.mp hz]; exact hm
  have hle := Finset.sum_le_sum_of_subset (f := zeroDefect) hsub
  rw [Finset.sum_pair hne.symm] at hle
  have hdef : heightDefect a b = ∑ x ∈ Z, zeroDefect x := rfl
  omega

/-- **Zero defect ⟺ every zero in the window is on the line and simple.** -/
theorem heightDefect_eq_zero_iff (a b : ℝ) :
    heightDefect a b = 0 ↔
      ∀ ρ ∈ stripZeros a b, ρ.re = 1 / 2 ∧ analyticOrderNatAt riemannZeta ρ = 1 := by
  unfold heightDefect
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h ρ hρ
    have hρ1 : ρ ≠ 1 := by intro e; have := hρ.2.2.1; rw [e] at this; simp at this
    have hmem : ρ ∈ (stripZeros_finite a b).toFinset := (Set.Finite.mem_toFinset _).mpr hρ
    have h0 := h ρ hmem
    have hge := one_le_zetaOrder hρ.1 hρ1
    unfold zeroDefect at h0
    split_ifs at h0 with hc
    · exact ⟨hc.1, by omega⟩
    · omega
  · intro h ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨hre, hord⟩ := h ρ hρ
    unfold zeroDefect
    rw [hord]
    simp [hre]

/-- **Integrality upgrade.** A count accurate to less than `2` is exact. -/
theorem heightDefect_eq_zero_of_lt_two {a b : ℝ} (h : heightDefect a b < 2) : heightDefect a b = 0 := by
  obtain ⟨k, hk⟩ := even_heightDefect a b
  omega

/-- **The counting carry.** If every height window has defect below `2`, then RH holds and every zero in the
critical strip is simple. -/
theorem riemannHypothesis_of_heightDefect_lt_two (h : ∀ a b : ℝ, heightDefect a b < 2) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt riemannZeta ρ = 1 := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ htriv h1
    by_contra hre
    obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
    have hlt := re_lt_one_of_zero hz'
    have hmem : ρ' ∈ stripZeros ρ'.im ρ'.im := ⟨hz', by linarith, hlt, le_rfl, le_rfl⟩
    have := two_le_heightDefect hmem (by linarith)
    have := h ρ'.im ρ'.im
    omega
  · intro ρ hz h0 h1
    have hmem : ρ ∈ stripZeros ρ.im ρ.im := ⟨hz, h0, h1, le_rfl, le_rfl⟩
    exact ((heightDefect_eq_zero_iff ρ.im ρ.im).mp (heightDefect_eq_zero_of_lt_two (h ρ.im ρ.im)) ρ hmem).2

/-! ### The de Branges clock on the line -/

/-- `E_c(1/2 + it) = ξ + ξ'/c` along the critical line. -/
noncomputable def deBrangesLine (c t : ℝ) : ℂ :=
  riemannXi (1 / 2 + (t : ℂ) * I) + deriv riemannXi (1 / 2 + (t : ℂ) * I) / c

/-- Its `t`-derivative. -/
noncomputable def deBrangesLineD (c t : ℝ) : ℂ :=
  deriv riemannXi (1 / 2 + (t : ℂ) * I) * I + deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I) * I / c

theorem hasDerivAt_deBrangesLine (c t : ℝ) : HasDerivAt (deBrangesLine c) (deBrangesLineD c t) t := by
  have h1 := (bl_analyticAt_xi _).differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have h2 := ((bl_analyticAt_xi _).deriv.differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)).div_const
    (c : ℂ)
  exact h1.add h2

/-- On the line, `E_c = Ξ - i Ξ'/c`. -/
theorem deBrangesLine_eq (c t : ℝ) : deBrangesLine c t = (Xi t : ℂ) - I * (XiD t : ℂ) / c := by
  have ha : riemannXi (1 / 2 + (t : ℂ) * I) = (Xi t : ℂ) :=
    Complex.ext (by simp [Xi]) (by rw [Complex.ofReal_im]; exact xi_crit_im t)
  have hb : deriv riemannXi (1 / 2 + (t : ℂ) * I) = -(XiD t : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.neg_im,
        Complex.ofReal_im, Complex.I_im]
      rw [xi_crit_deriv_re t]; ring
    · simp [XiD]
  rw [deBrangesLine, ha, hb]
  ring

/-- **The clock's angular speed is the Laguerre expression.**
`Im (E_c'/E_c) = c (Ξ'² - Ξ Ξ'')/(c² Ξ² + Ξ'²)` on the critical line. -/
theorem deBrangesClock_speed {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (deBrangesLineD c t / deBrangesLine c t).im = c * laguerreXi t / (c ^ 2 * Xi t ^ 2 + XiD t ^ 2) := by
  set X := Xi t
  set D := XiD t
  set r : ℝ := (deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I)).re
  have hE : deBrangesLine c t = (X : ℂ) - I * (D : ℂ) / c := deBrangesLine_eq c t
  have hb : deriv riemannXi (1 / 2 + (t : ℂ) * I) = -(D : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.neg_im,
        Complex.ofReal_im, Complex.I_im]
      rw [xi_crit_deriv_re t]; ring
    · simp [D, XiD]
  have hc2 : deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I) = (r : ℂ) :=
    Complex.ext (by simp [r]) (by rw [Complex.ofReal_im]; exact xi_crit_deriv2_im t)
  have hED : deBrangesLineD c t = (D : ℂ) + I * (r : ℂ) / c := by
    rw [deBrangesLineD, hb, hc2]
    ring_nf; rw [I_sq]; ring
  have hL : laguerreXi t = D ^ 2 + X * r := by
    rw [laguerreXi_eq]; simp only [D, XiD, X, Xi, r]; ring
  rw [hE, hED, hL]
  have hEre : ((X : ℂ) - I * (D : ℂ) / c).re = X := by simp
  have hEim : ((X : ℂ) - I * (D : ℂ) / c).im = -(D / c) := by simp
  have hDre : ((D : ℂ) + I * (r : ℂ) / c).re = D := by simp
  have hDim : ((D : ℂ) + I * (r : ℂ) / c).im = r / c := by simp
  rw [Complex.div_im, Complex.normSq_apply, hEre, hEim, hDre, hDim]
  by_cases hden : c ^ 2 * X ^ 2 + D ^ 2 = 0
  · have hX : X = 0 := by
      have : c ^ 2 * X ^ 2 = 0 := by nlinarith [sq_nonneg (c * X), sq_nonneg D]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hc
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hD : D = 0 := by nlinarith [sq_nonneg (c * X), sq_nonneg D]
    rw [hX, hD]; simp
  · field_simp
    ring

/-- **Under strict Laguerre the de Branges clock runs strictly forward on the line.** -/
theorem deBrangesClock_forward {c : ℝ} (hc : 0 < c) {t : ℝ} (hL : 0 < laguerreXi t) :
    deBrangesLine c t ≠ 0 ∧ 0 < (deBrangesLineD c t / deBrangesLine c t).im := by
  have hnz : c ^ 2 * Xi t ^ 2 + XiD t ^ 2 ≠ 0 := by
    intro h
    have hcx0 := mul_nonneg (sq_nonneg c) (sq_nonneg (Xi t))
    have hd0 := sq_nonneg (XiD t)
    have hcx : c ^ 2 * Xi t ^ 2 = 0 := by linarith
    have hd2 : XiD t ^ 2 = 0 := by linarith
    have hX : Xi t = 0 := by
      rcases mul_eq_zero.mp hcx with h' | h'
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h') hc.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
    have hD : XiD t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd2
    rw [laguerreXi, deriv_Xi, hX, hD] at hL
    simp at hL
  have hpos : 0 < c ^ 2 * Xi t ^ 2 + XiD t ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  refine ⟨?_, ?_⟩
  · rw [deBrangesLine_eq]
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    apply hnz
    have hD : XiD t = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h hc.ne'
    rw [hre, hD]; ring
  · rw [deBrangesClock_speed hc.ne']
    exact div_pos (mul_pos hc hL) hpos

end Generations
