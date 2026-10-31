import RiemannHypothesis.AnnihilatorAssembly
import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Photon-free positivity alone is RH: the knife's dressed window, with the pole point `¼ = (0 − ½)²` added to its
root list, has `poleMoment = 0`. Scratch (work_swing), not a Solution. -/

namespace RiemannHypothesis.ZoneTwoTaper

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi
open RiemannHypothesis.Annihilator RiemannHypothesis.AnnihilatorTail

/-- `exists_window_weilForm_neg_taper` with the dressed window exposed: the negative window is `annihilatorOp rs g`. -/
theorem exists_window_weilForm_neg_taper_dressed
    (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0)
    (rs : List ℂ)
    (hreal : (annihilatorPoly rs ρ₀).im = 0)
    (hne : annihilatorPoly rs ρ₀ ≠ 0)
    (hann : ∀ ρ' : XiZeros, ρ' ∉ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) →
        (|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) → ((ρ'.val - 1 / 2) ^ 2) ∈ rs) :
    ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x (annihilatorOp rs g) < 0 := by
  classical
  set ρ₀' : XiZeros := ⟨ρ₀, hξ⟩ with hρ₀'def
  have hσ0 : ρ₀.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hσ
  have hstrip : |ρ₀.re - 1 / 2| ≤ 1 / 2 := xiZero_abs_shift_le ρ₀'
  obtain ⟨Mt, hMt0, hMt⟩ := TaperDrift.taper_iteratedDeriv_uniform_bound
  set M : ℝ := |ρ₀.im| + 1 with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; have := abs_nonneg ρ₀.im; linarith
  set A₀ : ℝ := (annihilatorPoly rs ρ₀).re ^ 2 with hA₀def
  have hA₀pos : 0 < A₀ := by
    rw [hA₀def]
    have : (annihilatorPoly rs ρ₀).re ≠ 0 := by
      intro h0
      exact hne (Complex.ext h0 hreal)
    positivity
  set S : ℝ := ∑' ρ : XiZeros, zeroWeight ρ with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg zeroWeight_nonneg
  -- the eventual conditions
  have hdel : (0:ℝ) < |ρ₀.re - 1 / 2| / (8 * Real.pi) := by
    have hπ := Real.pi_pos
    have : (0:ℝ) < |ρ₀.re - 1 / 2| := abs_pos.mpr hσ0
    positivity
  have hfarsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), farConst a M Mt rs * S < A₀ := by
    have hbase := (tendsto_farConst M hM Mt hMt0 rs).mul_const S
    rw [zero_mul] at hbase
    exact hbase.eventually_lt_const hA₀pos
  have hall := (eventually_taper_margin ρ₀ hσ hγ hstrip).and
    ((eventually_le_const hdel).and (eventually_pos_le_one.and hfarsmall))
  obtain ⟨a, hmarg, hadel, ⟨h0, h1⟩, hfs⟩ := hall.exists
  -- the window
  set μ : ℝ := resFreq ρ₀ a with hμdef
  set x : ℝ := windowLevelAt (1 / a) with hxdef
  have hx1 : 1 < x := one_lt_windowLevelAt_inv a h0
  set g : ℝ → ℝ := taperWindow a μ x hx1 with hgdef
  have hgwin : IsWindow x g := isWindow_taperWindow _ _ _ _
  set G : ℝ → ℝ := annihilatorOp rs g with hGdef
  have hGwin : IsWindow x G := isWindow_annihilatorOp hgwin rs
  -- the detuning is small
  have hdetabs : |detuning ρ₀ a| ≤ 1 / 8 := by
    have hπ := Real.pi_pos
    have hdd : detuning ρ₀ a = Real.pi * a / (ρ₀.re - 1 / 2) := rfl
    rw [hdd, abs_div, abs_of_pos (by positivity : (0:ℝ) < Real.pi * a)]
    rw [div_le_iff₀ (abs_pos.mpr hσ0)]
    have hle : a ≤ |ρ₀.re - 1 / 2| / (8 * Real.pi) := hadel
    rw [le_div_iff₀ (by positivity)] at hle
    linarith [hle]
  have hμabs : |μ| ≤ M := by
    rw [hμdef, hMdef]
    have hres : resFreq ρ₀ a = ρ₀.im - detuning ρ₀ a := rfl
    rw [hres]
    calc |ρ₀.im - detuning ρ₀ a| ≤ |ρ₀.im| + |detuning ρ₀ a| := by
          simpa using abs_sub _ _
      _ ≤ |ρ₀.im| + 1 := by linarith [hdetabs]
  -- the margin at ρ₀, dressed
  have hzt_neg : (zeroTransform G ρ₀).re < 0 := by
    rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
    have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
    nlinarith [hA₀pos, hgneg]
  -- the far tail
  refine ⟨x, hx1, g, hgwin, ?_⟩
  refine weilForm_neg_of_annihilated_near_of_dominated_far x hx1 G hGwin ρ₀'
    {ρ' : XiZeros | |ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1}
    hzt_neg ?_ (farConst a M Mt rs) (farConst_nonneg a M hM Mt hMt0 rs h0) ?_ ?_
  · -- annihilated on the near set
    intro ρ' hnear horb
    exact mellinWindow_annihilatorOp_eq_zero hgwin (hann ρ' horb hnear)
  · -- dominated off the near set
    intro ρ' hnear
    have hnot : ¬(|ρ'.val.im - ρ₀.im| ≤ 1 ∨ |ρ'.val.im + ρ₀.im| ≤ 1) := hnear
    push_neg at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hres : μ = ρ₀.im - detuning ρ₀ a := rfl
    have hfar1 : 7 / 8 ≤ |ρ'.val.im + μ| := by
      have hrw : ρ'.val.im + μ = (ρ'.val.im + ρ₀.im) - detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have := abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)
      have h2 : |(ρ'.val.im + ρ₀.im) - detuning ρ₀ a|
          ≥ |ρ'.val.im + ρ₀.im| - |detuning ρ₀ a| := by
        linarith [abs_sub_abs_le_abs_sub (ρ'.val.im + ρ₀.im) (detuning ρ₀ a)]
      linarith [hn2, hdetabs, h2]
    have hfar2 : 7 / 8 ≤ |ρ'.val.im - μ| := by
      have hrw : ρ'.val.im - μ = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by rw [hres]; ring
      rw [hrw]
      have h2 : |(ρ'.val.im - ρ₀.im) + detuning ρ₀ a|
          ≥ |ρ'.val.im - ρ₀.im| - |detuning ρ₀ a| := by
        have := abs_sub_abs_le_abs_sub (ρ'.val.im - ρ₀.im) (-(detuning ρ₀ a))
        rw [abs_neg] at this
        have heq : (ρ'.val.im - ρ₀.im) - (-(detuning ρ₀ a))
            = (ρ'.val.im - ρ₀.im) + detuning ρ₀ a := by ring
        rw [heq] at this
        linarith [this]
      linarith [hn1, hdetabs, h2]
    exact far_term_le a h0 h1 μ M hM hμabs Mt hMt0 hMt rs ρ' hfar1 hfar2
  · -- the domination inequality
    have hdressed : (xiDivisor ρ₀'.val : ℝ) * (zeroTransform G ρ₀'.val).re
        ≤ -A₀ := by
      have hdiv : (1:ℝ) ≤ (xiDivisor ρ₀'.val : ℝ) := by
        exact_mod_cast xiDivisor_pos_of_zero ρ₀'.property
      have hre : (zeroTransform G ρ₀'.val).re = A₀ * (zeroTransform g ρ₀).re := by
        rw [hGdef, re_zeroTransform_annihilatorOp_of_real hgwin rs ρ₀ hreal, ← hA₀def]
      have hgneg : (zeroTransform g ρ₀).re ≤ -1 := hmarg hx1
      rw [hre]
      nlinarith [hdiv, hA₀pos, hgneg]
    linarith [hfs, hdressed]

end RiemannHypothesis.ZoneTwoTaper

namespace RiemannHypothesis.PhotonFree

open MeasureTheory
open RiemannHypothesis.Annihilator RiemannHypothesis.AnnihilatorAssembly RiemannHypothesis.Xi

/-- Photon-free positivity: `W_x ≥ 0` on every window with zero pole moment. -/
def PhotonFreePositivity : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- A root `¼ = (0 − ½)²` in the dressing kills the pole moment. -/
theorem poleMoment_annihilatorOp_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {rs : List ℂ}
    (h : (1 / 4 : ℂ) ∈ rs) : poleMoment (annihilatorOp rs g) = 0 := by
  have hq : ((0 : ℂ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num
  have h0 := ZoneTwoTaper.mellinWindow_annihilatorOp_eq_zero hg (ρ' := 0) (by rw [hq]; exact h)
  unfold ExplicitFormulaWindows.mellinWindow at h0
  have hfun : (fun w : ℝ => ((annihilatorOp rs g w : ℝ) : ℂ) * Complex.exp (((0 : ℂ) - 1 / 2) * (w : ℂ)))
      = fun w : ℝ => (((annihilatorOp rs g w) * Real.exp (-w / 2) : ℝ) : ℂ) := by
    funext w; push_cast; congr 2; ring
  rw [hfun, integral_complex_ofReal] at h0
  unfold poleMoment
  exact_mod_cast h0

/-- **The photon-free knife.** An off-line zero buys a window with zero pole moment and `W_x < 0`. -/
theorem exists_photonFree_window_neg (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilForm x G < 0 := by
  classical
  have hR : (0:ℝ) ≤ 1 := by norm_num
  set L := rootListR 1 hR (⟨ρ₀, hξ⟩ : XiZeros) with hL
  have hfac : (ρ₀ - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
    intro h
    have hm : ρ₀ * (ρ₀ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hm with h1 | h1
    · exact hγ (by rw [h1]; simp)
    · exact hγ (by rw [sub_eq_zero.mp h1]; simp)
  have hc : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one]; congr 1; exact Complex.conj_ofReal 4
  have hq : annPoly ((1 / 4 : ℂ) :: L) ρ₀ ≠ 0 := by
    have hL0 := annPoly_rootListR_ne_zero 1 hR ρ₀ hξ
    unfold annPoly at hL0 ⊢
    rw [List.map_cons, List.prod_cons, hc]
    exact mul_ne_zero (mul_ne_zero hfac hfac) hL0
  obtain ⟨r_φ, hreal, hne⟩ := exists_phantom_root ρ₀ hσ hγ ((1 / 4 : ℂ) :: L) hq
  obtain ⟨x, hx, g, hg, hneg⟩ := ZoneTwoTaper.exists_window_weilForm_neg_taper_dressed ρ₀ hξ hσ hγ
    ((r_φ : ℂ) :: (1 / 4 : ℂ) :: L) hreal hne (by
      intro ρ' horb hband
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      have hmem : ρ' ∈ bandSetR 1 (⟨ρ₀, hξ⟩ : XiZeros) \ orbitSet (⟨ρ₀, hξ⟩ : XiZeros) := by
        refine ⟨?_, horb⟩
        show ρ' ∈ heightBandR 1 (⟨ρ₀, hξ⟩ : XiZeros) ∪ mirrorBandR 1 (⟨ρ₀, hξ⟩ : XiZeros)
        rcases hband with h | h
        · exact Set.mem_union_left _ h
        · refine Set.mem_union_right _ ?_
          show |(-ρ'.val.im) - ρ₀.im| ≤ 1
          have hrw : (-ρ'.val.im) - ρ₀.im = -(ρ'.val.im + ρ₀.im) := by ring
          rw [hrw, abs_neg]
          exact h
      rw [hL]
      simp only [rootListR]
      refine List.mem_map.mpr ⟨ρ', ?_, rfl⟩
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      exact hmem)
  exact ⟨x, hx, _, isWindow_annihilatorOp hg _, poleMoment_annihilatorOp_eq_zero hg (by simp), hneg⟩

/-- **Photon-free positivity is exactly RH** — no payment hypothesis. Forward: the photon-free knife. Backward:
RH ⟹ Stability (the proved explicit formula), restricted to `poleMoment = 0`. -/
theorem photonFree_iff_rh : PhotonFreePositivity ↔ RiemannHypothesis := by
  constructor
  · intro hfree s hs
    by_contra hne
    have hxi : xi s = 0 := (xi_zero_iff s).mpr hs
    obtain ⟨x, hx, G, hG, hG0, hneg⟩ :=
      exists_photonFree_window_neg s hxi hne (xiZero_im_ne_zero hxi)
    have := hfree x hx G hG hG0
    linarith
  · intro h x hx g hg _
    exact TheSwing.stability_of_rh h x hx g hg

/-- **The leaf from photon-free positivity alone** (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem zeta_ne_zero_of_photonFree (h : PhotonFreePositivity) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := photonFree_iff_rh.mp h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

end RiemannHypothesis.PhotonFree

#print axioms RiemannHypothesis.ZoneTwoTaper.exists_window_weilForm_neg_taper_dressed
#print axioms RiemannHypothesis.PhotonFree.exists_photonFree_window_neg
#print axioms RiemannHypothesis.PhotonFree.photonFree_iff_rh
#print axioms RiemannHypothesis.PhotonFree.zeta_ne_zero_of_photonFree
