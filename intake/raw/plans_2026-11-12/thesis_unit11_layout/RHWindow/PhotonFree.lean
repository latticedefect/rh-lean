import RiemannHypothesis.AnnihilatorAssembly
import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing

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
