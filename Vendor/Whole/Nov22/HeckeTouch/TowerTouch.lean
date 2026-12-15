-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/TowerTouch.lean@b75b7a677 (whole file, raw).
import Vendor.Nov22.HeckeTouch import Theorems.Thm_RH_HeckeTouch_cusp_abs_le import Theorems.Thm_RH_HeckeTouch_cusp_real_angle import Theorems.Thm_RH_HeckeTouch_photon_eigen import Theorems.Thm_RH_HeckeTouch_cusp_sq_le
import Vendor.Nov21.TowerDoors import Definitions.Def_U64_TowerDoors import Theorems.Thm_RH_TowerDoors_IcosianIwasawa_totalMass_eq import Theorems.Thm_RH_TowerDoors_familyPencil_nonneg

/-!
# TowerTouch — the touch on the Iwasawa tower

On a tower of half-step families at one prime `q` (`RH.TowerDoors.Tower q`: every page is a family at `q` with the bound of
Ramanujan as a field), and on the icosian Iwasawa tower (`RH.TowerDoors.IcosianIwasawa q`: the icosian levels `𝔭ⁿ⁺¹` with
their degeneracy maps), with the touch angle `touch (q + 1) = ½ log q` of the record's Kerr rung:

* `tower_photon_at_touch`: on every page the photon's Hecke value is `q + 1 = 2√q cosh(touch (q + 1))`, the same touch on
  every layer.
* `tower_contraction`: on every page every photon-free vector has `‖T_q u‖ ≤ 2√q ‖u‖ = (q + 1)/cosh(touch) · ‖u‖`: the Hecke
  operator moves the photon by `2√q cosh(touch)` and the photon-free part by at most `2√q`, the gap ratio `cosh(touch)`
  independent of the layer.
* `tower_cusp_below_touch`: on every page every photon-free eigenvalue is `2√q cos θ` at a real angle and stays below the
  touch by at least `(√q − 1)²`; `tower_touch_only_photon`: only the photon reaches the touch, on every layer.
* `pullback_massZero`, `pullback_photon`: on the icosian tower the degeneracy maps carry photon-free vectors to photon-free
  vectors and the photon to the photon, so the photon-free part of each layer sits inside the next.
-/

set_option autoImplicit false

namespace RH.TowerTouch

open YangMills RH.TouchStep RH.TowerDoors RH.HeckeTouch

variable {q : ℕ}

/-- **The same touch on every layer**: page `n`'s photon has Hecke value `q + 1 = 2√q cosh(touch (q + 1))`. -/
theorem tower_photon_at_touch (T : Tower q) (hq : 1 < q) (n : ℕ) (i : T.ι n) :
    ∑ j, ((T.page n).count i j : ℝ) * 1 = 2 * Real.sqrt q * Real.cosh (touch ((q : ℝ) + 1)) := by
  rw [photon_eigen (T.page n) i]
  have h := photon_at_touch (T.page n) (by rw [T.page_q n]; exact hq)
  rw [T.page_q n] at h
  rw [T.page_q n]
  exact h

/-- **The tower's spectral gap ratio is the touch.** On every page, every photon-free vector `u` has
`Σ m (T_q u)² ≤ ((q + 1)/cosh(touch (q + 1)))² Σ m u²`, while the photon is moved by `q + 1 = 2√q cosh(touch)`. On the proof
path it is the Ramanujan bound of every layer read at the ergospheres' touch: the photon at the imaginary angle, the rest
inside the real angles, the ratio `cosh(touch)` the same up the tower. -/
theorem tower_contraction (T : Tower q) (hq : 1 < q) (n : ℕ) (u : T.ι n → ℝ)
    (hu : ∑ i, (T.page n).mass i * u i = 0) :
    ∑ i, (T.page n).mass i * (∑ j, ((T.page n).count i j : ℝ) * u j) ^ 2
      ≤ (((q : ℝ) + 1) / Real.cosh (touch ((q : ℝ) + 1))) ^ 2 * ∑ i, (T.page n).mass i * u i ^ 2 := by
  have h := T.ramanujan n u hu
  have hp := photon_at_touch (T.page n) (by rw [T.page_q n]; exact hq)
  rw [T.page_q n] at h hp
  have hc : 0 < Real.cosh (touch ((q : ℝ) + 1)) := Real.cosh_pos _
  have e : ((q : ℝ) + 1) / Real.cosh (touch ((q : ℝ) + 1)) = 2 * Real.sqrt q := by
    rw [div_eq_iff hc.ne']; linarith
  rw [e, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

/-- **Every layer's photon-free eigenvalues sit at real angles, below the touch by the same gap.** -/
theorem tower_cusp_below_touch (T : Tower q) (hq : 1 < q) (n : ℕ) (v : T.ι n → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, ((T.page n).count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, (T.page n).mass i * v i = 0)
    (hne : v ≠ 0) :
    (∃ θ : ℝ, lam = 2 * Real.sqrt q * Real.cos θ) ∧ (Real.sqrt q - 1) ^ 2 ≤ ((q : ℝ) + 1) - |lam| := by
  have hq0 : 0 < (T.page n).q := by rw [T.page_q n]; omega
  obtain ⟨θ, hθ⟩ := cusp_real_angle (T.page n) hq0 (T.ramanujan n) v lam hv hperp hne
  have h := cusp_abs_le (T.page n) (T.ramanujan n) v lam hv hperp hne
  rw [T.page_q n] at hθ h
  refine ⟨⟨θ, hθ⟩, ?_⟩
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith

/-- **Only the photon reaches the touch, on every layer.** -/
theorem tower_touch_only_photon (T : Tower q) (hq : 1 < q) (n : ℕ) (v : T.ι n → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, ((T.page n).count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0)
    (htouch : |lam| = 2 * Real.sqrt q * Real.cosh (touch ((q : ℝ) + 1))) :
    ∑ i, (T.page n).mass i * v i ≠ 0 := by
  have hq' : 1 < (T.page n).q := by rw [T.page_q n]; exact hq
  refine touch_only_photon (T.page n) hq' (T.ramanujan n) v lam hv hne ?_
  rw [T.page_q n]
  exact htouch

open Classical in
/-- **Photon-free vectors pull back to photon-free vectors** along the icosian tower's degeneracy maps (`mass_down`). -/
theorem pullback_massZero (T : IcosianIwasawa q) (n : ℕ) (u : T.ι n → ℝ)
    (hu : ∑ i, (T.page n).mass i * u i = 0) :
    ∑ j, (T.page (n + 1)).mass j * u (T.down n j) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.down n) (fun j _ => Finset.mem_univ _)]
  have hf : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u (T.down n j)
      = (T.normP : ℝ) * ((T.page n).mass i * u i) := by
    intro i
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), ← Finset.sum_mul, T.mass_down n i]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hf i), ← Finset.mul_sum, hu, mul_zero]

/-- **The photon pulls back to the photon** (the constant vector to the constant vector). -/
theorem pullback_photon (T : IcosianIwasawa q) (n : ℕ) (c : ℝ) :
    (fun j : T.ι (n + 1) => (fun _ : T.ι n => c) (T.down n j)) = fun _ => c := rfl

end RH.TowerTouch

#print axioms RH.TowerTouch.tower_photon_at_touch
#print axioms RH.TowerTouch.tower_contraction
#print axioms RH.TowerTouch.tower_cusp_below_touch
#print axioms RH.TowerTouch.tower_touch_only_photon
#print axioms RH.TowerTouch.pullback_massZero
#print axioms RH.TowerTouch.pullback_photon
