import Mathlib
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_Companion_isWindow_sub
import Theorems.Thm_RH_Companion_poleMoment_sub

/-!
# The window realisation tower is blind to the Fricke defect

`WindowRealisationTower` (the open input of the natural Hodge route) asks, at every scale `x`, for a finite Brandt level
`B x` at one prime `p` and a linear window map `v x` with `weilForm x g = Re ⟪v g, v g⟫` on photon-free windows, Hecke
equivariant (`hecke`) and Fricke-fixed (`fricke_fixed`: `T_p v g = v g`). At `ℓ = p` the two together force
`v (heckeW_p g − g) = T_p v g − v g = 0`. So the Weil form vanishes on the Fricke defect `heckeW_p g − g`, and is blind to it:
`weilForm x (f + t (heckeW_p g − g)) = weilForm x f` for every photon-free window `f`.

Hence the realisation cannot exist as soon as, for every prime `p`, some photon-free window `g` (with `heckeW_p g` a window
at the same level) has `weilForm x (heckeW_p g − g) ≠ 0` (`FrickeVisible`). Classically this holds: on a narrow bump the
archimedean part dominates, and the Fourier multiplier of `heckeW_p` is `2√p cos(τ log p)`, whose square averages to `2p ≠ 1`
at high frequency, so `weilForm (heckeW_p g) ≈ 2p · weilForm g`. That analytic estimate is not in Lean here.
-/

set_option autoImplicit false

open RH.Thesis RH.NaturalHodge RH.NaturalHodgeWiring

namespace RH.RealisationNoGo

theorem isWindow_smul {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (t : ℝ) : IsWindow x (t • h) where
  smooth := hh.smooth.const_smul t
  even := fun w => by simp [hh.even w]
  support := fun w hw => by simp [hh.support w hw]

theorem poleMoment_smul (t : ℝ) (h : ℝ → ℝ) : poleMoment (t • h) = t * poleMoment h := by
  unfold poleMoment
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext w
  simp [mul_assoc]

variable (W : WindowRealisationTower)

/-- **The Fricke defect is a photon-free window.** For a photon-free window `g` at level `x` whose `p`-Hecke image is a
window at level `x`, `heckeW_p g − g` is a photon-free window at level `x`.
Proof path: the natural Hodge route; the direction the realisation's Fricke condition kills. -/
theorem fricke_defect_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) :
    IsWindow x (heckeW W.p g - g) ∧ poleMoment (heckeW W.p g - g) = 0 := by
  refine ⟨RH.Companion.isWindow_sub hg' hg, ?_⟩
  rw [RH.Companion.poleMoment_sub hg' hg, poleMoment_heckeW W.p (W.B x).level_prime.pos hg, hgM]
  ring

/-- **The realisation kills the Fricke defect**: `v (heckeW_p g − g) = 0`.
Proof path: the natural Hodge route; `hecke` at the level prime and `fricke_fixed` together. -/
theorem v_fricke_defect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) : W.v x (heckeW W.p g - g) = 0 := by
  rw [map_sub, W.hecke x hx W.p (W.B x).level_prime g hg hgM hg', W.fricke_fixed x hx g hg hgM, sub_self]

/-- **The Weil form vanishes on the Fricke defect** under a window realisation tower.
Proof path: the natural Hodge route; the realisation forces `weilForm x (heckeW_p g − g) = 0`. -/
theorem weilForm_fricke_defect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) : weilForm x (heckeW W.p g - g) = 0 := by
  obtain ⟨hw, hm⟩ := fricke_defect_window W hg hgM hg'
  rw [W.weil_eq x hx _ hw hm, v_fricke_defect W hx hg hgM hg']
  simp [RH.BrandtTower.ip, RH.BrandtTower.eip]

/-- **The Weil form is blind to the Fricke defect** under a window realisation tower: adding any multiple of
`heckeW_p g − g` to a photon-free window `f` does not change `weilForm x f`.
Proof path: the natural Hodge route; the realisation's quadratic form has the Fricke defect in its kernel. -/
theorem weilForm_blind {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) {f : ℝ → ℝ} (hf : IsWindow x f) (hfM : poleMoment f = 0) (t : ℝ) :
    weilForm x (f + t • (heckeW W.p g - g)) = weilForm x f := by
  obtain ⟨hw, hm⟩ := fricke_defect_window W hg hgM hg'
  have he : f + t • (heckeW W.p g - g) = f - (-t) • (heckeW W.p g - g) := by
    funext w; simp
  have hsw : IsWindow x (f + t • (heckeW W.p g - g)) := by
    rw [he]; exact RH.Companion.isWindow_sub hf (isWindow_smul hw (-t))
  have hsm : poleMoment (f + t • (heckeW W.p g - g)) = 0 := by
    rw [he, RH.Companion.poleMoment_sub hf (isWindow_smul hw (-t)), poleMoment_smul, hm, hfM]; ring
  rw [W.weil_eq x hx _ hsw hsm, W.weil_eq x hx f hf hfM, map_add, map_smul, v_fricke_defect W hx hg hgM hg',
    smul_zero, add_zero]

/-- **Fricke visibility**, the analytic input of the no-go: for every prime `p` there is a photon-free window `g` at some
level `x > 1`, whose `p`-Hecke image is a window at level `x`, on which the Weil form sees the Fricke defect. -/
def FrickeVisible : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x : ℝ, ∃ g : ℝ → ℝ, 1 < x ∧ IsWindow x g ∧ poleMoment g = 0 ∧
    IsWindow x (heckeW p g) ∧ weilForm x (heckeW p g - g) ≠ 0

/-- **The no-go.** Under Fricke visibility, no window realisation tower exists: the open input
`windowRealisation_tower_statement` of the natural Hodge route is false.
Proof path: the natural Hodge route; its open input is inconsistent with the Weil form's response to the level prime. -/
theorem not_windowRealisation_tower (hV : FrickeVisible) : ¬ windowRealisation_tower_statement := by
  rintro ⟨W⟩
  obtain ⟨x, g, hx, hg, hgM, hg', hne⟩ := hV W.p (W.B 2).level_prime
  exact hne (weilForm_fricke_defect W hx hg hgM hg')

end RH.RealisationNoGo
