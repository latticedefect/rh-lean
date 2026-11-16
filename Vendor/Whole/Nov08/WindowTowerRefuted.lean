-- VENDORED from intake/raw/plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean@998c8bf0 (whole file, sealed as it is; source sha256 c5ba29e441f3e2c1e01cae39f3f1ca5132b9f2860dc31a1c32ad16a33cb36054): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-08; Tom: "what else I mean something not obvious").
-- The natural-Hodge route's open input `RH.NaturalHodgeWiring.windowRealisation_tower` is false.
-- A `WindowRealisationTower` writes the Weil form on photon-free windows of level x as `Re ⟪v g, v g⟫` with
-- `v x : (ℝ → ℝ) →ₗ[ℝ] (Fin H → ℂ)`, a finite-dimensional target. The sealed level-2 base proof
-- (`RH.Stitch.B2.photonFree_le_two`, vendored in `Vendor.Nov01.Stitch`) bounds the archimedean integral below by
-- `cert · π ∫ h²` with the rational certificate `cert = 2617545074263/256000000000 > 0`, so the Weil form at level 2
-- is strictly positive on every nonzero photon-free window; a rank count gives a nonzero photon-free window in the
-- kernel of `v 2`, where the realisation says the Weil form is 0.
-- Intake only: not built, not in the DAG.
import Mathlib
import Vendor.Nov01.Stitch
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric

open MeasureTheory Set Real RH.Thesis

namespace RH.Connections.WindowTower

/-- The base certificate, as a real number. -/
noncomputable def cert : ℝ :=
  (RH.Stitch.B2.phiQ 64 : ℝ) + ∑ i ∈ Finset.range 64,
    min 0 ((RH.Stitch.B2.phiQ i : ℝ) - RH.Stitch.B2.phiQ (i + 1)) * (RH.Stitch.B2.thtab (i + 1) : ℝ)

theorem cert_pos_rat : (0 : ℚ) < RH.Stitch.B2.phiQ 64 + ∑ i ∈ Finset.range 64,
    min 0 (RH.Stitch.B2.phiQ i - RH.Stitch.B2.phiQ (i + 1)) * RH.Stitch.B2.thtab (i + 1) := by
  decide +kernel

theorem cert_pos : 0 < cert := by
  have := (Rat.cast_lt (K := ℝ)).mpr cert_pos_rat
  push_cast at this
  simpa [cert] using this

/-- The bathtub bound of `RH.Stitch.B2.arch_nonneg_Q_two`, kept with its constant. -/
theorem arch_lower {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h)
    (hsupp : ∀ w, (RH.Stitch.B2.aQ : ℝ) < |w| → h w = 0)
    (hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)) :
    cert * (π * ∫ w, h w ^ 2) ≤
      ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  have hsq := RH.Thesis.CC.integrable_cosTransform_sq hh
  have hcb := RH.Thesis.CC.cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1 / 4) (T := π * ∫ w, h w ^ 2) (by norm_num) 64
    (fun j => (RH.Stitch.B2.phiQ j : ℝ)) (fun j => (RH.Stitch.B2.thtab j : ℝ))
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (RH.Thesis.CC.plancherel_window hh)
    (by
      intro j hj τ hτ
      apply RH.Stitch.B2.cell64 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply RH.Stitch.B2.tail64
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      exact RH.Stitch.B2.band64 hh hsupp j h1 h2)
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans (le_of_eq ?_) hcb
  unfold cert; ring

/-- **Strict photon-free positivity at every level `1 < x ≤ 2`**: the Weil form is positive on every nonzero
photon-free window, by the sealed base certificate read with its constant (`W_x(g) ≥ cert · ∫ h²`, `g = h/4 − h''`). -/
theorem weilForm_pos_le_two {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) (hne : ∃ w, g w ≠ 0) : 0 < weilForm x g := by
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hcs τ
  have hsupp : ∀ w, (RH.Stitch.B2.aQ : ℝ) < |w| → h w = 0 := by
    intro w hw
    apply hh.support w
    have hlog : Real.log x ≤ 0.694 := by
      have h1 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2
      have h2 := Real.log_two_lt_d9
      norm_num at h2 ⊢
      linarith
    have : (RH.Stitch.B2.aQ : ℝ) = 0.347 := by unfold RH.Stitch.B2.aQ; push_cast; norm_num
    rw [this] at hw
    linarith
  have hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0) := by
    refine (RH.Bet.integrableOn_sq_arch hg).congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [hfour]
  have harch := arch_lower hh hsupp hI
  have hh0 : ∃ w, h w ≠ 0 := by
    by_contra hz
    simp only [not_exists, not_not] at hz
    have hzero : h = fun _ => 0 := funext hz
    obtain ⟨w, hw⟩ := hne
    apply hw
    rw [hgh w, hzero]
    simp
  obtain ⟨w₀, hw₀⟩ := hh0
  have hpos : 0 < ∫ w, h w ^ 2 := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := w₀)
    · exact hh.smooth.continuous.pow 2
    · refine hcs.mono (fun w hw => ?_)
      simp only [Function.mem_support] at hw ⊢
      exact fun h0 => hw (by rw [h0]; ring)
    · intro w; exact sq_nonneg _
    · exact pow_ne_zero 2 hw₀
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  unfold weilForm
  rw [hM, RH.Stitch.B2.primeComb_eq_zero_of_le_two_vendored hx hx2 g hg, e]
  have hc := cert_pos
  have : 0 < (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    apply mul_pos (by positivity)
    exact lt_of_lt_of_le (by positivity) harch
  linarith

/-! ### `2H + 2` independent windows of level 2: symmetric bumps at the points `3r(k + 1)` -/

section family

variable (N : ℕ)

/-- The bump radius `r = 1/(10(N + 1))`. -/
noncomputable def rad : ℝ := 1 / (10 * ((N : ℝ) + 1))

/-- The centres `3r(k + 1)`, `k < N`. -/
noncomputable def ctr (k : Fin N) : ℝ := 3 * rad N * (((k : ℕ) : ℝ) + 1)

lemma rad_pos : 0 < rad N := by unfold rad; positivity

lemma ctr_pos (k : Fin N) : 0 < ctr N k := by unfold ctr; have := rad_pos N; positivity

lemma ctr_add_rad_le (k : Fin N) : ctr N k + rad N ≤ 3 / 10 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hr : rad N * (10 * ((N : ℝ) + 1)) = 1 := by unfold rad; field_simp
  have hr0 := rad_pos N
  unfold ctr
  nlinarith

/-- The bump at `ctr N k`, inner radius `r/2`, outer radius `r`. -/
noncomputable def bump (k : Fin N) : ContDiffBump (ctr N k) :=
  ⟨rad N / 2, rad N, by have := rad_pos N; positivity, by have := rad_pos N; linarith⟩

/-- The `k`-th window: the bump at `ctr N k` plus its mirror. -/
noncomputable def fam (k : Fin N) : ℝ → ℝ := fun w => bump N k w + bump N k (-w)

lemma fam_window (k : Fin N) : IsWindow 2 (fam N k) where
  smooth := (bump N k).contDiff.add ((bump N k).contDiff.comp contDiff_neg)
  even := fun w => by simp only [fam, neg_neg]; ring
  support := fun w hw => by
    have hlog : (3 : ℝ) / 10 < Real.log 2 / 2 := by have := Real.log_two_gt_d9; linarith
    have hb := ctr_add_rad_le N k
    have hc0 := ctr_pos N k
    have h1 : (bump N k).rOut ≤ dist w (ctr N k) := by
      show rad N ≤ dist w (ctr N k)
      rw [Real.dist_eq]
      have := abs_sub_abs_le_abs_sub w (ctr N k)
      rw [abs_of_pos hc0] at this
      linarith
    have h2 : (bump N k).rOut ≤ dist (-w) (ctr N k) := by
      show rad N ≤ dist (-w) (ctr N k)
      rw [Real.dist_eq]
      have := abs_sub_abs_le_abs_sub (-w) (ctr N k)
      rw [abs_of_pos hc0, abs_neg] at this
      linarith
    simp only [fam, (bump N k).zero_of_le_dist h1, (bump N k).zero_of_le_dist h2, add_zero]

lemma fam_ctr (k j : Fin N) : fam N k (ctr N j) = if k = j then 1 else 0 := by
  have hr0 := rad_pos N
  have hmir : bump N k (-ctr N j) = 0 := by
    apply (bump N k).zero_of_le_dist
    show rad N ≤ dist (-ctr N j) (ctr N k)
    rw [Real.dist_eq, show -ctr N j - ctr N k = -(ctr N j + ctr N k) by ring, abs_neg,
      abs_of_pos (by linarith [ctr_pos N j, ctr_pos N k])]
    unfold ctr
    have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold fam
  rw [hmir, add_zero]
  split_ifs with hkj
  · subst hkj
    apply (bump N k).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_self]
    show (0 : ℝ) ≤ rad N / 2
    positivity
  · apply (bump N k).zero_of_le_dist
    show rad N ≤ dist (ctr N j) (ctr N k)
    rw [Real.dist_eq]
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext h).symm
    have hone : 1 ≤ |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have e : ctr N j - ctr N k = 3 * rad N * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) := by unfold ctr; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    nlinarith

lemma window_combo (c : Fin N → ℝ) : IsWindow 2 (fun w => ∑ k, c k * fam N k w) where
  smooth := ContDiff.sum (fun k _ => contDiff_const.mul (fam_window N k).smooth)
  even := fun w => by simp only [(fam_window N _).even]
  support := fun w hw => by simp only [(fam_window N _).support w hw, mul_zero, Finset.sum_const_zero]

lemma combo_ctr (c : Fin N → ℝ) (j : Fin N) : (fun w => ∑ k, c k * fam N k w) (ctr N j) = c j := by
  simp only [fam_ctr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma poleMoment_combo (c : Fin N → ℝ) :
    poleMoment (fun w => ∑ k, c k * fam N k w) = ∑ k, c k * poleMoment (fam N k) := by
  unfold poleMoment
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext w; ring
  · intro k _
    have hcs := RH.Thesis.CC.window_hasCompactSupport (fam_window N k)
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_const.mul (fam_window N k).smooth.continuous).mul (by fun_prop)
    · refine (hcs.mono (fun w hw => ?_))
      simp only [Function.mem_support] at hw ⊢
      exact fun h0 => hw (by rw [h0]; ring)

end family

/-! ### The refutation -/

open RH.NaturalHodgeWiring in
/-- **The natural-Hodge route's open input is false.** No `WindowRealisationTower` exists: at level `2`, the
realisation would make the Weil form vanish on a nonzero photon-free window in the kernel of the finite-rank map `v 2`,
where `weilForm_pos_le_two` makes it positive. -/
theorem not_windowRealisation_tower : ¬ windowRealisation_tower_statement := by
  rintro ⟨R⟩
  let N := 2 * (R.B 2).H + 2
  let S : (Fin N → ℝ) →ₗ[ℝ] (ℝ → ℝ) := ∑ k : Fin N, (LinearMap.proj k).smulRight (fam N k)
  let pm : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin N, (LinearMap.proj k).smulRight (poleMoment (fam N k))
  let Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin (R.B 2).H → ℂ) × ℝ := ((R.v 2).comp S).prod pm
  have hrank : Module.finrank ℝ ((Fin (R.B 2).H → ℂ) × ℝ) < Module.finrank ℝ (Fin N → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self]
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hrank)
  have hS : S c = fun w => ∑ k, c k * fam N k w := by
    funext w; simp [S, Finset.sum_apply]
  have hpm : pm c = ∑ k, c k * poleMoment (fam N k) := by simp [pm]
  have hΦ : Φ c = 0 := LinearMap.mem_ker.mp hc
  have hv : R.v 2 (S c) = 0 := by
    have := congrArg Prod.fst hΦ; simpa [Φ] using this
  have hp : pm c = 0 := by
    have := congrArg Prod.snd hΦ; simpa [Φ] using this
  have hg : IsWindow 2 (fun w => ∑ k, c k * fam N k w) := window_combo N c
  have hM : poleMoment (fun w => ∑ k, c k * fam N k w) = 0 := by
    rw [poleMoment_combo, ← hpm, hp]
  have hne : ∃ w, (fun w => ∑ k, c k * fam N k w) w ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hc0 (funext h)
    exact ⟨ctr N j, by rw [combo_ctr]; exact hj⟩
  have hpos := weilForm_pos_le_two (by norm_num) le_rfl hg hM hne
  have heq := R.weil_eq 2 (by norm_num) _ hg hM
  rw [← hS, hv] at heq
  simp [RH.BrandtTower.ip, RH.BrandtTower.eip] at heq
  rw [hS] at heq
  linarith

end RH.Connections.WindowTower

#print axioms RH.Connections.WindowTower.weilForm_pos_le_two
#print axioms RH.Connections.WindowTower.not_windowRealisation_tower
