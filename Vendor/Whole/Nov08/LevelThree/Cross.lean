-- MOVED from intake/raw/plans_2026-11-08/level_three/Cross.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov08.LevelThree.MatrixForm
import Theorems.Thm_RH_Bet_integrableOn_sq_arch

/-!
# Cross: the level-3 form between a window and a polynomial piece, in window space

Tom: "Coupling bound", "no margin exact indentities".

The coupling of the level-3 certificate is the cross term `B(q, g) = (1/π) ∫₀^∞ q̂ ĝ K₂` between a polynomial piece `q = p 1_{(−r,r)}`
and a window `g`. A window plus a piece has the five spectral facts of `Arch.lean` (`spectral_window_add_piece`): the cutoff windows
`g + p χ_{r,s_k}` converge to it, and the sealed window identities pass to the limit. So the window-space value
`W(f) = k(0) ∫ f² + E(f) − √2 log 2 · A_f(log 2)` is the form on `g ± q` (`form_of_spectral`), and by polarisation
`B(q, g) = (W(g + q) − W(g − q))/4` exactly (`cross_window_piece`).

Intake (not built). Compile after `MatrixForm.lean`'s scratch module (`lake env lean -R intake/raw/plans_2026-11-08 -o
.lake/level3_scratch/level_three/MatrixForm.olean intake/raw/plans_2026-11-08/level_three/MatrixForm.lean` under the same
`LEAN_PATH`): `lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/level3_scratch lean intake/raw/plans_2026-11-08/level_three/Cross.lean'`.
-/

open MeasureTheory Filter Topology RH.Thesis

namespace RH.LevelThree

/-- The window-space value of the level-3 form: `W(f) = k(0) ∫ f² + E(f) − √2 log 2 · A_f(log 2)`. -/
noncomputable def Wf (f : ℝ → ℝ) : ℝ :=
  archKernel 0 * (∫ w, f w ^ 2) + RH.Thesis.LevyEnergy.levyEnergy f
    - Real.sqrt 2 * Real.log 2 * autocorr f (Real.log 2)

/-! ## The form for any `Spectral` function -/

theorem integrableOn_sq_cos_of_spectral {f : ℝ → ℝ} (hS : Spectral f) (u : ℝ) :
    IntegrableOn (fun τ => cosTransform f τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
  refine hS.sq.mono' ((hS.cont.pow 2).mul (Real.continuous_cos.comp
    (continuous_id.mul continuous_const))).aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

theorem integrableOn_sq_K2_of_spectral {f : ℝ → ℝ} (hS : Spectral f) :
    IntegrableOn (fun τ => cosTransform f τ ^ 2 * RH.RungTwo.K2 τ) (Set.Ioi 0) := by
  have h := hS.arch.sub ((integrableOn_sq_cos_of_spectral hS (Real.log 2)).const_mul (Real.sqrt 2 * Real.log 2))
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]; unfold RH.RungTwo.K2; ring

/-- **The form of a `Spectral` function in window space**: `(1/π) ∫₀^∞ f̂² K₂ = W(f)`. -/
theorem form_of_spectral {f : ℝ → ℝ} (hS : Spectral f) :
    (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform f τ ^ 2 * RH.RungTwo.K2 τ = Wf f := by
  have hcos := integrableOn_sq_cos_of_spectral hS (Real.log 2)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform f τ ^ 2 * RH.RungTwo.K2 τ =
      (∫ τ in Set.Ioi (0 : ℝ), cosTransform f τ ^ 2 * archKernel τ) -
        Real.sqrt 2 * Real.log 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform f τ ^ 2 * Real.cos (τ * Real.log 2) := by
    rw [← integral_const_mul, ← integral_sub hS.arch (hcos.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    unfold RH.RungTwo.K2; ring
  unfold Wf
  rw [hsplit, mul_sub, arch_eq_levy_of_spectral hS, hS.auto (Real.log 2)]
  ring

/-! ## A window plus a piece is `Spectral` -/

theorem piece_neg (p : ℝ → ℝ) (r : ℝ) : piece (fun w => -p w) r = fun w => -piece p r w := by
  funext w; unfold piece
  by_cases h : w ∈ Set.Ioo (-r) r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- **A window plus a polynomial piece is `Spectral`**: for `p` smooth and even, `r > 0` and `g` a level-`e^{2r}` window. -/
theorem spectral_window_add_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ}
    (hr : 0 < r) {g : ℝ → ℝ} (hg : IsWindow (Real.exp (2 * r)) g) :
    Spectral (fun w => g w + piece p r w) := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  have hpc : Continuous p := hp.continuous
  have hSq := spectral_piece hp hev hr
  obtain ⟨C, hdom, hFc, -⟩ := sharp_family hp1 hr
  have hgi := window_integrable hg
  have hqi := piece_integrable hpc r
  have e : ∀ τ, cosTransform (fun w => g w + piece p r w) τ = cosTransform g τ + cosTransform (piece p r) τ :=
    cosTransform_add hgi hqi
  have eF : cosTransform (fun w => g w + piece p r w) = fun τ => cosTransform g τ + cosTransform (piece p r) τ :=
    funext e
  have hgc := window_continuous_cosTransform hg
  have iG := window_integrableOn_sq hg
  have iGQ := integrableOn_mul_of_sq hgc hSq.cont iG hSq.sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eF]; exact hgc.add hSq.cont
  · rw [eF]
    refine ((iG.const_mul 2).add (hSq.sq.const_mul 2)).mono' ((hgc.add hSq.cont).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show (cosTransform g τ + cosTransform (piece p r) τ) ^ 2 ≤
      2 * cosTransform g τ ^ 2 + 2 * cosTransform (piece p r) τ ^ 2
    nlinarith [sq_nonneg (cosTransform g τ - cosTransform (piece p r) τ)]
  · rw [eF]
    have hGk := RH.Bet.integrableOn_sq_arch hg
    refine ((hGk.abs.const_mul 2).add (hSq.arch.abs.const_mul 2)).mono'
      (((hgc.add hSq.cont).pow 2).mul RH.ArchEnclosure.continuous_archKernel).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    show (cosTransform g τ + cosTransform (piece p r) τ) ^ 2 * |archKernel τ| ≤
      2 * |cosTransform g τ ^ 2 * archKernel τ| + 2 * |cosTransform (piece p r) τ ^ 2 * archKernel τ|
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cosTransform g τ)),
      abs_of_nonneg (sq_nonneg (cosTransform (piece p r) τ))]
    nlinarith [sq_nonneg (cosTransform g τ - cosTransform (piece p r) τ), abs_nonneg (archKernel τ),
      mul_nonneg (sq_nonneg (cosTransform g τ - cosTransform (piece p r) τ)) (abs_nonneg (archKernel τ))]
  · -- Plancherel: expand
    rw [eF]
    have hgc' := hg.smooth.continuous
    obtain ⟨Gb, hGb⟩ := hgc'.bounded_above_of_compact_support (window_hasCompactSupport hg)
    have ig2 := window_integrable_sq hg
    have iq2 : Integrable fun w => piece p r w ^ 2 := by
      have : (fun w => piece p r w ^ 2) = Set.indicator (Set.Ioo (-r) r) (fun w => p w ^ 2) := by
        ext w; by_cases h : w ∈ Set.Ioo (-r) r
        · simp [piece, Set.indicator_of_mem h]
        · simp [piece, Set.indicator_of_notMem h]
      rw [this]
      exact ((hpc.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
    have igq : Integrable fun w => g w * piece p r w := by
      refine (hqi.abs.const_mul Gb).mono' (hgc'.aestronglyMeasurable.mul hqi.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs (piece p r w)]
      exact mul_le_mul_of_nonneg_right (hGb w) (abs_nonneg _)
    have i1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 +
        2 * (cosTransform g τ * cosTransform (piece p r) τ)) (Set.Ioi 0) := iG.add (iGQ.const_mul 2)
    have j1 : Integrable fun w => g w ^ 2 + 2 * (g w * piece p r w) := ig2.add (igq.const_mul 2)
    have lhs : ∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ + cosTransform (piece p r) τ) ^ 2 =
        ∫ τ in Set.Ioi (0 : ℝ), ((cosTransform g τ ^ 2 + 2 * (cosTransform g τ * cosTransform (piece p r) τ)) +
          cosTransform (piece p r) τ ^ 2) := by
      congr 1; ext τ; ring
    have rhs : ∫ w, (g w + piece p r w) ^ 2 = ∫ w, ((g w ^ 2 + 2 * (g w * piece p r w)) + piece p r w ^ 2) := by
      congr 1; ext w; ring
    rw [lhs, rhs, integral_add i1 hSq.sq, integral_add iG (iGQ.const_mul 2), integral_const_mul,
      integral_add j1 iq2, integral_add ig2 (igq.const_mul 2), integral_const_mul,
      RH.Thesis.CC.plancherel_window hg, plancherel_window_piece hp hev hr hg, hSq.plan]
    ring
  · -- the autocorrelation identity, by the cutoff limit on the windows g + p χ_k
    intro u
    rw [eF]
    have hwin : ∀ k, IsWindow (Real.exp (2 * r)) (fun w => g w + p w * cutoff r (sharp r k) w) := fun k =>
      window_add hg (isWindow_mul_cutoff hp hev (sharp_sq_lt hr k) hr.le (by rw [Real.log_exp]; linarith))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-r) r) hpc.continuousOn
    have hM' : ∀ w ∈ Set.Icc (-r) r, |p w| ≤ M := fun w hw => by simpa [Real.norm_eq_abs] using hM w hw
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨by linarith, by linarith⟩)
    obtain ⟨Gb, hGb⟩ := hg.smooth.continuous.bounded_above_of_compact_support (window_hasCompactSupport hg)
    set bnd : ℝ → ℝ := fun w => Set.indicator (Set.Icc (-r) r) (fun w => |p w|) w
    have hbnd : Integrable bnd := (hpc.abs.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hleM : ∀ k w, |p w * cutoff r (sharp r k) w| ≤ M := fun k w => by
      refine (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w).trans ?_
      by_cases hw : w ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem hw]; exact hM' w hw
      · rw [Set.indicator_of_notMem hw]; exact hM0
    have hgb : ∀ w, |g w| ≤ Gb := fun w => by rw [← Real.norm_eq_abs]; exact hGb w
    have hck : ∀ k, Continuous fun w => g w + p w * cutoff r (sharp r k) w := fun k =>
      hg.smooth.continuous.add (hpc.mul (cutoff_contDiff r _).continuous)
    have hL : Tendsto (fun k => autocorr (fun w => g w + p w * cutoff r (sharp r k) w) u) atTop
        (𝓝 (autocorr (fun w => g w + piece p r w) u)) := by
      unfold autocorr
      refine tendsto_integral_of_dominated_convergence (fun w => (Gb + M) * (|g w| + bnd w))
        (fun k => ((hck k).mul ((hck k).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
        ((hgi.abs.add hbnd).const_mul _) (fun k => Filter.Eventually.of_forall fun w => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, mul_comm (Gb + M)]
        refine mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl
          (abs_mul_cutoff_le (sharp_sq_lt hr k) hr.le p w)))
          ((abs_add_le _ _).trans (add_le_add (hgb _) (hleM k _))) (abs_nonneg _) ?_
        exact add_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun w _ => abs_nonneg (p w)) w)
      · exact Filter.Eventually.of_forall fun w =>
          (tendsto_const_nhds.add (tendsto_mul_cutoff_sharp hr p w)).mul
            (tendsto_const_nhds.add (tendsto_mul_cutoff_sharp hr p (w + u)))
    have ek : ∀ k τ, cosTransform (fun w => g w + p w * cutoff r (sharp r k) w) τ =
        cosTransform g τ + cosTransform (fun w => p w * cutoff r (sharp r k) w) τ := fun k =>
      cosTransform_add hgi (window_integrable (isWindow_mul_cutoff (x := Real.exp (2 * r)) hp hev
        (sharp_sq_lt hr k) hr.le (by rw [Real.log_exp]; linarith)))
    have hR : Tendsto (fun k => (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
        cosTransform (fun w => g w + p w * cutoff r (sharp r k) w) τ ^ 2 * Real.cos (τ * u)) atTop
        (𝓝 ((1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          (cosTransform g τ + cosTransform (piece p r) τ) ^ 2 * Real.cos (τ * u))) := by
      simp only [ek]
      refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
        (fun τ => 2 * cosTransform g τ ^ 2 + 2 * (C * (1 + τ ^ 2)⁻¹))
        (fun k => (((hgc.add (hFc k)).pow 2).mul (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).aestronglyMeasurable)
        ((iG.const_mul 2).add ((integrable_inv_one_add_sq.const_mul C).integrableOn.const_mul 2))
        (fun k => ?_) ?_)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 := hdom k τ hτ
        have h2 : (cosTransform g τ + cosTransform (fun w => p w * cutoff r (sharp r k) w) τ) ^ 2 ≤
            2 * cosTransform g τ ^ 2 + 2 * cosTransform (fun w => p w * cutoff r (sharp r k) w) τ ^ 2 := by
          nlinarith [sq_nonneg (cosTransform g τ - cosTransform (fun w => p w * cutoff r (sharp r k) w) τ)]
        calc (cosTransform g τ + cosTransform (fun w => p w * cutoff r (sharp r k) w) τ) ^ 2 * |Real.cos (τ * u)|
            ≤ (cosTransform g τ + cosTransform (fun w => p w * cutoff r (sharp r k) w) τ) ^ 2 :=
              mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
          _ ≤ _ := by linarith
      · exact Filter.Eventually.of_forall fun τ =>
          ((tendsto_const_nhds.add (tendsto_cosTransform_sharp hr hpc τ)).pow 2).mul_const _
    exact tendsto_nhds_unique hL (hR.congr fun k =>
      (RH.Thesis.LevyEnergy.autocorr_eq_spectral_real (hwin k) u).symm)

/-! ## The cross term -/

/-- **The cross term between a window and a polynomial piece, exactly**: for `p` smooth and even, `r > 0`, `g` a level-`e^{2r}`
window and `q = p 1_{(−r,r)}`, `(1/π) ∫₀^∞ ĝ q̂ K₂ = (W(g + q) − W(g − q))/4`. -/
theorem cross_window_piece {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w) {r : ℝ}
    (hr : 0 < r) {g : ℝ → ℝ} (hg : IsWindow (Real.exp (2 * r)) g) :
    IntegrableOn (fun τ => cosTransform g τ * cosTransform (piece p r) τ * RH.RungTwo.K2 τ) (Set.Ioi 0) ∧
      (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ * cosTransform (piece p r) τ * RH.RungTwo.K2 τ =
        (Wf (fun w => g w + piece p r w) - Wf (fun w => g w - piece p r w)) / 4 := by
  have hpc := hp.continuous
  have hSp := spectral_window_add_piece hp hev hr hg
  have hSm : Spectral (fun w => g w - piece p r w) := by
    have := spectral_window_add_piece (p := fun w => -p w) hp.neg (fun w => by rw [hev]) hr hg
    rw [piece_neg] at this
    simpa [sub_eq_add_neg] using this
  have ep : ∀ τ, cosTransform (fun w => g w + piece p r w) τ = cosTransform g τ + cosTransform (piece p r) τ :=
    cosTransform_add (window_integrable hg) (piece_integrable hpc r)
  have em : ∀ τ, cosTransform (fun w => g w - piece p r w) τ = cosTransform g τ - cosTransform (piece p r) τ :=
    cosTransform_sub (window_integrable hg) (piece_integrable hpc r)
  have iS := integrableOn_sq_K2_of_spectral hSp
  have iD := integrableOn_sq_K2_of_spectral hSm
  have WS := form_of_spectral hSp
  have WD := form_of_spectral hSm
  simp only [ep] at iS WS; simp only [em] at iD WD
  have hpt : ∀ τ, cosTransform g τ * cosTransform (piece p r) τ * RH.RungTwo.K2 τ =
      ((cosTransform g τ + cosTransform (piece p r) τ) ^ 2 * RH.RungTwo.K2 τ -
        (cosTransform g τ - cosTransform (piece p r) τ) ^ 2 * RH.RungTwo.K2 τ) / 4 := fun τ => by ring
  have h4 : IntegrableOn (fun τ => ((cosTransform g τ + cosTransform (piece p r) τ) ^ 2 * RH.RungTwo.K2 τ -
      (cosTransform g τ - cosTransform (piece p r) τ) ^ 2 * RH.RungTwo.K2 τ) / 4) (Set.Ioi 0) :=
    (iS.sub iD).div_const 4
  refine ⟨IntegrableOn.congr_fun h4 (fun τ _ => (hpt τ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ, integral_div, integral_sub iS iD, ← WS, ← WD]
  ring

end RH.LevelThree
