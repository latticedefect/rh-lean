-- MOVED from intake/raw/plans_2026-11-08/level_three/Complement.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov07.RungTwo
import Vendor.Whole.Nov08.Cutoff
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Theorems.Thm_RH_BerryKeating_Heisenberg_archKernel_zero_le
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp

/-!
# Complement: the level-3 form on the part of a window orthogonal to the low polynomials

Tom: "Yes, complement bound", "Yes, reuse it".

The level-3 certificate splits a pole-free level-3 window `g` into a polynomial piece `p 1_{(−a,a)}` (`a = log 3 / 2`) and the rest
`h = g − p 1_{(−a,a)}`. When `h` has vanishing moments below `n`, its transform leaks into low frequencies only through the cosine's
Taylor tail (the Nov 7 `RH.RungTwo.abs_integral_cos_le_of_moments`, reused), so above a cutoff `T` the kernel's growth wins:
`(1/π) ∫₀^∞ ĥ² K₂ ≥ μ(n, T) ∫ h²` with `μ(n, T) = k(T) − √2 log 2 − (k(T) − k(0)) (2a/π) T expTail(n, Ta)²` (`complement_bound`).

* `abs_archKernel_le`: `|k(τ)| ≤ |k(0)| + 6 + 2√τ` on `τ ≥ 0` (sealed `archKernel_zero_le`, `archKernel_mono`,
  `archKernel_le_log_sharp`); `integrableOn_weight`: `(1 + τ²)⁻¹ (A + 2√τ)` is integrable on `(0, ∞)`, so `ĥ² K₂` is
  (`integrableOn_sq_K2_sub_piece`).
* `sq_cosTransform_sub_piece_le_leak`: `ĥ(τ)² ≤ 2a ‖h‖² expTail(n, τa)²` (moments, then Cauchy–Schwarz on `[−a, a]`).
* `complement_bound`: the bound above, from Plancherel for `h` (`plancherel_window_sub_piece`), the kernel's floor `k(0) − √2 log 2`
  on `(0, T]` and `k(T) − √2 log 2` on `(T, ∞)`.

Intake (not built). Compile (from the repository root): the scratch modules first,
`lake env lean -R intake/raw/plans_2026-11-07 -o .lake/level3_scratch/rung_two/RungTwo.olean intake/raw/plans_2026-11-07/rung_two/RungTwo.lean`,
`lake env lean -R intake/raw/plans_2026-11-08 -o .lake/level3_scratch/level_three/Cutoff.olean intake/raw/plans_2026-11-08/level_three/Cutoff.lean`,
then `lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/level3_scratch lean intake/raw/plans_2026-11-08/level_three/Complement.lean'`.
-/

open MeasureTheory Filter Topology

namespace RH.LevelThree

/-- `|k(τ)| ≤ |k(0)| + 6 + 2√τ` for `τ ≥ 0`. -/
theorem abs_archKernel_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |RH.Thesis.archKernel τ| ≤ |RH.Thesis.archKernel 0| + 6 + 2 * Real.sqrt τ := by
  have hlow : RH.Thesis.archKernel 0 ≤ RH.Thesis.archKernel τ := RH.BerryKeating.Heisenberg.archKernel_zero_le τ
  have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hup : RH.Thesis.archKernel τ ≤ 6 + 2 * Real.sqrt τ := by
    rcases le_or_gt 3 τ with h3 | h3
    · have h1 := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp h3
      have hl1 : Real.log (τ / (2 * Real.pi)) ≤ Real.log τ :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith [Real.pi_gt_three]))
      have hl2 : Real.log τ ≤ 2 * Real.sqrt τ := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < τ))
        rw [Real.log_sqrt (by linarith)] at this
        linarith
      have h17 : 17 / τ ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · have h1 := RH.ArchEnclosure.archKernel_mono hτ h3.le
      have h2 := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp (le_refl (3 : ℝ))
      have hl : Real.log (3 / (2 * Real.pi)) ≤ 0 :=
        Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three])
      linarith
  rw [abs_le]; constructor
  · linarith [neg_abs_le (RH.Thesis.archKernel 0)]
  · linarith [abs_nonneg (RH.Thesis.archKernel 0)]

/-- `|K₂(τ)| ≤ |k(0)| + 6 + √2 log 2 + 2√τ` for `τ ≥ 0`. -/
theorem abs_K2_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |RH.RungTwo.K2 τ| ≤ (|RH.Thesis.archKernel 0| + 6 + Real.sqrt 2 * Real.log 2) + 2 * Real.sqrt τ := by
  unfold RH.RungTwo.K2
  have h1 := abs_archKernel_le hτ
  have h2 : |Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)| ≤ Real.sqrt 2 * Real.log 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * Real.log 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  calc |RH.Thesis.archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)|
      ≤ |RH.Thesis.archKernel τ| + |Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- `√τ/(1 + τ²) ≤ (1 + τ²)^{−3/4}` for `τ ≥ 0`. -/
theorem sqrt_div_le_rpow {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 + τ ^ 2)⁻¹ * Real.sqrt τ ≤ ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  rw [Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt τ ≤ (1 + τ ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.rpow_mul hτ]
    exact Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_two]; linarith) (by norm_num)
  calc (1 + τ ^ 2)⁻¹ * Real.sqrt τ ≤ (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (1 + τ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; norm_num

/-- `(1 + τ²)⁻¹ (A + 2√τ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_weight (A : ℝ) :
    IntegrableOn (fun τ : ℝ => (1 + τ ^ 2)⁻¹ * (A + 2 * Real.sqrt τ)) (Set.Ioi 0) := by
  have h2 : Integrable fun τ : ℝ => ((1 : ℝ) + ‖τ‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have h3 : IntegrableOn (fun τ : ℝ => (1 + τ ^ 2)⁻¹ * Real.sqrt τ) (Set.Ioi 0) := by
    have hc : Continuous fun τ : ℝ => (1 + τ ^ 2)⁻¹ * Real.sqrt τ :=
      (Continuous.inv₀ (by continuity : Continuous fun τ : ℝ => 1 + τ ^ 2) (fun τ => by positivity)).mul
        Real.continuous_sqrt
    refine h2.integrableOn.mono' hc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sqrt_div_le_rpow (le_of_lt hτ)
  have h4 : IntegrableOn (fun τ : ℝ => A * (1 + τ ^ 2)⁻¹ + 2 * ((1 + τ ^ 2)⁻¹ * Real.sqrt τ)) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn.const_mul A).add (h3.const_mul 2)
  exact IntegrableOn.congr_fun h4 (fun τ _ => by ring) measurableSet_Ioi

section split

variable {p : ℝ → ℝ} {g : ℝ → ℝ}

/-- `a = log 3 / 2 > 0`. -/
theorem a_pos : 0 < Real.log 3 / 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith

/-- A level-3 window is a level-`e^{2a}` window. -/
theorem window_three (hg : RH.Thesis.IsWindow 3 g) : RH.Thesis.IsWindow (Real.exp (2 * (Real.log 3 / 2))) g := by
  rw [show 2 * (Real.log 3 / 2) = Real.log 3 by ring, Real.exp_log (by norm_num)]; exact hg

/-- The rest `h = g − p 1_{(−a,a)}` vanishes on `|w| > a`. -/
theorem sub_piece_vanish (hg : RH.Thesis.IsWindow 3 g) (w : ℝ) (hw : Real.log 3 / 2 < |w|) :
    g w - piece p (Real.log 3 / 2) w = 0 := by
  have hnot : w ∉ Set.Ioo (-(Real.log 3 / 2)) (Real.log 3 / 2) := fun h => by
    have := abs_lt.2 ⟨h.1, h.2⟩; linarith
  rw [hg.support w hw, piece, Set.indicator_of_notMem hnot, sub_zero]

/-- The rest is integrable, with integrable square. -/
theorem sub_piece_integrable (hpc : Continuous p) (hg : RH.Thesis.IsWindow 3 g) :
    Integrable (fun w => g w - piece p (Real.log 3 / 2) w) :=
  (window_integrable hg).sub (piece_integrable hpc _)

/-- The rest's transform is `ĝ − (p 1_{(−a,a)})^`, continuous, with a square-integrable majorant. -/
theorem cosTransform_sub_piece_props (hp : ContDiff ℝ 1 p) (hg : RH.Thesis.IsWindow 3 g) :
    Continuous (RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w)) ∧
      ∃ C : ℝ, ∀ τ, 0 < τ →
        RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2 ≤ C * (1 + τ ^ 2)⁻¹ := by
  have e : ∀ τ, RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ =
      RH.Thesis.cosTransform g τ - RH.Thesis.cosTransform (piece p (Real.log 3 / 2)) τ :=
    cosTransform_sub (window_integrable hg) (piece_integrable hp.continuous _)
  obtain ⟨_, -, -, hqc⟩ := sharp_family hp a_pos
  obtain ⟨Cq, hCq⟩ := piece_sq_le hp a_pos
  refine ⟨?_, ?_⟩
  · rw [show RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) =
        fun τ => RH.Thesis.cosTransform g τ - RH.Thesis.cosTransform (piece p (Real.log 3 / 2)) τ from funext e]
    exact (window_continuous_cosTransform hg).sub hqc
  · refine ⟨2 * (2 * ((∫ w, |g w|) ^ 2 + (∫ w in (-(|Real.log 3| / 2 + 1))..(|Real.log 3| / 2 + 1), |deriv g w|) ^ 2))
      + 2 * Cq, fun τ hτ => ?_⟩
    have hg2 := sq_cosTransform_le (window_contDiff_one hg) (by positivity) (window_vanish hg) le_rfl le_rfl hτ
    have hq2 := hCq τ hτ
    rw [e]
    nlinarith [sq_nonneg (RH.Thesis.cosTransform g τ + RH.Thesis.cosTransform (piece p (Real.log 3 / 2)) τ),
      inv_pos.2 (by positivity : (0 : ℝ) < 1 + τ ^ 2)]

/-- `ĥ² K₂` and `ĥ²` are integrable on `(0, ∞)`. -/
theorem integrableOn_sq_K2_sub_piece (hp : ContDiff ℝ 1 p) (hg : RH.Thesis.IsWindow 3 g) :
    IntegrableOn (fun τ => RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2 * RH.RungTwo.K2 τ)
        (Set.Ioi 0) ∧
      IntegrableOn (fun τ => RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2) (Set.Ioi 0) := by
  obtain ⟨hc, C, hC⟩ := cosTransform_sub_piece_props hp hg
  set A := |RH.Thesis.archKernel 0| + 6 + Real.sqrt 2 * Real.log 2
  refine ⟨?_, ?_⟩
  · refine ((integrableOn_weight A).const_mul C).mono' ((hc.pow 2).mul RH.RungTwo.continuous_K2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hk := abs_K2_le (le_of_lt hτ)
    have h1 := hC τ hτ
    calc RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2 * |RH.RungTwo.K2 τ|
        ≤ (C * (1 + τ ^ 2)⁻¹) * (A + 2 * Real.sqrt τ) :=
          mul_le_mul h1 hk (abs_nonneg _) ((sq_nonneg _).trans h1)
      _ = C * ((1 + τ ^ 2)⁻¹ * (A + 2 * Real.sqrt τ)) := by ring
  · refine (integrable_inv_one_add_sq.integrableOn.const_mul C).mono' (hc.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hC τ hτ

/-- **The leakage bound**: if `h = g − p 1_{(−a,a)}` has vanishing moments below `n`, then
`ĥ(τ)² ≤ 2a ‖h‖² expTail(n, τa)²` for `τ ≥ 0`. -/
theorem sq_cosTransform_sub_piece_le_leak (hpc : Continuous p) (hg : RH.Thesis.IsWindow 3 g) {n : ℕ}
    (hmom : ∀ m < n, ∫ w, (g w - piece p (Real.log 3 / 2) w) * w ^ m = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2 ≤
      2 * (Real.log 3 / 2) * (∫ w, (g w - piece p (Real.log 3 / 2) w) ^ 2) *
        RH.RungTwo.expTail n (τ * (Real.log 3 / 2)) ^ 2 := by
  have hint := sub_piece_integrable hpc hg
  have hvan := sub_piece_vanish (p := p) hg
  have hleak := RH.RungTwo.abs_integral_cos_le_of_moments τ n a_pos.le hint hvan hmom
  rw [abs_of_nonneg hτ] at hleak
  have hint2 : Integrable fun w => (g w - piece p (Real.log 3 / 2) w) ^ 2 := by
    obtain ⟨G, hG⟩ := hg.smooth.continuous.bounded_above_of_compact_support (window_hasCompactSupport hg)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-(Real.log 3 / 2)) (Real.log 3 / 2)) hpc.continuousOn
    refine RH.RungTwo.integrable_of_bdd_supp (a := Real.log 3 / 2) (C := (G + |M|) ^ 2)
      (((window_integrable hg).sub (piece_integrable hpc _)).aestronglyMeasurable.pow 2) (fun w => ?_)
      (fun w hw => by rw [hvan w hw]; norm_num)
    rw [abs_of_nonneg (sq_nonneg _)]
    have hgw : |g w| ≤ G := by rw [← Real.norm_eq_abs]; exact hG w
    have hqw : |piece p (Real.log 3 / 2) w| ≤ |M| := by
      unfold piece
      by_cases h : w ∈ Set.Ioo (-(Real.log 3 / 2)) (Real.log 3 / 2)
      · rw [Set.indicator_of_mem h]
        have hb : |p w| ≤ M := by simpa [Real.norm_eq_abs] using hM w (Set.Ioo_subset_Icc_self h)
        exact hb.trans (le_abs_self M)
      · rw [Set.indicator_of_notMem h, abs_zero]; exact abs_nonneg M
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hgw hqw)) 2
  have hcs := RH.RungTwo.sq_integral_abs_le a_pos hint hint2 hvan
  have hE := RH.RungTwo.expTail_nonneg n (mul_nonneg hτ a_pos.le)
  unfold RH.Thesis.cosTransform
  calc (∫ w, (g w - piece p (Real.log 3 / 2) w) * Real.cos (τ * w)) ^ 2
      = |∫ w, (g w - piece p (Real.log 3 / 2) w) * Real.cos (τ * w)| ^ 2 := (sq_abs _).symm
    _ ≤ ((∫ w, |g w - piece p (Real.log 3 / 2) w|) * RH.RungTwo.expTail n (τ * (Real.log 3 / 2))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hleak 2
    _ = (∫ w, |g w - piece p (Real.log 3 / 2) w|) ^ 2 * RH.RungTwo.expTail n (τ * (Real.log 3 / 2)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)

end split

/-- The complement constant `μ(n, T) = k(T) − √2 log 2 − (k(T) − k(0)) (2a/π) T expTail(n, Ta)²`, `a = log 3 / 2`. -/
noncomputable def muC (n : ℕ) (T : ℝ) : ℝ :=
  RH.Thesis.archKernel T - Real.sqrt 2 * Real.log 2 -
    (RH.Thesis.archKernel T - RH.Thesis.archKernel 0) * (2 * (Real.log 3 / 2) / Real.pi) * T *
      RH.RungTwo.expTail n (T * (Real.log 3 / 2)) ^ 2

/-- **The complement bound**: for `p` smooth and even, `g` a level-3 window and `h = g − p 1_{(−a,a)}` (`a = log 3 / 2`) with
vanishing moments below `n`, and any `T ≥ 0`, `μ(n, T) ∫ h² ≤ (1/π) ∫₀^∞ ĥ² K₂`. -/
theorem complement_bound {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hev : ∀ w, p (-w) = p w)
    {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow 3 g) {n : ℕ}
    (hmom : ∀ m < n, ∫ w, (g w - piece p (Real.log 3 / 2) w) * w ^ m = 0) {T : ℝ} (hT : 0 ≤ T) :
    muC n T * ∫ w, (g w - piece p (Real.log 3 / 2) w) ^ 2 ≤
      1 / Real.pi * ∫ τ in Set.Ioi (0 : ℝ),
        RH.Thesis.cosTransform (fun w => g w - piece p (Real.log 3 / 2) w) τ ^ 2 * RH.RungTwo.K2 τ := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by exact_mod_cast le_top)
  obtain ⟨iK, i2⟩ := integrableOn_sq_K2_sub_piece hp1 hg
  set a := Real.log 3 / 2 with ha
  set H : ℝ → ℝ := RH.Thesis.cosTransform (fun w => g w - piece p a w) with hH
  set S := ∫ w, (g w - piece p a w) ^ 2 with hS
  set E := RH.RungTwo.expTail n (T * a) with hE
  set k0 := RH.Thesis.archKernel 0 with hk0
  set kT := RH.Thesis.archKernel T with hkTd
  set c₂ := Real.sqrt 2 * Real.log 2 with hc₂
  have hplan : ∫ τ in Set.Ioi (0 : ℝ), H τ ^ 2 = Real.pi * S :=
    plancherel_window_sub_piece hp hev a_pos (window_three hg)
  have hkT : k0 ≤ kT := RH.BerryKeating.Heisenberg.archKernel_zero_le T
  -- the split (0, ∞) = (0, T] ∪ (T, ∞)
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
  have hD : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
  have iK1 : IntegrableOn (fun τ => H τ ^ 2 * RH.RungTwo.K2 τ) (Set.Ioc 0 T) := iK.mono_set Set.Ioc_subset_Ioi_self
  have iK2 : IntegrableOn (fun τ => H τ ^ 2 * RH.RungTwo.K2 τ) (Set.Ioi T) := iK.mono_set (Set.Ioi_subset_Ioi hT)
  have i21 : IntegrableOn (fun τ => H τ ^ 2) (Set.Ioc 0 T) := i2.mono_set Set.Ioc_subset_Ioi_self
  have i22 : IntegrableOn (fun τ => H τ ^ 2) (Set.Ioi T) := i2.mono_set (Set.Ioi_subset_Ioi hT)
  have hsplitK : ∫ τ in Set.Ioi (0 : ℝ), H τ ^ 2 * RH.RungTwo.K2 τ =
      (∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2 * RH.RungTwo.K2 τ) + ∫ τ in Set.Ioi T, H τ ^ 2 * RH.RungTwo.K2 τ := by
    rw [hU, setIntegral_union hD measurableSet_Ioi iK1 iK2]
  have hsplit2 : ∫ τ in Set.Ioi (0 : ℝ), H τ ^ 2 = (∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2) + ∫ τ in Set.Ioi T, H τ ^ 2 := by
    rw [hU, setIntegral_union hD measurableSet_Ioi i21 i22]
  -- the kernel floors
  have hlow : (k0 - c₂) * ∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2 ≤ ∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2 * RH.RungTwo.K2 τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i21.const_mul _) iK1 measurableSet_Ioc fun τ hτ => ?_
    have : k0 - c₂ ≤ RH.RungTwo.K2 τ := by
      unfold RH.RungTwo.K2
      have h1 : k0 ≤ RH.Thesis.archKernel τ := RH.BerryKeating.Heisenberg.archKernel_zero_le τ
      have h2 : c₂ * Real.cos (τ * Real.log 2) ≤ c₂ := mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
      linarith
    nlinarith [sq_nonneg (H τ)]
  have hhigh : (kT - c₂) * ∫ τ in Set.Ioi T, H τ ^ 2 ≤ ∫ τ in Set.Ioi T, H τ ^ 2 * RH.RungTwo.K2 τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i22.const_mul _) iK2 measurableSet_Ioi fun τ hτ => ?_
    have : kT - c₂ ≤ RH.RungTwo.K2 τ := by
      unfold RH.RungTwo.K2
      have h1 : kT ≤ RH.Thesis.archKernel τ := RH.ArchEnclosure.archKernel_mono hT (le_of_lt hτ)
      have h2 : c₂ * Real.cos (τ * Real.log 2) ≤ c₂ := mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
      linarith
    nlinarith [sq_nonneg (H τ)]
  -- the low band is small
  have hband : ∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2 ≤ T * (2 * a * S * E ^ 2) := by
    calc ∫ τ in Set.Ioc (0 : ℝ) T, H τ ^ 2 ≤ ∫ τ in Set.Ioc (0 : ℝ) T, 2 * a * S * E ^ 2 := by
          refine setIntegral_mono_on i21 (integrableOn_const (by simp)) measurableSet_Ioc fun τ hτ => ?_
          refine (sq_cosTransform_sub_piece_le_leak hp.continuous hg hmom (le_of_lt hτ.1)).trans ?_
          have hm : RH.RungTwo.expTail n (τ * a) ≤ E :=
            RH.RungTwo.expTail_mono n (mul_nonneg (le_of_lt hτ.1) a_pos.le)
              (mul_le_mul_of_nonneg_right hτ.2 a_pos.le)
          have h0 : 0 ≤ RH.RungTwo.expTail n (τ * a) :=
            RH.RungTwo.expTail_nonneg n (mul_nonneg (le_of_lt hτ.1) a_pos.le)
          have hS : 0 ≤ 2 * a * S := mul_nonneg (by linarith [a_pos]) (integral_nonneg fun w => sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm 2) hS
      _ = T * (2 * a * S * E ^ 2) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul]
  -- assemble
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : (kT - c₂) * (Real.pi * S) - (kT - k0) * (T * (2 * a * S * E ^ 2)) ≤
      ∫ τ in Set.Ioi (0 : ℝ), H τ ^ 2 * RH.RungTwo.K2 τ := by
    rw [hsplitK, ← hplan, hsplit2]
    nlinarith [mul_le_mul_of_nonneg_left hband (sub_nonneg.2 hkT)]
  have hmu : muC n T * S = ((kT - c₂) * (Real.pi * S) - (kT - k0) * (T * (2 * a * S * E ^ 2))) / Real.pi := by
    unfold muC
    rw [← hk0, ← hkTd, ← hc₂, ← ha, ← hE]
    field_simp
  rw [hmu, div_eq_mul_inv, mul_comm _ (Real.pi)⁻¹, one_div]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hpi.le)

end RH.LevelThree
