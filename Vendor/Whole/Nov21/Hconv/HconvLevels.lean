-- MOVED from intake/raw/plans_2026-11-21/hconv/HconvLevels.lean@b75b7a677 (whole file, raw).
import Vendor.Nov21.TowerDoors import Definitions.Def_U64_TowerDoors import Theorems.Thm_RH_TowerDoors_IcosianIwasawa_totalMass_eq import Theorems.Thm_RH_TowerDoors_familyPencil_nonneg import Definitions.Def_U64_HconvCore import Theorems.Thm_RH_HconvCore_hconv_iff_rh import Theorems.Thm_RH_HconvCore_intertwining_hconv_rh import Theorems.Thm_RH_LatchClose_FirstRung_support_of_side import Theorems.Thm_RH_LatchClose_FirstRung_cCoef_eq_zero_first_rung import Theorems.Thm_RH_LatchClose_FirstRung_heckeW_two_apply import Theorems.Thm_RH_LatchClose_FirstRung_primeComb_heckeW_two import Theorems.Thm_RH_LatchClose_FirstRung_heckeW_two_mul import Theorems.Thm_RH_LatchClose_FirstRung_eq_zero_of_le_four import Theorems.Thm_RH_LatchClose_FirstRung_weilForm_zero import Theorems.Thm_RH_LatchClose_FirstRung_cosTransform_sq_le import Theorems.Thm_RH_LatchClose_FirstRung_ramanujanAt_two_of_lt_five import Theorems.Thm_RH_LatchClose_FirstRung_abs_cos_sub_cosh_le import Theorems.Thm_RH_LatchClose_FirstRung_sq_le_of_forall_eps import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_heckeW_two_log_four import Theorems.Thm_RH_LatchClose_FirstRung_log_four import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_heckeW_two_far import Theorems.Thm_RH_LatchClose_FirstRung_phi4Lower_eq_zero_first_rung import Theorems.Thm_RH_LatchClose_FirstRung_kappa_thirteen_halves import Theorems.Thm_RH_LatchClose_FirstRung_rung_facts import Theorems.Thm_RH_LatchClose_FirstRung_integral_arch_sin_ge import Theorems.Thm_RH_LatchClose_FirstRung_kappa_five import Theorems.Thm_RH_LatchClose_FirstRung_primeComb_eq_zero import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_eq_zero_of_far import Theorems.Thm_RH_LatchClose_FirstRung_mul_eq_zero_of_far import Definitions.Def_U64_LatchClose import Theorems.Thm_RH_LatchClose_phi4Witness_sub_Q5 import Theorems.Thm_RH_LatchClose_rieszWeight_nonneg import Definitions.Def_U64_LatticeClasses import Theorems.Thm_YangMills_Walk_sqLoss_step_le import Theorems.Thm_YangMills_sum_sq_diag import Theorems.Thm_YangMills_level167_three_sqLoss import Theorems.Thm_YangMills_level167_two_sqLoss import Theorems.Thm_YangMills_cert167N3_pos import Theorems.Thm_YangMills_HalfStepFamily_ramanujan_of_certificate import Theorems.Thm_YangMills_Walk_loss_add_const import Theorems.Thm_YangMills_Walk_wsum_add_const import Theorems.Thm_YangMills_HalfStepFamily_r_sq import Theorems.Thm_YangMills_Walk_dissipation_ge import Theorems.Thm_YangMills_level11_three_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_kappa_le_one import Theorems.Thm_YangMills_Walk_ip_sq_le import Theorems.Thm_YangMills_Walk_gap_form_of_sq import Theorems.Thm_YangMills_level167_two_dissipation import Theorems.Thm_YangMills_level11_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_kappa_nonneg import Theorems.Thm_YangMills_cert167a3_nonneg import Theorems.Thm_YangMills_sum_sq_linear import Theorems.Thm_YangMills_Walk_sqLoss_iterate_le import Theorems.Thm_YangMills_level167_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_contracts import Theorems.Thm_YangMills_cert167a_nonneg import Theorems.Thm_YangMills_Walk_ip_self_nonneg import Theorems.Thm_YangMills_cert167N_pos import Theorems.Thm_YangMills_level167_two_ramanujan import Theorems.Thm_YangMills_Walk_ip_step_left import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_step_le import Theorems.Thm_YangMills_HalfStepFamily_poincare import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_iterate_le import Theorems.Thm_YangMills_HalfStepFamily_dissipation_ge import Theorems.Thm_YangMills_cert167_three_entry import Theorems.Thm_YangMills_HalfStepFamily_one_sub_r import Theorems.Thm_YangMills_sq_linear import Theorems.Thm_YangMills_level11_two_ramanujan import Theorems.Thm_YangMills_level167_three_dissipation import Theorems.Thm_YangMills_oneClass_ramanujan import Theorems.Thm_YangMills_level11_two_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_r_nonneg import Theorems.Thm_YangMills_qf_comb import Theorems.Thm_YangMills_Walk_poincare import Theorems.Thm_YangMills_Walk_ip_add_const import Theorems.Thm_YangMills_cert167_entry import Theorems.Thm_YangMills_Walk_wsum_step import Theorems.Thm_YangMills_Walk_sqLoss_add_const import Theorems.Thm_YangMills_Walk_total_pos import Theorems.Thm_YangMills_Walk_step_add_const import Definitions.Def_U64_WalkEntropy import Theorems.Thm_YangMills_Walk_hasDerivAt_R import Theorems.Thm_YangMills_Walk_dissipation_nonneg import Theorems.Thm_YangMills_Walk_sum_c_col import Theorems.Thm_YangMills_Walk_sum_c_row import Theorems.Thm_YangMills_Walk_c_nonneg import Theorems.Thm_YangMills_Walk_log_sub_log_sq_le import Theorems.Thm_YangMills_Walk_loss_nonneg import Theorems.Thm_YangMills_Walk_loss_log_le_dissipation import Theorems.Thm_YangMills_Walk_sum_rate_eq_dissipation import Theorems.Thm_YangMills_Walk_c_symm import Theorems.Thm_YangMills_Walk_R_step_le import Theorems.Thm_YangMills_Walk_loss_eq

/-!
# HconvLevels: what was wrong with `hconv`, and `hconv` on the levels' own realisation

Tom, 2026-11-21: "hconv is different now", "change it something is wrong".

What was wrong, in Lean:

* `RH.HconvCore.DeficitLimit q` asks for some forms, nonnegative, converging to `ζ`'s deficit. It names no level: its `⇐` takes
  `ζ`'s deficit itself as the forms (`hconv_iff_ramanujanAt`).
* The tower door (`RH.TowerDoors.riemannHypothesis_of_tower`) leaves the maps `Φ n y v` from windows to the pages free.
  `tower_hypotheses_of_ramanujanAt`: under `RamanujanAt q` every tower whose pages carry a vector of mass zero and positive
  pencil meets the door's hypotheses with `Φ n y v = c · uₙ`, a multiple of one fixed vector per page, the multiple read off
  `ζ`'s deficit. `tower_door_says_nothing`: so for such a tower the door's input is RH and says nothing about the tower.
* In a level `ζ` is the photon: its Hecke polynomial `1 − (ℓ+1)u + ℓu²` is `(1 − u)(1 − ℓu)`, at `u = ℓ^{−s}` the Euler factors
  of `ζ(s)ζ(s − 1)` (`photon_factor`, `photon_factor_cpow`). The cusp forms, where geometry gives Ramanujan, are other
  `L`-functions.

The change: `hconv` on the levels' own realisation (`Realisation`): linear maps from windows to the pages that intertwine
`T_q` with the page's Hecke matrix, send pole-free windows to mass zero, and whose Gram forms converge to the Weil form.
`deficitLimit_of_realisation`: it gives the deficit doors' convergence, the pages' pencils converging to `ζ`'s deficit;
`riemannHypothesis_of_realisation`: RH. `riemannHypothesis_of_gram`: but RH already follows from the Gram forms converging
(a sum of squares is `≥ 0`), with neither the intertwining nor the pages' Ramanujan used: even on the levels' own maps the
geometry of the levels does no work in this door.
-/

set_option autoImplicit false
noncomputable section

namespace RH.HconvLevels

open Filter Topology RH.Thesis RH.BrandtLatch RH.BoundGivesHeat RH.LatchClose RH.TowerDoors

/-! ## In a level, `ζ` is the photon -/

/-- The photon's Hecke polynomial factors: `1 − (ℓ+1)u + ℓu² = (1 − u)(1 − ℓu)`. -/
theorem photon_factor (ℓ u : ℂ) : 1 - (ℓ + 1) * u + ℓ * u ^ 2 = (1 - u) * (1 - ℓ * u) := by ring

/-- At `u = ℓ^{−s}` the photon's factor is `(1 − ℓ^{−s})(1 − ℓ^{1−s})`: the Euler factors of `ζ(s)` and `ζ(s − 1)` at `ℓ`. -/
theorem photon_factor_cpow {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) :
    1 - ((ℓ : ℂ) + 1) * (ℓ : ℂ) ^ (-s) + (ℓ : ℂ) * ((ℓ : ℂ) ^ (-s)) ^ 2 =
      (1 - (ℓ : ℂ) ^ (-s)) * (1 - (ℓ : ℂ) ^ (1 - s)) := by
  rw [photon_factor]
  congr 2
  rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast hℓ.ne'), Complex.cpow_one]

/-! ## What was wrong: the tower door's maps can ignore the levels -/

lemma sum_sq_smul {ι : Type*} [Fintype ι] (m x : ι → ℝ) (c : ℝ) :
    ∑ i, m i * (c * x i) ^ 2 = c ^ 2 * ∑ i, m i * x i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pencil is a quadratic form: `pencil(c u) = c² pencil(u)`. -/
theorem familyPencil_smul {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (c : ℝ) (u : ι → ℝ) :
    familyPencil F (c • u) = c ^ 2 * familyPencil F u := by
  unfold familyPencil
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ i, (∑ j, (F.count i j : ℝ) * (c * u j)) = c * ∑ j, (F.count i j : ℝ) * u j := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [sum_sq_smul, sum_sq_smul]
  ring

/-- **The tower door's hypotheses need no level.** Under `RamanujanAt q`, every tower whose pages carry a vector of mass zero
and positive pencil meets the door's hypotheses, with maps that send a window to a multiple of one fixed vector per page. -/
theorem tower_hypotheses_of_ramanujanAt {q : ℕ} (T : Tower q) (hR : RamanujanAt q)
    (hpos : ∀ n, ∃ u : T.ι n → ℝ, (∑ i, (T.page n).mass i * u i = 0) ∧ 0 < familyPencil (T.page n) u) :
    ∃ Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ,
      (∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v))) := by
  choose u hu0 hupos using hpos
  refine ⟨fun n y v => Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) • u n, ?_, ?_⟩
  · intro n y v _ _ _
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, (T.page n).mass i * (Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) * u n i)
        = Real.sqrt (max (zetaDeficit q y v) 0 / familyPencil (T.page n) (u n)) * ∑ i, (T.page n).mass i * u n i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hu0 n, mul_zero]
  · intro y v hy hv hTv hm
    have hd : 0 ≤ zetaDeficit q y v := by
      unfold zetaDeficit
      linarith [hR y hy v hv hTv hm]
    refine tendsto_const_nhds.congr fun n => ?_
    dsimp only
    rw [familyPencil_smul, Real.sq_sqrt (div_nonneg (le_max_right _ _) (hupos n).le), max_eq_left hd,
      div_mul_cancel₀ _ (hupos n).ne']

/-- **The tower door says nothing about the tower.** For a tower whose pages carry a vector of mass zero and positive pencil,
the door's input holds exactly when RH does. -/
theorem tower_door_says_nothing {q : ℕ} (hq : q.Prime) (T : Tower q)
    (hpos : ∀ n, ∃ u : T.ι n → ℝ, (∑ i, (T.page n).mass i * u i = 0) ∧ 0 < familyPencil (T.page n) u) :
    (∃ Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ,
      (∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0) ∧
      (∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
        Tendsto (fun n => familyPencil (T.page n) (Φ n y v)) atTop (𝓝 (zetaDeficit q y v)))) ↔
      _root_.RiemannHypothesis :=
  ⟨fun ⟨Φ, h1, h2⟩ => riemannHypothesis_of_tower hq T Φ h1 h2,
    fun hRH => tower_hypotheses_of_ramanujanAt T ((rh_iff_ramanujanAt hq).1 hRH) hpos⟩

/-! ## The change: `hconv` on the levels' own realisation -/

/-- **A realisation of the windows in the tower.** Linear maps from windows to each page that intertwine `T_q` with the
page's Hecke matrix, send pole-free windows to mass zero, and whose Gram forms converge to the Weil form. -/
structure Realisation {q : ℕ} (T : Tower q) where
  Φ : ∀ n, ℝ → (ℝ → ℝ) →ₗ[ℝ] (T.ι n → ℝ)
  hecke : ∀ n y v i, Φ n y (RH.NaturalHodge.heckeW q v) i = ∑ j, ((T.page n).count i j : ℝ) * Φ n y v j
  cusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0
  gram : ∀ y v, 1 < y → IsWindow y v →
    Tendsto (fun n => ∑ i, (T.page n).mass i * Φ n y v i ^ 2) atTop (𝓝 (weilForm y v))

/-- On a realisation the page's pencil is `4q·Gram(v) − Gram(T_q v)`. -/
theorem familyPencil_realisation {q : ℕ} {T : Tower q} (R : Realisation T) (n : ℕ) (y : ℝ) (v : ℝ → ℝ) :
    familyPencil (T.page n) (R.Φ n y v) = 4 * (q : ℝ) * ∑ i, (T.page n).mass i * R.Φ n y v i ^ 2 -
      ∑ i, (T.page n).mass i * R.Φ n y (RH.NaturalHodge.heckeW q v) i ^ 2 := by
  unfold familyPencil
  rw [T.page_q n]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [R.hecke]

/-- **The changed `hconv` gives the deficit doors' convergence**: on a realisation the pages' pencils converge to `ζ`'s
deficit, and they are nonnegative by the pages' Ramanujan. -/
theorem deficitLimit_of_realisation {q : ℕ} (T : Tower q) (R : Realisation T) : RH.HconvCore.DeficitLimit q := by
  refine ⟨fun n y v => familyPencil (T.page n) (R.Φ n y v), ?_, ?_⟩
  · intro n y v hy hv _ hm
    exact familyPencil_nonneg _ (T.ramanujan n) _ (R.cusp n y v hy hv hm)
  · intro y v hy hv hTv _
    have h := (tendsto_const_nhds (x := 4 * (q : ℝ))).mul (R.gram y v hy hv) |>.sub (R.gram y _ hy hTv)
    refine h.congr fun n => ?_
    dsimp only
    rw [familyPencil_realisation]

/-- **Door: a realisation in a tower gives RH.** -/
theorem riemannHypothesis_of_realisation {q : ℕ} (hq : q.Prime) (T : Tower q) (R : Realisation T) :
    _root_.RiemannHypothesis :=
  (RH.HconvCore.hconv_iff_rh hq).1 (deficitLimit_of_realisation T R)

/-- **The Gram forms alone give RH.** Neither the intertwining nor the pages' Ramanujan is used: a sum of squares with
positive masses is `≥ 0`, and the limit of the Gram forms is the Weil form. -/
theorem riemannHypothesis_of_gram {q : ℕ} (T : Tower q) (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (gram : ∀ y v, 1 < y → IsWindow y v →
      Tendsto (fun n => ∑ i, (T.page n).mass i * Φ n y v i ^ 2) atTop (𝓝 (weilForm y v))) :
    _root_.RiemannHypothesis :=
  RH.HconvCore.intertwining_hconv_rh (fun n y v => ∑ i, (T.page n).mass i * Φ n y v i ^ 2)
    (fun n y v => Finset.sum_nonneg fun i _ => mul_nonneg ((T.page n).mass_pos i).le (sq_nonneg _)) gram

end RH.HconvLevels
