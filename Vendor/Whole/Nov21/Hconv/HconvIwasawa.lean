-- MOVED from intake/raw/plans_2026-11-21/hconv/HconvIwasawa.lean@b75b7a677 (whole file, raw).
import Vendor.Nov21.TowerDoors import Definitions.Def_U64_TowerDoors import Theorems.Thm_RH_TowerDoors_IcosianIwasawa_totalMass_eq import Theorems.Thm_RH_TowerDoors_familyPencil_nonneg import Definitions.Def_U64_HconvCore import Theorems.Thm_RH_HconvCore_hconv_iff_rh import Theorems.Thm_RH_HconvCore_intertwining_hconv_rh import Theorems.Thm_RH_LatchClose_FirstRung_support_of_side import Theorems.Thm_RH_LatchClose_FirstRung_cCoef_eq_zero_first_rung import Theorems.Thm_RH_LatchClose_FirstRung_heckeW_two_apply import Theorems.Thm_RH_LatchClose_FirstRung_primeComb_heckeW_two import Theorems.Thm_RH_LatchClose_FirstRung_heckeW_two_mul import Theorems.Thm_RH_LatchClose_FirstRung_eq_zero_of_le_four import Theorems.Thm_RH_LatchClose_FirstRung_weilForm_zero import Theorems.Thm_RH_LatchClose_FirstRung_cosTransform_sq_le import Theorems.Thm_RH_LatchClose_FirstRung_ramanujanAt_two_of_lt_five import Theorems.Thm_RH_LatchClose_FirstRung_abs_cos_sub_cosh_le import Theorems.Thm_RH_LatchClose_FirstRung_sq_le_of_forall_eps import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_heckeW_two_log_four import Theorems.Thm_RH_LatchClose_FirstRung_log_four import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_heckeW_two_far import Theorems.Thm_RH_LatchClose_FirstRung_phi4Lower_eq_zero_first_rung import Theorems.Thm_RH_LatchClose_FirstRung_kappa_thirteen_halves import Theorems.Thm_RH_LatchClose_FirstRung_rung_facts import Theorems.Thm_RH_LatchClose_FirstRung_integral_arch_sin_ge import Theorems.Thm_RH_LatchClose_FirstRung_kappa_five import Theorems.Thm_RH_LatchClose_FirstRung_primeComb_eq_zero import Theorems.Thm_RH_LatchClose_FirstRung_autocorr_eq_zero_of_far import Theorems.Thm_RH_LatchClose_FirstRung_mul_eq_zero_of_far import Definitions.Def_U64_LatchClose import Theorems.Thm_RH_LatchClose_phi4Witness_sub_Q5 import Theorems.Thm_RH_LatchClose_rieszWeight_nonneg import Definitions.Def_U64_LatticeClasses import Theorems.Thm_YangMills_Walk_sqLoss_step_le import Theorems.Thm_YangMills_sum_sq_diag import Theorems.Thm_YangMills_level167_three_sqLoss import Theorems.Thm_YangMills_level167_two_sqLoss import Theorems.Thm_YangMills_cert167N3_pos import Theorems.Thm_YangMills_HalfStepFamily_ramanujan_of_certificate import Theorems.Thm_YangMills_Walk_loss_add_const import Theorems.Thm_YangMills_Walk_wsum_add_const import Theorems.Thm_YangMills_HalfStepFamily_r_sq import Theorems.Thm_YangMills_Walk_dissipation_ge import Theorems.Thm_YangMills_level11_three_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_kappa_le_one import Theorems.Thm_YangMills_Walk_ip_sq_le import Theorems.Thm_YangMills_Walk_gap_form_of_sq import Theorems.Thm_YangMills_level167_two_dissipation import Theorems.Thm_YangMills_level11_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_kappa_nonneg import Theorems.Thm_YangMills_cert167a3_nonneg import Theorems.Thm_YangMills_sum_sq_linear import Theorems.Thm_YangMills_Walk_sqLoss_iterate_le import Theorems.Thm_YangMills_level167_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_contracts import Theorems.Thm_YangMills_cert167a_nonneg import Theorems.Thm_YangMills_Walk_ip_self_nonneg import Theorems.Thm_YangMills_cert167N_pos import Theorems.Thm_YangMills_level167_two_ramanujan import Theorems.Thm_YangMills_Walk_ip_step_left import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_step_le import Theorems.Thm_YangMills_HalfStepFamily_poincare import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_iterate_le import Theorems.Thm_YangMills_HalfStepFamily_dissipation_ge import Theorems.Thm_YangMills_cert167_three_entry import Theorems.Thm_YangMills_HalfStepFamily_one_sub_r import Theorems.Thm_YangMills_sq_linear import Theorems.Thm_YangMills_level11_two_ramanujan import Theorems.Thm_YangMills_level167_three_dissipation import Theorems.Thm_YangMills_oneClass_ramanujan import Theorems.Thm_YangMills_level11_two_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_r_nonneg import Theorems.Thm_YangMills_qf_comb import Theorems.Thm_YangMills_Walk_poincare import Theorems.Thm_YangMills_Walk_ip_add_const import Theorems.Thm_YangMills_cert167_entry import Theorems.Thm_YangMills_Walk_wsum_step import Theorems.Thm_YangMills_Walk_sqLoss_add_const import Theorems.Thm_YangMills_Walk_total_pos import Theorems.Thm_YangMills_Walk_step_add_const import Definitions.Def_U64_WalkEntropy import Theorems.Thm_YangMills_Walk_hasDerivAt_R import Theorems.Thm_YangMills_Walk_dissipation_nonneg import Theorems.Thm_YangMills_Walk_sum_c_col import Theorems.Thm_YangMills_Walk_sum_c_row import Theorems.Thm_YangMills_Walk_c_nonneg import Theorems.Thm_YangMills_Walk_log_sub_log_sq_le import Theorems.Thm_YangMills_Walk_loss_nonneg import Theorems.Thm_YangMills_Walk_loss_log_le_dissipation import Theorems.Thm_YangMills_Walk_sum_rate_eq_dissipation import Theorems.Thm_YangMills_Walk_c_symm import Theorems.Thm_YangMills_Walk_R_step_le import Theorems.Thm_YangMills_Walk_loss_eq

/-!
# HconvIwasawa: `hconv` on the Iwasawa tower, where the convergence is free

Tom, 2026-11-21: "we should use isosawra towers now" (after "change it something is wrong", `HconvLevels.lean`).

The icosian Iwasawa tower (`RH.TowerDoors.IcosianIwasawa`) has what a general tower lacks: the degeneracy maps `down n`
from page `n + 1` to page `n`, with the masses over each class adding up to `N𝔭` times its mass (`mass_down`). That makes the
tower a filtration: the fiber average `avg` takes a vector on page `n + 1` to page `n`.

* `gram_avg_le`: averaging down a layer does not raise the Gram form, `Gram_n(avg u) ≤ Gram_{n+1}(u)/N𝔭` (Sedrakyan on each
  fiber). With the normalised Gram `ngram n = Gram_n / N𝔭ⁿ` (the pages' mass grows as `N𝔭ⁿ`, `totalMass_eq`):
* `ngram_mono`: along a family compatible with the tower (`IsMartingale`: each page the fiber average of the next) the
  normalised Gram forms increase; `ngram_converges`: bounded, they converge, to their supremum. The convergence of `hconv`
  comes free on the Iwasawa tower.
* `avg_pullback`, `ngram_pullback`: a vector pulled back from a lower page (an old form) is a martingale with constant
  normalised Gram: the growth along a martingale is what each new layer adds.
* `IwasawaRealisation`: `hconv` on the Iwasawa tower: linear maps from windows to the pages, compatible with the tower,
  intertwining `T_q`, mass-zero on pole-free windows, whose normalised Gram forms stay below the Weil form and reach it in the
  supremum. `riemannHypothesis_of_iwasawa`: RH. What it asks is no longer a convergence but an identification: the
  supremum up the tower is the Weil form.
-/

set_option autoImplicit false
noncomputable section

namespace RH.IwasawaHconv

open Filter Topology RH.Thesis RH.TowerDoors Finset
open Classical

variable {q : ℕ} (T : IcosianIwasawa q)

/-- The Gram form of page `n`: `Σ mᵢ uᵢ²`. -/
def gram (n : ℕ) (u : T.ι n → ℝ) : ℝ := ∑ i, (T.page n).mass i * u i ^ 2

/-- The Gram form normalised by the tower's growth: `Gram_n / N𝔭ⁿ`. -/
def ngram (n : ℕ) (u : T.ι n → ℝ) : ℝ := gram T n u / (T.normP : ℝ) ^ n

/-- The fiber average down one layer: `(avg u)ᵢ = Σ_{j ↦ i} mⱼ uⱼ / (N𝔭 · mᵢ)`. -/
def avg (n : ℕ) (u : T.ι (n + 1) → ℝ) : T.ι n → ℝ := fun i =>
  (∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u j) / ((T.normP : ℝ) * (T.page n).mass i)

lemma normP_pos : (0 : ℝ) < T.normP := by exact_mod_cast lt_trans zero_lt_one T.normP_gt

theorem gram_nonneg (n : ℕ) (u : T.ι n → ℝ) : 0 ≤ gram T n u :=
  Finset.sum_nonneg fun i _ => mul_nonneg ((T.page n).mass_pos i).le (sq_nonneg _)

theorem ngram_nonneg (n : ℕ) (u : T.ι n → ℝ) : 0 ≤ ngram T n u :=
  div_nonneg (gram_nonneg T n u) (pow_nonneg (normP_pos T).le n)

/-- **Averaging down a layer does not raise the Gram form**: `Gram_n(avg u) ≤ Gram_{n+1}(u) / N𝔭`. -/
theorem gram_avg_le (n : ℕ) (u : T.ι (n + 1) → ℝ) : gram T n (avg T n u) ≤ gram T (n + 1) u / T.normP := by
  have hN := normP_pos T
  have key : ∀ i, (T.page n).mass i * avg T n u i ^ 2 ≤
      (∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u j ^ 2) / T.normP := by
    intro i
    have hm : 0 < (T.page n).mass i := (T.page n).mass_pos i
    have hsed := Finset.sq_sum_div_le_sum_sq_div (univ.filter (fun j => T.down n j = i))
      (fun j => (T.page (n + 1)).mass j * u j) (g := fun j => (T.page (n + 1)).mass j)
      (fun j _ => (T.page (n + 1)).mass_pos j)
    have hsimp : ∀ j ∈ univ.filter (fun j => T.down n j = i),
        ((T.page (n + 1)).mass j * u j) ^ 2 / (T.page (n + 1)).mass j = (T.page (n + 1)).mass j * u j ^ 2 := by
      intro j _
      have := (T.page (n + 1)).mass_pos j
      field_simp
    rw [Finset.sum_congr rfl hsimp, T.mass_down n i] at hsed
    set A := ∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u j
    have e : (T.page n).mass i * (A / ((T.normP : ℝ) * (T.page n).mass i)) ^ 2 =
        A ^ 2 / ((T.normP : ℝ) * (T.page n).mass i) / T.normP := by
      field_simp
    show (T.page n).mass i * (A / ((T.normP : ℝ) * (T.page n).mass i)) ^ 2 ≤ _
    rw [e]
    exact div_le_div_of_nonneg_right hsed hN.le
  calc gram T n (avg T n u) = ∑ i, (T.page n).mass i * avg T n u i ^ 2 := rfl
    _ ≤ ∑ i, (∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u j ^ 2) / T.normP :=
        Finset.sum_le_sum fun i _ => key i
    _ = gram T (n + 1) u / T.normP := by
        rw [← Finset.sum_div]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (g := T.down n) (fun j _ => Finset.mem_univ _) _

/-- A family on the tower compatible with the degeneracy maps: each page is the fiber average of the next. -/
def IsMartingale (u : ∀ n, T.ι n → ℝ) : Prop := ∀ n, u n = avg T n (u (n + 1))

/-- **Along a martingale the normalised Gram forms increase.** -/
theorem ngram_mono {u : ∀ n, T.ι n → ℝ} (hu : IsMartingale T u) : Monotone fun n => ngram T n (u n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hN := normP_pos T
  have h := gram_avg_le T n (u (n + 1))
  rw [← hu n] at h
  show gram T n (u n) / (T.normP : ℝ) ^ n ≤ gram T (n + 1) (u (n + 1)) / (T.normP : ℝ) ^ (n + 1)
  rw [pow_succ, show gram T (n + 1) (u (n + 1)) / ((T.normP : ℝ) ^ n * T.normP) =
    (gram T (n + 1) (u (n + 1)) / T.normP) / (T.normP : ℝ) ^ n by ring]
  exact div_le_div_of_nonneg_right h (pow_nonneg hN.le n)

/-- **Bounded, they converge**: to their supremum. -/
theorem ngram_converges {u : ∀ n, T.ι n → ℝ} (hu : IsMartingale T u)
    (hb : BddAbove (Set.range fun n => ngram T n (u n))) :
    Tendsto (fun n => ngram T n (u n)) atTop (𝓝 (⨆ n, ngram T n (u n))) :=
  tendsto_atTop_ciSup (ngram_mono T hu) hb

/-- **An old form is a martingale**: the fiber average of a pulled-back vector is the vector. -/
theorem avg_pullback (n : ℕ) (u : T.ι n → ℝ) : avg T n (fun j => u (T.down n j)) = u := by
  funext i
  have hm : 0 < (T.page n).mass i := (T.page n).mass_pos i
  have hN := normP_pos T
  unfold avg
  have h1 : ∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u (T.down n j) =
      (∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j) * u i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [h1, T.mass_down n i]
  field_simp

/-- **An old form's normalised Gram does not grow.** -/
theorem ngram_pullback (n : ℕ) (u : T.ι n → ℝ) : ngram T (n + 1) (fun j => u (T.down n j)) = ngram T n u := by
  have hN := normP_pos T
  have hg : gram T (n + 1) (fun j => u (T.down n j)) = T.normP * gram T n u := by
    unfold gram
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.down n) (fun j _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j * u (T.down n j) ^ 2 =
        (∑ j ∈ univ.filter (fun j => T.down n j = i), (T.page (n + 1)).mass j) * u i ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [h1, T.mass_down n i]
    ring
  unfold ngram
  rw [hg, pow_succ]
  field_simp

/-- **`hconv` on the Iwasawa tower.** Linear maps from windows to the pages, compatible with the tower, intertwining `T_q`
with the pages' Hecke matrices, mass-zero on pole-free windows, whose normalised Gram forms stay below the Weil form and reach
it in the supremum. -/
structure IwasawaRealisation where
  Φ : ∀ n, ℝ → (ℝ → ℝ) →ₗ[ℝ] (T.ι n → ℝ)
  martingale : ∀ y v, IsMartingale T fun n => Φ n y v
  hecke : ∀ n y v i, Φ n y (RH.NaturalHodge.heckeW q v) i = ∑ j, ((T.page n).count i j : ℝ) * Φ n y v j
  cusp : ∀ n y v, 1 < y → IsWindow y v → poleMoment v = 0 → ∑ i, (T.page n).mass i * Φ n y v i = 0
  below : ∀ y v, 1 < y → IsWindow y v → ∀ n, ngram T n (Φ n y v) ≤ weilForm y v
  reach : ∀ y v, 1 < y → IsWindow y v → ⨆ n, ngram T n (Φ n y v) = weilForm y v

/-- On an Iwasawa realisation the normalised Gram forms converge to the Weil form, by the tower alone. -/
theorem tendsto_weilForm (R : IwasawaRealisation T) {y : ℝ} (hy : 1 < y) {v : ℝ → ℝ} (hv : IsWindow y v) :
    Tendsto (fun n => ngram T n (R.Φ n y v)) atTop (𝓝 (weilForm y v)) := by
  have h := ngram_converges T (R.martingale y v) ⟨weilForm y v, by
    rintro _ ⟨n, rfl⟩; exact R.below y v hy hv n⟩
  rwa [R.reach y v hy hv] at h

/-- **Door: `hconv` on the Iwasawa tower gives RH.** -/
theorem riemannHypothesis_of_iwasawa (R : IwasawaRealisation T) : _root_.RiemannHypothesis :=
  RH.HconvCore.intertwining_hconv_rh (fun n y v => ngram T n (R.Φ n y v)) (fun n y v => ngram_nonneg T n _)
    fun y v hy hv => tendsto_weilForm T R hy hv

/-! ## Which part is open -/

/-- **The inequality half is RH.** Maps whose normalised Gram forms stay below the Weil form on every window give RH (page 0
already: `0 ≤ ngram 0 ≤ W`). -/
theorem riemannHypothesis_of_below (Φ : ∀ n, ℝ → (ℝ → ℝ) → T.ι n → ℝ)
    (below : ∀ y v, 1 < y → IsWindow y v → ∀ n, ngram T n (Φ n y v) ≤ weilForm y v) : _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.1 <| RH.Thesis.TheSwing.stability_iff_rh.1 fun x hx g hg =>
    (ngram_nonneg T 0 _).trans (below x g hx hg 0)

theorem avg_zero (n : ℕ) : avg T n (fun _ => 0) = fun _ => 0 := by
  funext i; simp [avg]

theorem ngram_zero (n : ℕ) : ngram T n (fun _ => 0) = 0 := by
  simp [ngram, gram]

/-- **Under RH the zero map meets every condition but the last.** It is linear, a martingale, intertwines `T_q`, is mass-zero,
and its normalised Gram forms (all `0`) stay below the Weil form. So beyond RH the Iwasawa `hconv` asks exactly `reach`: that
the normalised Gram forms rise all the way to the Weil form. -/
theorem zero_meets_all_but_reach (hRH : _root_.RiemannHypothesis) :
    (IsMartingale T fun _ => fun _ => (0 : ℝ)) ∧
    (∀ n (i : T.ι n), (0 : ℝ) = ∑ j, ((T.page n).count i j : ℝ) * 0) ∧
    (∀ n, ∑ i, (T.page n).mass i * (0 : ℝ) = 0) ∧
    (∀ y v, 1 < y → IsWindow y v → ∀ n, ngram T n (fun _ => 0) ≤ weilForm y v) := by
  have hst := RH.Thesis.TheSwing.stability_iff_rh.2 (RH.Connections.thesisRH_iff_rh.2 hRH)
  refine ⟨fun n => (avg_zero T n).symm, fun n i => by simp, fun n => by simp, fun y v hy hv n => ?_⟩
  rw [ngram_zero]
  exact hst y hy v hv

/-! ## The tower side of the fill, exact

A realisation intertwining `T_q` with the pages' Hecke matrices makes the `T_q`-moments of the limit form those of the pages'
Hecke matrices on mass-zero vectors. Every page allows only measures on the Ramanujan interval, at every order: the Hecke
matrix keeps mass zero, so every polynomial combination `w = Σ cₖ Bᵏ u` of a mass-zero `u` is mass-zero, and its pencil
`4q‖w‖² − ‖Bw‖²` (the localized moment form) is `≥ 0`. -/

/-- The page's Hecke matrix applied to a vector. -/
def heckeApply {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (u : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, (F.count i j : ℝ) * u j

/-- **The Hecke matrix keeps mass zero** (Eichler's balance and Ward's count). -/
theorem heckeApply_massZero {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (u : ι → ℝ)
    (hu : ∑ i, F.mass i * u i = 0) : ∑ i, F.mass i * heckeApply F u i = 0 := by
  unfold heckeApply
  have hw : ∀ j, ∑ i, (F.count j i : ℝ) = (F.q : ℝ) + 1 := fun j => by
    rw [← Nat.cast_sum, F.ward j]; push_cast; ring
  calc ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * u j = ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * u j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, F.mass j * (F.count j i : ℝ) * u j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [F.balance i j]
    _ = ∑ j, ∑ i, F.mass j * (F.count j i : ℝ) * u j := Finset.sum_comm
    _ = ∑ j, F.mass j * u j * ((F.q : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hw j, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ((F.q : ℝ) + 1) * ∑ j, F.mass j * u j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hu, mul_zero]

/-- `Bᵏ u`. -/
def heckePow {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, u => u
  | k + 1, u => heckeApply F (heckePow F k u)

theorem heckePow_massZero {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (u : ι → ℝ)
    (hu : ∑ i, F.mass i * u i = 0) (k : ℕ) : ∑ i, F.mass i * heckePow F k u i = 0 := by
  induction k with
  | zero => exact hu
  | succ k ih => exact heckeApply_massZero F _ ih

/-- **Every page fills only measures on the Ramanujan interval, at every order.** For a Ramanujan page, a mass-zero `u` and
any coefficients, `w = Σ_{k ≤ K} cₖ Bᵏ u` has `4q‖w‖² − ‖Bw‖² ≥ 0` (the localized moment form of order `K`) and `‖w‖² ≥ 0`. -/
theorem localized_moment_nonneg {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hram : F.Ramanujan)
    (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) (K : ℕ) (c : ℕ → ℝ) :
    0 ≤ familyPencil F (fun i => ∑ k ∈ Finset.range (K + 1), c k * heckePow F k u i) := by
  apply familyPencil_nonneg F hram
  calc ∑ i, F.mass i * ∑ k ∈ Finset.range (K + 1), c k * heckePow F k u i
      = ∑ k ∈ Finset.range (K + 1), c k * ∑ i, F.mass i * heckePow F k u i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun k _ => by rw [heckePow_massZero F u hu k, mul_zero]

end RH.IwasawaHconv
