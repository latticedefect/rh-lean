import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_Thesis_LevyEnergy_weilForm_eq_ground_state
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_ZQSwitch_Rung_widen_core_of_rungMagic

/-!
# MagicMap: Viazovska's 8D sign mechanism, read on a rung of `widen_core`

Tom: "Yes, map it" (after the sphere-packing table: E8 in dimension 8, Viazovska 2016; Leech in dimension 24, 2017).

The ported Dim8 proof (`intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/`)
closes the Cohn–Elkies bound in four moves. Each has a counterpart for the Weil form at rung `n` (level-`(n+1)` windows,
`L = log(n+1)`):

| Dim8 (port) | rung `n` |
|---|---|
| `gRadial_eq_integral_A`, `fourier_g_eq_integral_B`: value `= sin²(πu/2) · ∫₀^∞ (profile) e^{−πut} dt` | sealed `termK_eq_integral`, `pairing_term`, `weilForm_eq_ground_state`: the archimedean kernel's `τ`-dependence is `∑ₖ ∫₀^∞ 2e^{−(2k+½)u}(1 − cos τu) du`, and `1 − cos = 2 sin²` |
| `A_neg`, `B_pos` (from `Delta_imag_axis_pos`, `FG_inequality_1`): the profile has one sign | `levyTerm_nonneg`, `combEnergy_nonneg` (`Vendor/Nov02/LevyEnergy.lean`), sealed `sq_sub_autocorr_nonneg`: every jump weight `2e^{−(2k+½)u}`, `2Λ(m)/√m` is `≥ 0`, termwise |
| `g_nonpos_of_norm_sq_ge_two`: past the first shell the lattice sees `g`, which must be `≤ 0` there | `levyTerm_split`: past `L` a window sees no jump, so a far jump is exact mass `farTerm L k · ‖g‖²` |
| `LinearProgrammingBound`: positive diagonal `f(0)`, off-diagonal terms `≤ 0` | `weilForm_rung_mass`: diagonal `rungMass n · ‖g‖²`, off-diagonal terms (near jumps, prime jumps) `≥ 0` |

The signs are reversed. Cohn–Elkies has a positive diagonal and nonpositive off-diagonal terms. The rung has nonnegative
off-diagonal terms and a diagonal `rungMass n = k(0) − 2 ∑_{m ≤ n} Λ(m)/√m + ∑ₖ farTerm L k`, negative at `n = 2`
(`rungMass_two_neg`). So the termwise sign that finishes Viazovska's proof does not finish a rung: a rung is exactly a Poincaré
inequality, near and prime jump energy `≥ −rungMass n · ‖g‖²` on photon-free windows (`widen_core_iff_poincare`), and one such
inequality per rung gives RH (`riemannHypothesis_of_poincare`). A `RungMagic n` certificate is one way to supply it
(`poincare_of_rungMagic`).

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean`.
Checked with the lean-lsp MCP and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

namespace RH.ZQSwitch.MagicMap

/-- On a window, `u ↦ A_g(u)` is continuous and `|A_g(u)| ≤ ‖g‖²`. Used to integrate the Lévy terms piece by piece. -/
theorem autocorr_cont_bdd {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Continuous (autocorr g) ∧ ∀ u, |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hpl := RH.Thesis.CC.plancherel_window hg
  have hrep := autocorr_eq_spectral_real_vendored hg
  constructor
  · have : autocorr g = fun u => 1 / Real.pi * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u) := by
      funext u; exact hrep u
    rw [this]
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun τ => cosTransform g τ ^ 2) ?_ ?_ hg2 ?_
    · intro u
      exact ((cosTransform_continuous hg).pow 2 |>.mul
        (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u))).aestronglyMeasurable
    · intro u
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
    · filter_upwards with τ
      exact continuous_const.mul (by fun_prop : Continuous fun u : ℝ => Real.cos (τ * u))
  · intro u
    rw [hrep u]
    have hcos : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
      have hmul : IntegrableOn (fun τ => Real.cos (τ * u) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine Integrable.bdd_mul (c := 1) hg2 ?_ ?_
        · exact (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
        · filter_upwards with τ
          simpa using Real.abs_cos_le_one (τ * u)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    have hle : |∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u)|
        ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 := by
      refine (abs_integral_le_integral_abs).trans
        (setIntegral_mono_on hcos.abs hg2 measurableSet_Ioi fun τ _ => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
    rw [hpl] at hle
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
    calc 1 / Real.pi * |∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u)|
        ≤ 1 / Real.pi * (Real.pi * ∫ w, g w ^ 2) := by gcongr
      _ = ∫ w, g w ^ 2 := by field_simp

/-- The near part of the `k`-th archimedean Lévy term: `∫_{(0, L]} 2e^{−(2k+½)u}(‖g‖² − A_g(u)) du`, the jumps of length at most `L`. -/
noncomputable def nearTerm (L : ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ u in Set.Ioc (0:ℝ) L, 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)

/-- The far mass of the `k`-th archimedean Lévy term: `2e^{−(2k+½)L}/(2k+½) = ∫_L^∞ 2e^{−(2k+½)u} du`. -/
noncomputable def farTerm (L : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L) / (2 * (k : ℝ) + 1 / 2)

/-- The near archimedean jump energy `∑ₖ nearTerm L g k`. -/
noncomputable def nearEnergy (L : ℝ) (g : ℝ → ℝ) : ℝ := ∑' k : ℕ, nearTerm L g k

/-- The far archimedean Lévy mass `∑ₖ farTerm L k = ∫_L^∞ 2e^{−u/2}/(1 − e^{−2u}) du`. -/
noncomputable def farMass (L : ℝ) : ℝ := ∑' k : ℕ, farTerm L k

/-- **A far jump is exact mass.** On a level-`x` window (`x > 1`), the `k`-th archimedean Lévy term is its near part plus
`farTerm (log x) k · ‖g‖²`: a jump longer than `log x` moves the window off itself, so it costs `‖g‖²` exactly. This is the
Lévy-form reading of a cosine beyond `log x` reading nothing on level-`x` windows. -/
theorem levyTerm_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (k : ℕ) :
    levyTerm g k = nearTerm (Real.log x) g k + farTerm (Real.log x) k * ∫ w, g w ^ 2 := by
  obtain ⟨hc, hb⟩ := autocorr_cont_bdd hg
  set L := Real.log x
  have hL : 0 < L := Real.log_pos hx
  set b : ℝ := 2 * (k : ℝ) + 1 / 2
  have hbp : 0 < b := by positivity
  set G := ∫ w, g w ^ 2
  set f : ℝ → ℝ := fun u => 2 * Real.exp (-b * u) * (G - autocorr g u)
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hf : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' (hexp.const_mul (4 * G)) ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => 2 * Real.exp (-b * u)).aestronglyMeasurable.restrict.mul
        ((continuous_const.sub hc).aestronglyMeasurable.restrict)
    · filter_upwards with u
      have h1 := hb u
      have hG : 0 ≤ G := integral_nonneg fun w => sq_nonneg _
      have hA : |G - autocorr g u| ≤ 2 * G := by
        rw [abs_le] at h1 ⊢; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.exp (-b * u))]
      calc 2 * Real.exp (-b * u) * |G - autocorr g u| ≤ 2 * Real.exp (-b * u) * (2 * G) := by gcongr
        _ = 4 * G * Real.exp (-b * u) := by ring
  have hU : Set.Ioi (0:ℝ) = Set.Ioc 0 L ∪ Set.Ioi L := (Set.Ioc_union_Ioi_eq_Ioi hL.le).symm
  have hlev : levyTerm g k = ∫ u in Set.Ioi (0:ℝ), f u := rfl
  rw [hlev, hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set (by intro u hu; exact hu.1)) (hf.mono_set (fun u hu => lt_trans hL hu))]
  have hfar : ∫ u in Set.Ioi L, f u = ∫ u in Set.Ioi L, G * (2 * Real.exp (-b * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [f, RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg hu, sub_zero]; ring
  rw [hfar, integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith) L]
  simp only [nearTerm, farTerm, f, b, G, L]
  field_simp

/-- Each near Lévy term is `≥ 0`. -/
theorem nearTerm_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (L : ℝ) (k : ℕ) : 0 ≤ nearTerm L g k := by
  unfold nearTerm
  refine setIntegral_nonneg measurableSet_Ioc fun u _ => ?_
  have := sq_sub_autocorr_nonneg_vendored hg u
  positivity

/-- The archimedean Lévy terms of a window are summable. -/
theorem summable_levyTerm {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Summable (levyTerm g) := by
  have hk := RH.ConnectWeil.archWin_all x g hg
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0)) (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * RH.Thesis.CC.termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, RH.Thesis.CC.termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold RH.Thesis.CC.termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => RH.Thesis.CC.termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (RH.Thesis.CC.termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * RH.Thesis.CC.termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK τ).sum_le_tsum (Finset.range N) (fun n _ => RH.Thesis.CC.termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ => ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * RH.Thesis.CC.termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (RH.Thesis.CC.termK_nonneg n τ)) hpartial
  refine (hsumInt.mul_left (1 / Real.pi)).congr fun n => ?_
  exact pairing_term_vendored hg n

/-- Each far Lévy term is bounded by a geometric term: `farTerm L k ≤ 4 e^{−L/2} (e^{−2L})ᵏ`. -/
theorem farTerm_le_geom (L : ℝ) (k : ℕ) : farTerm L k ≤ 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k := by
  unfold farTerm
  have hb : (1 / 2 : ℝ) ≤ 2 * (k : ℝ) + 1 / 2 := by have : (0:ℝ) ≤ k := k.cast_nonneg; linarith
  have he : Real.exp (-(2 * (k : ℝ) + 1 / 2) * L) = Real.exp (-L / 2) * Real.exp (-2 * L) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [he, div_le_iff₀ (by linarith)]
  have h0 : 0 ≤ Real.exp (-L / 2) * Real.exp (-2 * L) ^ k := by positivity
  nlinarith

/-- The far Lévy terms at `L > 0` are summable. -/
theorem summable_farTerm {L : ℝ} (hL : 0 < L) : Summable (farTerm L) := by
  have hr : Real.exp (-2 * L) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hgeo : Summable (fun k : ℕ => 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  exact Summable.of_nonneg_of_le (fun k => by unfold farTerm; positivity) (farTerm_le_geom L) hgeo

/-- **The archimedean jump energy at level `x`, split at `log x`**: `E(g) = nearEnergy (log x) g + farMass (log x) · ‖g‖²` on every
level-`x` window, `x > 1`. -/
theorem levyEnergy_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    levyEnergy g = nearEnergy (Real.log x) g + farMass (Real.log x) * ∫ w, g w ^ 2 := by
  have hF := (summable_farTerm (Real.log_pos hx)).mul_right (∫ w, g w ^ 2)
  have hN : Summable (nearTerm (Real.log x) g) := by
    refine ((summable_levyTerm hg).sub hF).congr fun k => ?_
    rw [levyTerm_split hx hg k]; ring
  unfold levyEnergy nearEnergy farMass
  rw [← tsum_mul_right, ← hN.tsum_add hF]
  exact tsum_congr fun k => levyTerm_split hx hg k

/-- **The mass form of the Weil form at level `x`**: on every level-`x` window (`x > 1`),
`weilForm x g = 2M₀² + nearEnergy (log x) g + combEnergy x g + (k(0) − 2 ∑_{m ≤ x} Λ(m)/√m + farMass (log x)) · ‖g‖²`,
with `nearEnergy ≥ 0` and `combEnergy ≥ 0`. The far archimedean jumps have moved into the mass. -/
theorem weilForm_mass {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + nearEnergy (Real.log x) g + combEnergy x g
      + (archKernel 0 - 2 * combMass x + farMass (Real.log x)) * ∫ w, g w ^ 2 := by
  rw [weilForm_eq_ground_state hg, levyEnergy_split hx hg]; ring

/-- The near archimedean jump energy is `≥ 0`. -/
theorem nearEnergy_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (L : ℝ) : 0 ≤ nearEnergy L g :=
  tsum_nonneg fun k => nearTerm_nonneg hg L k

/-- **The rung mass at `n`**: `k(0) − 2 ∑_{m ≤ n} Λ(m)/√m + farMass (log(n+1))`, the diagonal coefficient of `weilForm n` on
level-`(n+1)` windows. The prime `n + 1` does not enter it. -/
noncomputable def rungMass (n : ℕ) : ℝ := archKernel 0 - 2 * combMass (n : ℝ) + farMass (Real.log ((n : ℝ) + 1))

/-- **The rung in mass form.** For `n ≥ 2` and every level-`(n+1)` window,
`weilForm n g = 2M₀² + nearEnergy (log(n+1)) g + combEnergy n g + rungMass n · ‖g‖²`. The new prime `n + 1` sits at the endpoint
`log(n+1)`, where its jump is exact mass and cancels its own comb mass. -/
theorem weilForm_rung_mass {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm (n : ℝ) g = 2 * poleMoment g ^ 2 + nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g
      + rungMass n * ∫ w, g w ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg, weilForm_mass hx hg]
  have h1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
  have h0 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hA : autocorr g (Real.log ((n + 1 : ℕ) : ℝ)) = 0 := by
    rw [hcast]; exact RH.Stitch.B2.autocorr_endpoint_zero hx hg
  have hE : combEnergy ((n : ℝ) + 1) g = combEnergy (n : ℝ) g
      + 2 * (Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ∫ w, g w ^ 2 := by
    unfold combEnergy
    rw [h1, h0, Finset.sum_Icc_succ_top (by omega), hA, sub_zero]
  have hM : combMass ((n : ℝ) + 1) = combMass (n : ℝ) + Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    unfold combMass
    rw [h1, h0, Finset.sum_Icc_succ_top (by omega)]
  rw [hE, hM]; unfold rungMass; ring

/-- **A rung is a Poincaré inequality.** For `n ≥ 2`, photon-free positivity of `weilForm n` on level-`(n+1)` windows (`widen_core`
at `n`) holds iff every photon-free level-`(n+1)` window has near and prime jump energy at least `−rungMass n · ‖g‖²`. -/
theorem widen_core_iff_poincare {n : ℕ} (hn : 2 ≤ n) :
    (∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      (∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g) := by
  constructor
  · intro H g hg hM
    have := H g hg hM
    rw [weilForm_rung_mass hn hg, hM] at this
    linarith
  · intro H g hg hM
    have := H g hg hM
    rw [weilForm_rung_mass hn hg, hM]
    linarith

/-- **A rung certificate is a Poincaré certificate.** A `RungMagic n` (`n ≥ 2`) gives, on every photon-free level-`(n+1)` window,
near and prime jump energy at least `−rungMass n · ‖g‖²`. -/
theorem poincare_of_rungMagic {n : ℕ} (hn : 2 ≤ n) (C : RH.ZQSwitch.Rung.RungMagic n) :
    ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g :=
  (widen_core_iff_poincare hn).mp fun g hg hM => RH.ZQSwitch.Rung.widen_core_of_rungMagic hn C g hg hM

/-- **A nonnegative rung mass closes the rung outright**, pole included: if `rungMass n ≥ 0` (`n ≥ 2`), then
`weilForm n g ≥ 2M₀² ≥ 0` on every level-`(n+1)` window. -/
theorem weilForm_ge_of_rungMass_nonneg {n : ℕ} (hn : 2 ≤ n) (h : 0 ≤ rungMass n) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) : 2 * poleMoment g ^ 2 ≤ weilForm (n : ℝ) g := by
  rw [weilForm_rung_mass hn hg]
  have h1 := nearEnergy_nonneg hg (Real.log ((n : ℝ) + 1))
  have h2 : 0 ≤ combEnergy (n : ℝ) g := by
    unfold combEnergy
    refine Finset.sum_nonneg fun m _ => ?_
    have := sq_sub_autocorr_nonneg_vendored hg (Real.log (m : ℝ))
    have : 0 ≤ Λ m / Real.sqrt (m : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    positivity
  have h3 : 0 ≤ rungMass n * ∫ w, g w ^ 2 := mul_nonneg h (integral_nonneg fun w => sq_nonneg _)
  linarith

/-- **RH from one Poincaré inequality per rung.** If for every `n ≥ 2` every photon-free level-`(n+1)` window has near and prime
jump energy at least `−rungMass n · ‖g‖²`, Mathlib's `RiemannHypothesis` holds (through the sealed `riemannHypothesis_of_widen_core`). -/
theorem riemannHypothesis_of_poincare
    (H : ∀ n : ℕ, 2 ≤ n → ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ g hg hM =>
    (widen_core_iff_poincare hn).mpr (H n hn) g hg hM

/-- `k(0) = Re ψ(¼) − log π < −24/5`. -/
theorem archKernel_zero_lt : archKernel 0 < -24 / 5 := by
  have hs := RH.Thesis.CC.hasSum_t0
  have hneg : HasSum (fun n => -RH.Thesis.CC.t0 n)
      (-(archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant)) := hs.neg
  have hle := sum_le_hasSum (Finset.range 2) (fun n _ => by
      unfold RH.Thesis.CC.t0
      have h1 : (0:ℝ) < (n:ℝ) + 1 / 4 := by positivity
      have h2 : 1 / ((n:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1 / 4) := one_div_le_one_div_of_le h1 (by linarith)
      linarith) hneg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, RH.Thesis.CC.t0] at hle
  norm_num at hle
  have hpi : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    have := Real.exp_one_lt_d9
    have := Real.pi_gt_three
    linarith
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-- `2 ∑_{m ≤ 2} Λ(m)/√m = √2 log 2 > 97/100`. -/
theorem two_combMass_two_gt : 97 / 100 < 2 * combMass ((2 : ℕ) : ℝ) := by
  unfold combMass
  have h2 : ⌊((2 : ℕ) : ℝ)⌋₊ = 2 := Nat.floor_natCast 2
  rw [h2, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
    ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  have hs : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hl := Real.log_two_gt_d9
  simp only [Real.sqrt_one, div_one, zero_add]
  rw [← mul_div_assoc, lt_div_iff₀ hs0]
  nlinarith

/-- `farMass (log 3) ≤ 9/(2√3) < 2602/1000`: the far archimedean Lévy mass of a level-3 window. -/
theorem farMass_log_three_lt : farMass (Real.log 3) < 2602 / 1000 := by
  set L := Real.log 3 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hr : Real.exp (-2 * L) = 1 / 9 := by
    rw [show -2 * L = -(2 * L) by ring, Real.exp_neg,
      show 2 * L = Real.log (3 ^ 2) by rw [Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
    norm_num
  set y := Real.exp (L / 2) with hydef
  have hy0 : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 = 3 := by rw [sq, ← Real.exp_add, add_halves, hLdef, Real.exp_log (by norm_num)]
  have hy : 173 / 100 < y := by nlinarith
  have hh : Real.exp (-L / 2) = 1 / y := by rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, one_div]
  have hgeo : Summable (fun k : ℕ => 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [hr]; norm_num)).mul_left _
  have hle : farMass L ≤ ∑' k : ℕ, 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k :=
    (summable_farTerm hL).tsum_le_tsum (farTerm_le_geom L) hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by rw [hr]; norm_num), hr, hh] at hle
  have : 4 * (1 / y) * (1 - 1 / 9)⁻¹ < 2602 / 1000 := by
    rw [show 4 * (1 / y) * (1 - 1 / 9 : ℝ)⁻¹ = 9 / (2 * y) by field_simp; norm_num, div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **The rung mass at `n = 2` is negative**: `rungMass 2 < −24/5 − 97/100 + 2602/1000 < 0`. So rung 2 does not close by the
diagonal alone: it needs the Poincaré inequality of `widen_core_iff_poincare` with a strictly positive constant. -/
theorem rungMass_two_neg : rungMass 2 < 0 := by
  unfold rungMass
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [h3]
  have h1 := archKernel_zero_lt
  have h2 : 97 / 100 < 2 * combMass ((2 : ℕ) : ℝ) := two_combMass_two_gt
  have h4 := farMass_log_three_lt
  simp only [Nat.cast_ofNat] at h2 ⊢
  linarith

end RH.ZQSwitch.MagicMap
