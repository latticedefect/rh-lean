import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_Thesis_LevyEnergy_weilForm_eq_ground_state
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_ZQSwitch_Rung_widen_core_of_rungMagic
import Theorems.Thm_sech_fourier
import Theorems.Thm_RH_HornWick_Wick_weilForm_wick
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_density_set
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole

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

**The surface** (Tom: "surface area as well entropy", "the angles and the rotations complex time", "Yes, chase it"). A jump `u` and
its reflection `log x − u` about the window's midpoint together move the whole window off itself (`autocorr_reflect`), and a jump
past the half-window moves at least half of it (`autocorr_le_half`). So the near jumps cost at least the Lévy weight of
`[(log x)/2, log x]` (`nearEnergy_ge_surface`), and at rung 2 the prime `2` (`log 2 > (log 3)/2`) counts at half strength:
`weilForm 2 g ≥ 2M₀² + surfaceMass2 · ‖g‖²` (`weilForm_two_ge_surface`), with `surfaceMass2 = k(0) − (log 2)/√2 + farMass((log 3)/2)`.
It is still negative (`surfaceMass2_neg`); the jumps that stay inside the window must supply the rest.

**The flip, then the bulk** (Tom: "Flip, then bulk", "the gluon fliping 2D blackhole", "the angles and the rotations complex time").
In position space the pole term reads `cosh(t/2)` (`photon_pairing`) and the flip reads `(1/4)/cosh(t/2)` (`flip_pairing`, from
`sech_fourier` at the complex angle `ω = 2πiτ`). On photon-free windows the flip is seen only through its distance from the nearest
photon multiple (`flip_decouple`); at level 3 that is at most `(2 log 3/25)·‖g‖²` (`flip_decouple_three`). The same photon
identity pins the cosh-average of the jump costs on photon-free windows (`photonFree_jump_identity`), which bounds the near
energy below by `2 tanh((log x)/2) · jumpDensity (log x) · ‖g‖²` (`nearEnergy_ge_photon`). At rung 2 this gives
`weilForm 2 g ≥ photonFreeMass2 · ‖g‖²` on photon-free windows (`weilForm_two_ge_photonFree`); `photonFreeMass2 < 0`
(`photonFreeMass2_neg`).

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

/-! ## The surface: a jump and its reflection about the window's midpoint -/

/-- The window's `L²` mass on `[−a, a − u]`, `a = (log x)/2`: what the shift by `u` leaves overlapping. -/
noncomputable def overlapMass (x : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in (-(Real.log x / 2))..(Real.log x / 2 - u), g w ^ 2

/-- On a level-`x` window, `‖g‖² = ∫_{−a}^{a} g²`, `a = (log x)/2`. -/
theorem sq_integral_eq_interval {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∫ w, g w ^ 2) = ∫ w in (-(Real.log x / 2))..(Real.log x / 2), g w ^ 2 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; linarith
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
  have : Real.log x / 2 < |w| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  rw [hg.support w this]; ring

/-- The overlap mass and its reflection add up to the whole mass: `overlapMass u + overlapMass (log x − u) = ‖g‖²` for
every `u` (oriented integrals over `[−a, a − u]` and `[a − u, a]` tile `[−a, a]`, the second by `w ↦ −w`). -/
theorem overlapMass_reflect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    overlapMass x g u + overlapMass x g (Real.log x - u) = ∫ w, g w ^ 2 := by
  have hc : Continuous fun w => g w ^ 2 := hg.smooth.continuous.pow 2
  set a := Real.log x / 2
  have hneg : overlapMass x g (Real.log x - u) = ∫ w in (a - u)..a, g w ^ 2 := by
    unfold overlapMass
    have e := intervalIntegral.integral_comp_neg (a := -a) (b := u - a) (fun w => g w ^ 2)
    simp only [hg.even] at e
    rw [show a - (Real.log x - u) = u - a by simp only [a]; ring, e]
    congr 1 <;> ring
  rw [hneg, sq_integral_eq_interval hx hg]
  unfold overlapMass
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- **A shift reads at most its overlap**: `A_g(u) ≤ overlapMass u` for `0 ≤ u ≤ log x` on a level-`x` window
(`g(w) g(w+u) ≤ (g(w)² + g(w+u)²)/2` on the overlap `[−a, a − u]`, and the two halves agree by evenness). -/
theorem autocorr_le_overlapMass {x : ℝ} (_hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu0 : 0 ≤ u) (huL : u ≤ Real.log x) : autocorr g u ≤ overlapMass x g u := by
  have hgc : Continuous g := hg.smooth.continuous
  set a := Real.log x / 2 with hadef
  have hle : -a ≤ a - u := by linarith
  have h1 : autocorr g u = ∫ w in (-a)..(a - u), g w * g (w + u) := by
    unfold autocorr
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with h | h
    · rw [hg.support w (by rw [abs_of_neg (by linarith)]; linarith [hadef]), zero_mul]
    · rw [hg.support (w + u) (by rw [abs_of_pos (by linarith)]; linarith [hadef]), mul_zero]
  have hint1 : IntervalIntegrable (fun w => g w * g (w + u)) volume (-a) (a - u) :=
    (hgc.mul (hgc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun w => (g w ^ 2 + g (w + u) ^ 2) / 2) volume (-a) (a - u) :=
    (((hgc.pow 2).add ((hgc.comp (continuous_id.add continuous_const)).pow 2)).div_const 2).intervalIntegrable _ _
  rw [h1]
  refine (intervalIntegral.integral_mono_on hle hint1 hint2 fun w _ => by
    nlinarith [sq_nonneg (g w - g (w + u))]).trans_eq ?_
  have hsplit : ∫ w in (-a)..(a - u), (g w ^ 2 + g (w + u) ^ 2) / 2
      = (∫ w in (-a)..(a - u), g w ^ 2) / 2 + (∫ w in (-a)..(a - u), g (w + u) ^ 2) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (f := fun w => g w ^ 2) (g := fun w => g (w + u) ^ 2)
        ((hgc.pow 2).intervalIntegrable _ _)
        (((hgc.comp (continuous_id.add continuous_const)).pow 2).intervalIntegrable _ _), add_div]
  have hshift : ∫ w in (-a)..(a - u), g (w + u) ^ 2 = ∫ w in (-a)..(a - u), g w ^ 2 := by
    have e := intervalIntegral.integral_comp_neg (a := -a) (b := a - u) (fun w => g w ^ 2)
    simp only [hg.even] at e
    rw [intervalIntegral.integral_comp_add_right (fun w => g w ^ 2) u, show a - u + u = a by ring,
      show -a + u = -(a - u) by ring, e, neg_neg]
  rw [hsplit, hshift]; unfold overlapMass; ring

/-- **A jump and its reflection about the midpoint read at most the whole window**: `A_g(u) + A_g(log x − u) ≤ ‖g‖²` for
`0 ≤ u ≤ log x`. A jump `u` and its reflection `log x − u` together move at least all of the window's mass off itself. -/
theorem autocorr_reflect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu0 : 0 ≤ u) (huL : u ≤ Real.log x) :
    autocorr g u + autocorr g (Real.log x - u) ≤ ∫ w, g w ^ 2 := by
  have h1 := autocorr_le_overlapMass hx hg hu0 huL
  have h2 := autocorr_le_overlapMass hx hg (u := Real.log x - u) (by linarith) (by linarith)
  have h3 := overlapMass_reflect hx hg u
  linarith

/-- **A jump past the half-window reads at most half the window**: `A_g(u) ≤ ‖g‖²/2` for `u ≥ (log x)/2`. -/
theorem autocorr_le_half {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu : Real.log x / 2 ≤ u) : autocorr g u ≤ (∫ w, g w ^ 2) / 2 := by
  have hL := Real.log_pos hx
  rcases le_or_gt u (Real.log x) with huL | huL
  · have hc : Continuous fun w => g w ^ 2 := hg.smooth.continuous.pow 2
    have h1 := autocorr_le_overlapMass hx hg (by linarith) huL
    have hhalf := overlapMass_reflect hx hg (Real.log x / 2)
    rw [show Real.log x - Real.log x / 2 = Real.log x / 2 by ring] at hhalf
    have hmono : overlapMass x g u ≤ overlapMass x g (Real.log x / 2) := by
      unfold overlapMass
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun w => sq_nonneg _) (hc.intervalIntegrable _ _)
    linarith
  · rw [RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg huL]
    exact div_nonneg (integral_nonneg fun w => sq_nonneg _) (by norm_num)

/-- **The surface of each near Lévy term**: `nearTerm (log x) g k ≥ (farTerm ((log x)/2) k − farTerm (log x) k) · ‖g‖²` on a
level-`x` window. Pairing each jump `u ≤ (log x)/2` with its reflection `log x − u` (`autocorr_reflect`), and using that the
weight `2e^{−(2k+½)u}` is larger at the shorter jump, the near jumps cost at least the weight of `[(log x)/2, log x]`. -/
theorem nearTerm_ge_surface {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (k : ℕ) :
    (farTerm (Real.log x / 2) k - farTerm (Real.log x) k) * (∫ w, g w ^ 2) ≤ nearTerm (Real.log x) g k := by
  obtain ⟨hc, -⟩ := autocorr_cont_bdd hg
  set L := Real.log x with hLdef
  have hL : 0 < L := Real.log_pos hx
  set b : ℝ := 2 * (k : ℝ) + 1 / 2 with hbdef
  have hbp : 0 < b := by positivity
  set G := ∫ w, g w ^ 2 with hGdef
  set f : ℝ → ℝ := fun u => 2 * Real.exp (-b * u) * (G - autocorr g u) with hfdef
  have hfc : Continuous f := by
    simp only [hfdef]; exact (by fun_prop : Continuous fun u : ℝ => 2 * Real.exp (-b * u)).mul (continuous_const.sub hc)
  have hnear : nearTerm L g k = ∫ u in (0:ℝ)..L, f u := by
    rw [intervalIntegral.integral_of_le hL.le]; rfl
  have hfr : Continuous fun v => f (L - v) := hfc.comp (continuous_const.sub continuous_id)
  have hA1 : ∫ v in (L / 2)..L, f (L - v) = ∫ u in (0:ℝ)..(L / 2), f u := by
    rw [intervalIntegral.integral_comp_sub_left f L]; congr 1 <;> ring
  have hhalf : (∫ u in (0:ℝ)..L, f u) = ∫ v in (L / 2)..L, (f (L - v) + f v) := by
    rw [intervalIntegral.integral_add (f := fun v => f (L - v)) (g := f) (hfr.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _), hA1]
    exact (intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  have hpt : ∀ v ∈ Set.Icc (L / 2) L, G * (2 * Real.exp (-b * v)) ≤ f (L - v) + f v := by
    rintro v ⟨hv1, hv2⟩
    have hr := autocorr_reflect hx hg (u := L - v) (by linarith) (by linarith)
    rw [show L - (L - v) = v by ring] at hr
    have hn1 := sq_sub_autocorr_nonneg_vendored hg (L - v)
    have hexp : Real.exp (-b * v) ≤ Real.exp (-b * (L - v)) := Real.exp_le_exp.mpr (by nlinarith)
    have hpos : 0 < Real.exp (-b * v) := Real.exp_pos _
    simp only [hfdef]
    nlinarith [mul_le_mul_of_nonneg_right hexp hn1]
  have hi1 : IntervalIntegrable (fun v : ℝ => G * (2 * Real.exp (-b * v))) volume (L / 2) L :=
    (by fun_prop : Continuous fun v : ℝ => G * (2 * Real.exp (-b * v))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v => f (L - v) + f v) volume (L / 2) L :=
    (hfr.add hfc).intervalIntegrable _ _
  have hlow := intervalIntegral.integral_mono_on (by linarith) hi1 hi2 hpt
  rw [hnear, hhalf]
  refine le_trans (le_of_eq ?_) hlow
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hexpI : ∫ v in (L / 2)..L, Real.exp (-b * v) = (Real.exp (-b * (L / 2)) - Real.exp (-b * L)) / b := by
    rw [intervalIntegral.integral_comp_mul_left (fun v => Real.exp v) (by linarith : (-b) ≠ 0), integral_exp,
      smul_eq_mul]
    field_simp
    ring_nf
  have hf1 : farTerm (L / 2) k = 2 * Real.exp (-b * (L / 2)) / b := rfl
  have hf2 : farTerm L k = 2 * Real.exp (-b * L) / b := rfl
  rw [hexpI, hf1, hf2]; field_simp

/-- The near Lévy terms of a level-`x` window are summable. -/
theorem summable_nearTerm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (nearTerm (Real.log x) g) := by
  have hF := (summable_farTerm (Real.log_pos hx)).mul_right (∫ w, g w ^ 2)
  refine ((summable_levyTerm hg).sub hF).congr fun k => ?_
  rw [levyTerm_split hx hg k]; ring

/-- **The surface of the near energy**: `nearEnergy (log x) g ≥ (farMass ((log x)/2) − farMass (log x)) · ‖g‖²`. -/
theorem nearEnergy_ge_surface {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (farMass (Real.log x / 2) - farMass (Real.log x)) * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log x) g := by
  have hL := Real.log_pos hx
  have h1 := summable_farTerm (L := Real.log x / 2) (by linarith)
  have h2 := summable_farTerm hL
  unfold farMass nearEnergy
  rw [← h1.tsum_sub h2, ← tsum_mul_right]
  exact ((h1.sub h2).mul_right _).tsum_le_tsum (fun k => nearTerm_ge_surface hx hg k) (summable_nearTerm hx hg)

/-- **The surface mass at rung 2**: `k(0) − (log 2)/√2 + farMass ((log 3)/2)`. The prime `2` enters at half strength: its jump
`log 2` exceeds the half-window `(log 3)/2`, so it moves at least half the window off itself. -/
noncomputable def surfaceMass2 : ℝ := archKernel 0 - Real.log 2 / Real.sqrt 2 + farMass (Real.log 3 / 2)

/-- **Rung 2 with its surface**: on every level-`3` window, `weilForm 2 g ≥ 2M₀² + surfaceMass2 · ‖g‖²`. -/
theorem weilForm_two_ge_surface {g : ℝ → ℝ} (hg : IsWindow (((2 : ℕ) : ℝ) + 1) g) :
    2 * poleMoment g ^ 2 + surfaceMass2 * (∫ w, g w ^ 2) ≤ weilForm ((2 : ℕ) : ℝ) g := by
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hx : (1 : ℝ) < ((2 : ℕ) : ℝ) + 1 := by norm_num
  rw [weilForm_rung_mass le_rfl hg]
  have hS := nearEnergy_ge_surface hx hg
  rw [h3] at hS
  -- the prime 2 at half strength
  have hlog : Real.log 3 / 2 ≤ Real.log 2 := by
    have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this; push_cast at this; linarith
  have hA := autocorr_le_half (x := 3) (by norm_num) (by rw [← h3]; exact hg) hlog
  have hC : combEnergy ((2 : ℕ) : ℝ) g
      = 2 * (Real.log 2 / Real.sqrt 2) * ((∫ w, g w ^ 2) - autocorr g (Real.log 2)) := by
    unfold combEnergy
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  have hM : combMass ((2 : ℕ) : ℝ) = Real.log 2 / Real.sqrt 2 := by
    unfold combMass
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  have hc0 : 0 ≤ Real.log 2 / Real.sqrt 2 := div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
  have hG : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun w => sq_nonneg _
  unfold rungMass surfaceMass2
  rw [hC, hM, h3]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ 2 * (Real.log 2 / Real.sqrt 2))]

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

/-! ## The flip and the photon in complex time -/

/-- **The flip's cosine density**: `∫ cos(τu)/cosh(u/2) du = 2π/cosh(πτ)`, from `sech_fourier` at the complex angle
`ω = 2πiτ` (`1/cos(ω/2) = 1/cosh(πτ)`) and `u = 2πr`. -/
theorem integral_sech_half_cos (τ : ℝ) :
    ∫ u : ℝ, (1 / Real.cosh (u / 2)) * Real.cos (τ * u) = 2 * Real.pi / Real.cosh (Real.pi * τ) := by
  set ω : ℂ := ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I with hω
  have hre : |ω.re| < Real.pi := by simp [hω, Real.pi_pos]
  obtain ⟨hint, hval⟩ := sech_fourier ω hre
  have hpt : ∀ r : ℝ, (Complex.exp (ω * r) / (Real.cosh (Real.pi * r) : ℂ)).re
      = Real.cos (2 * Real.pi * τ * r) / Real.cosh (Real.pi * r) := by
    intro r
    rw [show ω * r = ((2 * Real.pi * τ * r : ℝ) : ℂ) * Complex.I by rw [hω]; push_cast; ring]
    rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have hcos : Complex.cos (ω / 2) = (Real.cosh (Real.pi * τ) : ℂ) := by
    rw [show ω / 2 = ((Real.pi * τ : ℝ) : ℂ) * Complex.I by rw [hω]; push_cast; ring, Complex.cos_mul_I]
    push_cast; ring_nf
  have h1 : ∫ r : ℝ, Real.cos (2 * Real.pi * τ * r) / Real.cosh (Real.pi * r) = 1 / Real.cosh (Real.pi * τ) := by
    have e := integral_re hint
    simp only [RCLike.re_to_complex] at e
    simp_rw [hpt] at e
    rw [e, hval, hcos, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have h2 : ∫ r : ℝ, Real.cos (2 * Real.pi * τ * r) / Real.cosh (Real.pi * r)
      = ∫ r : ℝ, (fun u : ℝ => (1 / Real.cosh (u / 2)) * Real.cos (τ * u)) (2 * Real.pi * r) := by
    congr 1; funext r; simp only; rw [show 2 * Real.pi * r / 2 = Real.pi * r by ring]; ring_nf
  have hcv := Measure.integral_comp_mul_left (fun u : ℝ => (1 / Real.cosh (u / 2)) * Real.cos (τ * u)) (2 * Real.pi)
  rw [h2, hcv] at h1
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi), smul_eq_mul] at h1
  have hc : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  rw [eq_div_iff hc.ne']
  rw [inv_mul_eq_iff_eq_mul₀ hpi.ne', mul_one_div, eq_div_iff hc.ne'] at h1
  linarith

/-- `u ↦ 1/cosh(u/2)` is integrable on `ℝ`. -/
theorem integrable_sech_half : Integrable (fun u : ℝ => 1 / Real.cosh (u / 2)) := by
  obtain ⟨hint, -⟩ := sech_fourier 0 (by simp [Real.pi_pos])
  have h1 := hint.re
  have h2 : (fun r : ℝ => RCLike.re (Complex.exp (0 * r) / (Real.cosh (Real.pi * r) : ℂ)))
      = fun r : ℝ => 1 / Real.cosh (Real.pi * r) := by
    funext r; simp only [zero_mul, Complex.exp_zero, RCLike.re_to_complex]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h2] at h1
  have h3 := h1.comp_mul_left' (R := 1 / (2 * Real.pi)) (by positivity)
  refine h3.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only; congr 2; field_simp

/-- **The flip as a cosine density**: `flipKernel τ = ∫ (1/4)(1/cosh(u/2)) cos(τu) du`. -/
theorem flipKernel_eq_density (τ : ℝ) :
    RH.HornWick.Wick.flipKernel τ = ∫ u in Set.univ, (1 / 4 * (1 / Real.cosh (u / 2))) * Real.cos (τ * u) := by
  rw [setIntegral_univ]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_sech_half_cos]
  unfold RH.HornWick.Wick.flipKernel; ring

/-- On a window, `A_g` is even. -/
theorem autocorr_neg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) : autocorr g (-u) = autocorr g u := by
  rw [autocorr_eq_spectral_real_vendored hg, autocorr_eq_spectral_real_vendored hg]
  simp_rw [mul_neg, Real.cos_neg]

/-- On a level-`x` window, `A_g(u) = 0` for `|u| > log x`. -/
theorem autocorr_eq_zero_of_abs {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ} (hu : Real.log x < |u|) :
    autocorr g u = 0 := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu; exact RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg hu
  · rw [abs_of_neg h] at hu
    rw [← autocorr_neg hg, RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg hu]

/-- **The photon in position space**: `∫_{−log x}^{log x} cosh(t/2) A_g(t) dt = M₀²` on a level-`x` window. -/
theorem photon_pairing {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ t in (-Real.log x)..(Real.log x), Real.cosh (t / 2) * autocorr g t = poleMoment g ^ 2 := by
  have hL := Real.log_pos hx
  have hc : Continuous fun t : ℝ => Real.cosh (t / 2) := by fun_prop
  have hρ : IntegrableOn (fun t : ℝ => Real.cosh (t / 2)) (Set.Icc (-Real.log x) (Real.log x)) :=
    hc.integrableOn_Icc
  have hS := (RH.Hammer.WeilCohnElkies.spectral_density_set hg hρ).2
  have hP := (RH.Hammer.WeilCohnElkies.photon_reads_pole hg (le_refl (Real.log x))).2
  unfold RH.Hammer.WeilCohnElkies.photonK at hP
  rw [hP] at hS
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact (mul_left_cancel₀ hpi hS).symm

/-- **The flip in position space**: `(1/π)∫ ĝ² flipKernel = ∫_{−log x}^{log x} (1/4)(1/cosh(t/2)) A_g(t) dt` on a level-`x` window. -/
theorem flip_pairing {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)
      = ∫ t in (-Real.log x)..(Real.log x), (1 / 4 * (1 / Real.cosh (t / 2))) * autocorr g t := by
  have hL := Real.log_pos hx
  have hρ : IntegrableOn (fun u : ℝ => 1 / 4 * (1 / Real.cosh (u / 2))) Set.univ :=
    (integrable_sech_half.const_mul (1 / 4)).integrableOn
  have hS := (RH.Hammer.WeilCohnElkies.spectral_density_set hg hρ).2
  simp_rw [← flipKernel_eq_density] at hS
  rw [hS, setIntegral_univ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← mul_assoc, one_div_mul_cancel hpi, one_mul,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  have : Real.log x < |t| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  rw [autocorr_eq_zero_of_abs hg this, mul_zero]

/-- **The flip decouples on photon-free windows.** On a photon-free level-`x` window, for any `c` and `B` with
`|(1/4)/cosh(t/2) − c cosh(t/2)| ≤ B` on `[−log x, log x]`, the flip pairing is at most `2 log x · B · ‖g‖²` in size: the pole term
reads `cosh(t/2)` (`photon_pairing`), so a photon-free window sees only the flip minus its best photon multiple. -/
theorem flip_decouple {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (c B : ℝ)
    (hB : ∀ t ∈ Set.Icc (-Real.log x) (Real.log x), |1 / 4 * (1 / Real.cosh (t / 2)) - c * Real.cosh (t / 2)| ≤ B) :
    |(1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)|
      ≤ 2 * Real.log x * B * ∫ w, g w ^ 2 := by
  obtain ⟨hAc, hAb⟩ := autocorr_cont_bdd hg
  have hL := Real.log_pos hx
  have hP := photon_pairing hx hg
  rw [hM] at hP
  have hc1 : Continuous fun t : ℝ => (1 / 4 * (1 / Real.cosh (t / 2))) * autocorr g t := by
    refine Continuous.mul ?_ hAc
    exact continuous_const.mul (continuous_const.div (by fun_prop) fun t => (Real.cosh_pos _).ne')
  have hc2 : Continuous fun t : ℝ => Real.cosh (t / 2) * autocorr g t := (by fun_prop : Continuous fun t : ℝ =>
    Real.cosh (t / 2)).mul hAc
  have hdiff : (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)
      = ∫ t in (-Real.log x)..(Real.log x),
          (1 / 4 * (1 / Real.cosh (t / 2)) - c * Real.cosh (t / 2)) * autocorr g t := by
    rw [flip_pairing hx hg]
    have : (fun t : ℝ => (1 / 4 * (1 / Real.cosh (t / 2)) - c * Real.cosh (t / 2)) * autocorr g t)
        = fun t => (1 / 4 * (1 / Real.cosh (t / 2))) * autocorr g t - c * (Real.cosh (t / 2) * autocorr g t) := by
      funext t; ring
    rw [this, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      ((hc2.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hP]
    ring
  rw [hdiff]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.log x) (b := Real.log x)
    (C := B * ∫ w, g w ^ 2)
    (f := fun t => (1 / 4 * (1 / Real.cosh (t / 2)) - c * Real.cosh (t / 2)) * autocorr g t) (fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB t ⟨ht.1.le, ht.2⟩) (hAb t) (abs_nonneg _)
        ((abs_nonneg _).trans (hB t ⟨ht.1.le, ht.2⟩)))
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < Real.log x - -Real.log x)] at hbd
  calc _ ≤ B * (∫ w, g w ^ 2) * (Real.log x - -Real.log x) := hbd
    _ = 2 * Real.log x * B * ∫ w, g w ^ 2 := by ring

/-- `cosh((log 3)/2)² = 4/3`. -/
theorem cosh_half_log_three_sq : Real.cosh (Real.log 3 / 2) ^ 2 = 4 / 3 := by
  have h2 := Real.cosh_two_mul (Real.log 3 / 2)
  rw [show 2 * (Real.log 3 / 2) = Real.log 3 by ring, Real.cosh_eq, Real.exp_log (by norm_num),
    Real.exp_neg, Real.exp_log (by norm_num)] at h2
  have hs := Real.cosh_sq (Real.log 3 / 2)
  nlinarith

/-- **The flip at level 3 is nearly invisible to photon-free windows**: `|flip pairing| ≤ (2 log 3/25) ‖g‖²` (about `0.088 ‖g‖²`),
with `c = 7/32`: on `[−log 3, log 3]`, `(1/4)/cosh(t/2)` is within `1/25` of `(7/32) cosh(t/2)`. -/
theorem flip_decouple_three {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    |(1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)|
      ≤ 2 * Real.log 3 * (1 / 25) * ∫ w, g w ^ 2 := by
  refine flip_decouple (by norm_num) hg hM (7 / 32) (1 / 25) fun t ht => ?_
  set C := Real.cosh (t / 2) with hCdef
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have hCle : C ≤ Real.cosh (Real.log 3 / 2) := by
    rw [hCdef, Real.cosh_le_cosh]
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 3)
    rw [abs_le] at *; rw [abs_of_pos (by linarith)]
    constructor <;> linarith [ht.1, ht.2]
  have hC2 : C ^ 2 ≤ 4 / 3 := by
    rw [← cosh_half_log_three_sq]; exact pow_le_pow_left₀ (by linarith) hCle 2
  have hCu : C ≤ 1155 / 1000 := by nlinarith
  have hCp : 0 < C := by linarith
  rw [abs_le]
  constructor
  · rw [show 1 / 4 * (1 / C) - 7 / 32 * C = (8 - 7 * C ^ 2) / (32 * C) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C - 1) (by linarith : (0:ℝ) ≤ 1155 / 1000 - C)]
  · rw [show 1 / 4 * (1 / C) - 7 / 32 * C = (8 - 7 * C ^ 2) / (32 * C) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith

/-! ## The bulk from the photon: a photon-free window pins the cosh-average of its jump costs -/

/-- **The photon-free jump identity**: on a photon-free level-`x` window,
`∫₀^{log x} cosh(u/2) (‖g‖² − A_g(u)) du = 2 sinh((log x)/2) ‖g‖²`. -/
theorem photonFree_jump_identity {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ u in (0:ℝ)..(Real.log x), Real.cosh (u / 2) * ((∫ w, g w ^ 2) - autocorr g u)
      = 2 * Real.sinh (Real.log x / 2) * ∫ w, g w ^ 2 := by
  obtain ⟨hAc, -⟩ := autocorr_cont_bdd hg
  set L := Real.log x
  set G := ∫ w, g w ^ 2
  have hP := photon_pairing hx hg
  rw [hM] at hP
  have hF : Continuous fun t : ℝ => Real.cosh (t / 2) * autocorr g t := (by fun_prop : Continuous fun t : ℝ =>
    Real.cosh (t / 2)).mul hAc
  have hneg : ∫ t in (-L)..0, Real.cosh (t / 2) * autocorr g t = ∫ t in (0:ℝ)..L, Real.cosh (t / 2) * autocorr g t := by
    have e := intervalIntegral.integral_comp_neg (a := 0) (b := L) (fun t => Real.cosh (t / 2) * autocorr g t)
    simp only [neg_zero, autocorr_neg hg, neg_div, Real.cosh_neg] at e
    exact e.symm
  have hhalf : ∫ t in (0:ℝ)..L, Real.cosh (t / 2) * autocorr g t = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _), hneg] at hP
    norm_num at hP; linarith
  have hcosh : ∫ u in (0:ℝ)..L, Real.cosh (u / 2) = 2 * Real.sinh (L / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => 2 * Real.sinh (u / 2)) (fun u _ => by
      have h := ((Real.hasDerivAt_sinh (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
      exact h.congr_deriv (by ring))
      ((by fun_prop : Continuous fun u : ℝ => Real.cosh (u / 2)).intervalIntegrable _ _)]
    simp
  have hsplit : (fun u : ℝ => Real.cosh (u / 2) * (G - autocorr g u))
      = fun u => G * Real.cosh (u / 2) - Real.cosh (u / 2) * autocorr g u := by funext u; ring
  rw [hsplit, intervalIntegral.integral_sub (((by fun_prop : Continuous fun u : ℝ => Real.cosh (u / 2)).const_mul G
    ).intervalIntegrable _ _) (hF.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hcosh, hhalf]
  ring

/-- **The photon bound on each near Lévy term**: on a photon-free level-`x` window,
`nearTerm (log x) g k ≥ (2e^{−(2k+½) log x}/cosh((log x)/2)) · 2 sinh((log x)/2) · ‖g‖²`. The weight `2e^{−(2k+½)u}` is at least
`(2e^{−(2k+½)L}/cosh(L/2)) cosh(u/2)` on `[0, L]`, and the cosh-average of the jump costs is fixed (`photonFree_jump_identity`). -/
theorem nearTerm_ge_photon {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (k : ℕ) :
    2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * Real.log x) / Real.cosh (Real.log x / 2)
        * (2 * Real.sinh (Real.log x / 2) * ∫ w, g w ^ 2) ≤ nearTerm (Real.log x) g k := by
  obtain ⟨hAc, -⟩ := autocorr_cont_bdd hg
  set L := Real.log x with hLdef
  have hL : 0 < L := Real.log_pos hx
  set b : ℝ := 2 * (k : ℝ) + 1 / 2
  have hbp : 0 < b := by positivity
  set G := ∫ w, g w ^ 2
  set lam := 2 * Real.exp (-b * L) / Real.cosh (L / 2)
  have hnear : nearTerm L g k = ∫ u in (0:ℝ)..L, 2 * Real.exp (-b * u) * (G - autocorr g u) := by
    rw [intervalIntegral.integral_of_le hL.le]; rfl
  rw [hnear, ← photonFree_jump_identity hx hg hM, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hL.le
    ((((by fun_prop : Continuous fun u : ℝ => Real.cosh (u / 2)).mul (continuous_const.sub hAc)).const_mul lam
      ).intervalIntegrable _ _)
    (((by fun_prop : Continuous fun u : ℝ => 2 * Real.exp (-b * u)).mul (continuous_const.sub hAc)).intervalIntegrable _ _)
    fun u hu => ?_
  have hp := sq_sub_autocorr_nonneg_vendored hg u
  have hch : Real.cosh (u / 2) ≤ Real.cosh (L / 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
  have hcp : 0 < Real.cosh (L / 2) := Real.cosh_pos _
  have hex : Real.exp (-b * L) ≤ Real.exp (-b * u) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have hw : lam * Real.cosh (u / 2) ≤ 2 * Real.exp (-b * u) := by
    simp only [lam]
    rw [div_mul_eq_mul_div, div_le_iff₀ hcp]
    have := Real.exp_pos (-b * L)
    nlinarith [mul_le_mul hex hch (Real.cosh_pos _).le (Real.exp_pos _).le]
  calc lam * (Real.cosh (u / 2) * (G - autocorr g u)) = (lam * Real.cosh (u / 2)) * (G - autocorr g u) := by ring
    _ ≤ 2 * Real.exp (-b * u) * (G - autocorr g u) := mul_le_mul_of_nonneg_right hw hp

/-- The archimedean Lévy density at `L`: `∑ₖ 2e^{−(2k+½)L} = 2e^{−L/2}/(1 − e^{−2L})`. -/
noncomputable def jumpDensity (L : ℝ) : ℝ := ∑' k : ℕ, 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L)

/-- `jumpDensity L = 2e^{−L/2}/(1 − e^{−2L})` for `L > 0`, as a convergent sum. -/
theorem hasSum_jumpDensity {L : ℝ} (hL : 0 < L) :
    HasSum (fun k : ℕ => 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L)) (2 * Real.exp (-L / 2) * (1 - Real.exp (-2 * L))⁻¹) := by
  have hr : Real.exp (-2 * L) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (2 * Real.exp (-L / 2))
  refine hg.congr_fun fun k => ?_
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring

/-- **The photon bound on the near energy**: on a photon-free level-`x` window,
`nearEnergy (log x) g ≥ 2 tanh((log x)/2) · jumpDensity (log x) · ‖g‖²`. -/
theorem nearEnergy_ge_photon {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    2 * Real.sinh (Real.log x / 2) / Real.cosh (Real.log x / 2) * jumpDensity (Real.log x) * (∫ w, g w ^ 2)
      ≤ nearEnergy (Real.log x) g := by
  have hL := Real.log_pos hx
  have hJ := hasSum_jumpDensity hL
  set c := 2 * Real.sinh (Real.log x / 2) * (∫ w, g w ^ 2) / Real.cosh (Real.log x / 2)
  have hlow : HasSum (fun k : ℕ => 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * Real.log x) / Real.cosh (Real.log x / 2)
      * (2 * Real.sinh (Real.log x / 2) * ∫ w, g w ^ 2)) (c * (2 * Real.exp (-Real.log x / 2) * (1 - Real.exp (-2 * Real.log x))⁻¹)) := by
    refine (hJ.mul_left c).congr_fun fun k => ?_
    simp only [c]; ring
  unfold nearEnergy jumpDensity
  rw [hJ.tsum_eq]
  calc _ = c * (2 * Real.exp (-Real.log x / 2) * (1 - Real.exp (-2 * Real.log x))⁻¹) := by simp only [c]; ring
    _ = ∑' k : ℕ, 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * Real.log x) / Real.cosh (Real.log x / 2)
          * (2 * Real.sinh (Real.log x / 2) * ∫ w, g w ^ 2) := hlow.tsum_eq.symm
    _ ≤ _ := hlow.summable.tsum_le_tsum (fun k => nearTerm_ge_photon hx hg hM k) (summable_nearTerm hx hg)

/-- **The photon-free mass at rung 2**: `k(0) − (log 2)/√2 + farMass (log 3) + 2 tanh((log 3)/2) · jumpDensity (log 3)`. -/
noncomputable def photonFreeMass2 : ℝ :=
  archKernel 0 - Real.log 2 / Real.sqrt 2 + farMass (Real.log 3)
    + 2 * Real.sinh (Real.log 3 / 2) / Real.cosh (Real.log 3 / 2) * jumpDensity (Real.log 3)

/-- **Rung 2 on photon-free windows, bulk from the photon**: `weilForm 2 g ≥ photonFreeMass2 · ‖g‖²` on every photon-free
level-`3` window. -/
theorem weilForm_two_ge_photonFree {g : ℝ → ℝ} (hg : IsWindow (((2 : ℕ) : ℝ) + 1) g) (hM : poleMoment g = 0) :
    photonFreeMass2 * (∫ w, g w ^ 2) ≤ weilForm ((2 : ℕ) : ℝ) g := by
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hg3 : IsWindow 3 g := by rw [← h3]; exact hg
  rw [weilForm_rung_mass le_rfl hg]
  have hN := nearEnergy_ge_photon (x := 3) (by norm_num) hg3 hM
  have hlog : Real.log 3 / 2 ≤ Real.log 2 := by
    have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this; push_cast at this; linarith
  have hA := autocorr_le_half (x := 3) (by norm_num) hg3 hlog
  have hC : combEnergy ((2 : ℕ) : ℝ) g
      = 2 * (Real.log 2 / Real.sqrt 2) * ((∫ w, g w ^ 2) - autocorr g (Real.log 2)) := by
    unfold combEnergy
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  have hMm : combMass ((2 : ℕ) : ℝ) = Real.log 2 / Real.sqrt 2 := by
    unfold combMass
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  have hc0 : 0 ≤ Real.log 2 / Real.sqrt 2 := div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
  unfold rungMass photonFreeMass2
  rw [hC, hMm, hM, h3]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ 2 * (Real.log 2 / Real.sqrt 2))]

/-- `farMass ((log 3)/2) ≤ 6 · 3^{−1/4} < 4616/1000`. -/
theorem farMass_half_log_three_lt : farMass (Real.log 3 / 2) < 4616 / 1000 := by
  set L := Real.log 3 / 2 with hLdef
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : 0 < L := by linarith
  have hr : Real.exp (-2 * L) = 1 / 3 := by
    rw [show -2 * L = -Real.log 3 by rw [hLdef]; ring, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  set y := Real.exp (L / 2) with hydef
  have hy0 : 0 < y := Real.exp_pos _
  have hy4 : y ^ 4 = 3 := by
    rw [show y ^ 4 = Real.exp (L / 2 + L / 2 + (L / 2 + L / 2)) by
      simp only [Real.exp_add]; rw [hydef]; ring]
    rw [show L / 2 + L / 2 + (L / 2 + L / 2) = Real.log 3 by rw [hLdef]; ring, Real.exp_log (by norm_num)]
  have hy : 13 / 10 < y := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ hy0.le h 4
    norm_num at this; linarith
  have hh : Real.exp (-L / 2) = 1 / y := by rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg, one_div]
  have hgeo : Summable (fun k : ℕ => 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [hr]; norm_num)).mul_left _
  have hle : farMass L ≤ ∑' k : ℕ, 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k :=
    (summable_farTerm hL).tsum_le_tsum (farTerm_le_geom L) hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by rw [hr]; norm_num), hr, hh] at hle
  have : 4 * (1 / y) * (1 - 1 / 3)⁻¹ < 4616 / 1000 := by
    rw [show 4 * (1 / y) * (1 - 1 / 3 : ℝ)⁻¹ = 6 / y by field_simp; norm_num, div_lt_iff₀ hy0]
    linarith
  linarith

/-- **The surface does not close rung 2 by itself**: `surfaceMass2 < −24/5 − 97/200 + 4616/1000 < 0`. The rest of the gap must
come from the jumps that stay inside the window. -/
theorem surfaceMass2_neg : surfaceMass2 < 0 := by
  unfold surfaceMass2
  have h1 := archKernel_zero_lt
  have h2 : 97 / 100 < 2 * combMass ((2 : ℕ) : ℝ) := two_combMass_two_gt
  have hM : combMass ((2 : ℕ) : ℝ) = Real.log 2 / Real.sqrt 2 := by
    unfold combMass
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  rw [hM] at h2
  have h4 := farMass_half_log_three_lt
  linarith

/-- **The photon bound does not close rung 2 by itself**: `photonFreeMass2 < −24/5 − 97/200 + 2602/1000 + 9/(4 · 173/100) < 0`
(here `2 tanh((log 3)/2) = 1` and `jumpDensity (log 3) = 9/(4√3)`). The rest of the gap must come from finer structure of
`A_g` than its cosh-average and its pointwise bounds. -/
theorem photonFreeMass2_neg : photonFreeMass2 < 0 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set y := Real.exp (Real.log 3 / 2) with hydef
  have hy0 : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 = 3 := by
    rw [sq, hydef, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  have hy : 173 / 100 < y := by nlinarith
  have hsinh : Real.sinh (Real.log 3 / 2) = (y - 1 / y) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hydef, one_div]
  have hcosh : Real.cosh (Real.log 3 / 2) = (y + 1 / y) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, hydef, one_div]
  have htanh : 2 * Real.sinh (Real.log 3 / 2) / Real.cosh (Real.log 3 / 2) = 1 := by
    rw [hsinh, hcosh, div_eq_one_iff_eq (by positivity)]
    field_simp; nlinarith
  have hJ : jumpDensity (Real.log 3) = 9 / (4 * y) := by
    unfold jumpDensity
    rw [(hasSum_jumpDensity hl3).tsum_eq]
    have h1 : Real.exp (-Real.log 3 / 2) = 1 / y := by
      rw [show -Real.log 3 / 2 = -(Real.log 3 / 2) by ring, Real.exp_neg, hydef, one_div]
    have h2 : Real.exp (-2 * Real.log 3) = 1 / 9 := by
      rw [show -2 * Real.log 3 = -(Real.log 3 + Real.log 3) by ring, Real.exp_neg, Real.exp_add,
        Real.exp_log (by norm_num)]; norm_num
    rw [h1, h2]; field_simp; norm_num
  have hJlt : jumpDensity (Real.log 3) < 9 / (4 * (173 / 100)) := by
    rw [hJ]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have h1 := archKernel_zero_lt
  have h2 : 97 / 100 < 2 * combMass ((2 : ℕ) : ℝ) := two_combMass_two_gt
  have hM : combMass ((2 : ℕ) : ℝ) = Real.log 2 / Real.sqrt 2 := by
    unfold combMass
    rw [Nat.floor_natCast, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast; ring
  rw [hM] at h2
  have h4 := farMass_log_three_lt
  unfold photonFreeMass2
  rw [htanh, one_mul]
  norm_num at hJlt
  linarith

end RH.ZQSwitch.MagicMap
