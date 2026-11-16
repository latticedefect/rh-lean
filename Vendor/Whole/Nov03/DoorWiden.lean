-- VENDORED from intake/raw/plans_2026-11-03/door_widen/DoorWiden.lean@e3e53fa6 (whole file, sealed as it is; source sha256 2efa468fb7e81ff5b024452a04e9525aa0b6edde98c15f1885326aa686f68948): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Thesis_CC_deriv_contDiff
import Definitions.Def_RH_WeilCS
import Definitions.Def_RH_CascadeBridge
import Vendor.Nov01.BanachWiden

/-!
# Door `widen_core` (2026-11-03): what the brute-force attempts proved
Intake (not built with `lake`; checked with lean-lsp only). Log: `ATTEMPTS.md`; reading: `NOTES.md`.

**No proof of `widen_core` and no hypothesis-free `RiemannHypothesis` is here.** Every statement below is a
true, proved structural fact about the step; none of them is a reduction of its content. Namespace
`RH.Plans.DoorWiden`.

* Part A: the comb is *frozen* beyond the window's level (`weilForm_eq_of_level`): the form `W_x` on level-`y`
  windows does not depend on `x ≥ y`. So the widening step compares ONE fixed form on a growing family of
  supports; the integers and the primes play no role in the *statement* of the step.
* Part B: the prime weight `λ`. `weilFormL λ x g = R(g) − 2 λ C_x(g)` is affine in `λ`, so the set of weights
  for which photon-free positivity holds at level `x` is an interval, and these intervals are nested. The true
  weight `λ = 1` has to stay inside all of them.
* Part D: the margin induction `rh_of_margin_induction` (a named shape, not a reduction).
* Part E: `H = 1/4 - d²/dw²` maps windows of level `x` to pole-free windows of level `x` (`isWindow_Hop`,
  `poleMoment_Hop`), so `PFLevel x` implies `0 <= W_x (H f)` for every window `f`. The converse (every pole-free window is
  an `H`-image, by the explicit Green's function) is NOT finished: only its support / primitive lemmas are here.
* Part F: the Banach route with Brandt / Hecke cascade levels: `widen_core_of_brandt_banach`, `rh_of_brandt_banach`
  (positivity of the approximants costs nothing given photon compatibility, by `HodgeHyp`), and
  `brandt_banach_hyps_of_widen_core` / `banach_hyps_of_widen_core` (with an unconstrained `U` the hypotheses are
  equivalent to `widen_core`).
* Part C: the ground-state (Doob) representation of a finite `Z`-form: the shape "second eigenvalue ≥ 0" becomes
  "Poincaré inequality of the ground-state Markov chain with constant `|λ₀|`".
-/

open MeasureTheory

namespace RH.Plans.DoorWiden

open RH.Thesis

/-! ## Part A. The comb is frozen beyond the level of the window -/

section PartA

/-- A window of level `y` has no autocorrelation at lags beyond `log y`. -/
theorem autocorr_eq_zero_of_gt {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) {t : ℝ} (ht : Real.log y < t) :
    autocorr g t = 0 := by
  unfold autocorr
  have h : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h1 : Real.log y / 2 < |w|
    · simp [hg.support w h1]
    · have h2 : |w| ≤ Real.log y / 2 := not_lt.mp h1
      have h3 : Real.log y / 2 < |w + t| := by
        rcases abs_le.mp h2 with ⟨a, b⟩
        rw [abs_of_pos (by linarith)]
        linarith
      simp [hg.support _ h3]
  rw [h]
  simp

/-- **The comb is frozen.** For a window `g` of level `y > 1` and any `x ≥ y`, `W_x(g) = W_y(g)`: the prime-power
terms with `n > y` see no autocorrelation of `g`. (`weilForm_succ_eq` is the case `x = n + 1`, `y = n + 1` plus the
endpoint; here the level of `g` is used, so no endpoint lemma is needed except at `n = y`.) -/
theorem weilForm_eq_of_level {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilForm x g = weilForm y g := by
  unfold weilForm
  congr 1
  congr 1
  unfold primeComb
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    apply Finset.Icc_subset_Icc le_rfl
    exact Nat.floor_le_floor hyx
  symm
  apply Finset.sum_subset hsub
  intro n hn hn'
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hlt : ⌊y⌋₊ < n := by
    by_contra hcon
    exact hn' (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp hcon⟩)
  have hyn : y < (n : ℝ) := by
    have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith
  have hlog : Real.log y < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hyn
  rw [autocorr_eq_zero_of_gt hg hlog]
  simp

/-- A window of level `x` is a window of every larger level. -/
theorem isWindow_mono' {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g where
  smooth := hg.smooth
  even := hg.even
  support := fun w hw => hg.support w (lt_of_le_of_lt
    (by have := Real.log_le_log (by linarith) hxy; linarith) hw)

/-- Photon-free positivity at level `y` is the statement that ONE form (`W_x` for any `x ≥ y`) is nonnegative on
pole-free level-`y` windows. -/
theorem pfLevel_iff_all_cuts {y : ℝ} (hy : 1 < y) :
    RH.Thesis.Transfer.PFLevel y ↔
      ∀ x : ℝ, y ≤ x → ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  constructor
  · intro h x hx g hg hM
    rw [weilForm_eq_of_level hy hx hg]
    exact h g hg hM
  · intro h g hg hM
    exact h y le_rfl g hg hM

end PartA


/-! ## Part B. The prime weight `λ`: positivity sets are nested intervals -/

section PartB

/-- `R(g) = 2M₀² + (1/π)∫ĝ²k`: the form without its prime comb. -/
noncomputable def noComb (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)

/-- The Weil form with the prime comb multiplied by a weight `λ`: `λ = 1` is `weilForm`. -/
noncomputable def weilFormL (lam x : ℝ) (g : ℝ → ℝ) : ℝ := noComb g - 2 * lam * primeComb x g

theorem weilFormL_one (x : ℝ) (g : ℝ → ℝ) : weilFormL 1 x g = weilForm x g := by
  unfold weilFormL noComb weilForm
  ring

/-- Photon-free positivity at level `x` with the prime weight `λ`. -/
def PFL (lam x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilFormL lam x g

theorem pfL_one_iff (x : ℝ) : PFL 1 x ↔ RH.Thesis.Transfer.PFLevel x := by
  unfold PFL RH.Thesis.Transfer.PFLevel
  simp only [weilFormL_one]

/-- The weighted form is frozen beyond the level, exactly as in Part A. -/
theorem weilFormL_eq_of_level (lam : ℝ) {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormL lam x g = weilFormL lam y g := by
  have h := weilForm_eq_of_level hy hyx hg
  have h1 : primeComb x g = primeComb y g := by
    unfold weilForm at h
    linarith
  unfold weilFormL
  rw [h1]

/-- **The weights admitting photon-free positivity at a level form an interval.** The form is affine in `λ`. -/
theorem pfL_between {a b c x : ℝ} (ha : PFL a x) (hb : PFL b x) (hac : a ≤ c) (hcb : c ≤ b) : PFL c x := by
  intro g hg hM
  have h1 := ha g hg hM
  have h2 := hb g hg hM
  unfold weilFormL at *
  rcases eq_or_lt_of_le (le_trans hac hcb) with hab | hab
  · have : c = a := le_antisymm (by linarith) hac
    rw [this]; exact h1
  · have key : (b - a) * (noComb g - 2 * c * primeComb x g)
        = (b - c) * (noComb g - 2 * a * primeComb x g) + (c - a) * (noComb g - 2 * b * primeComb x g) := by ring
    have h3 : 0 ≤ (b - a) * (noComb g - 2 * c * primeComb x g) := by
      rw [key]
      have := mul_nonneg (sub_nonneg.mpr hcb) h1
      have := mul_nonneg (sub_nonneg.mpr hac) h2
      linarith
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg
    linarith

/-- The intervals are nested: positivity at a larger level gives positivity at a smaller one, for every weight. -/
theorem pfL_mono (lam : ℝ) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (h : PFL lam y) : PFL lam x := by
  intro g hg hM
  rw [← weilFormL_eq_of_level lam hx hxy hg]
  exact h g (isWindow_mono' hx hxy hg) hM

end PartB


/-! ## Part C. The ground-state (Doob) representation of a finite `Z`-form -/

section PartC

open Matrix

/-- **Ground-state representation.** If `A` is symmetric and `φ` is an eigenvector (`A φ = λ φ`), then for
`v = φ · h`: `vᵀ A v = λ Σ v² − ½ Σᵢⱼ Aᵢⱼ φᵢ φⱼ (hᵢ − hⱼ)²`. Pure algebra; no sign hypothesis. -/
theorem groundState_repr {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A) (φ : Fin N → ℝ) (lam : ℝ)
    (hφ : A *ᵥ φ = lam • φ) (h : Fin N → ℝ) :
    (fun i => φ i * h i) ⬝ᵥ (A *ᵥ (fun i => φ i * h i))
      = lam * ∑ i, (φ i * h i) ^ 2 - (1 / 2) * ∑ i, ∑ j, A i j * φ i * φ j * (h i - h j) ^ 2 := by
  have hrow : ∀ i, ∑ j, A i j * φ j = lam * φ i := by
    intro i
    have := congrFun hφ i
    simpa [Matrix.mulVec, dotProduct] using this
  have hsymm : ∀ i j, A j i = A i j := by
    intro i j
    have := congrFun (congrFun hA i) j
    simpa using this
  have e1 : ∑ i, ∑ j, A i j * φ i * φ j * (h i) ^ 2 = lam * ∑ i, (φ i * h i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, A i j * φ i * φ j * (h i) ^ 2 = (φ i * (h i) ^ 2) * ∑ j, A i j * φ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, hrow i]
    ring
  have e2 : ∑ i, ∑ j, A i j * φ i * φ j * (h j) ^ 2 = lam * ∑ i, (φ i * h i) ^ 2 := by
    rw [Finset.sum_comm]
    rw [← e1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm i j]
    ring
  have e3 : (fun i => φ i * h i) ⬝ᵥ (A *ᵥ (fun i => φ i * h i)) = ∑ i, ∑ j, A i j * φ i * φ j * (h i * h j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e4 : ∑ i, ∑ j, A i j * φ i * φ j * (h i - h j) ^ 2
      = ∑ i, ∑ j, A i j * φ i * φ j * (h i) ^ 2 + ∑ i, ∑ j, A i j * φ i * φ j * (h j) ^ 2
        - 2 * ∑ i, ∑ j, A i j * φ i * φ j * (h i * h j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e3, e4, e1, e2]
  ring

/-- For a `Z`-matrix (nonpositive off-diagonal) the correction is a Dirichlet energy: `vᵀAv ≥ λ Σ v²`. -/
theorem groundState_ge {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A)
    (hZ : ∀ i j, i ≠ j → A i j ≤ 0) (φ : Fin N → ℝ) (hφpos : ∀ i, 0 < φ i) (lam : ℝ)
    (hφ : A *ᵥ φ = lam • φ) (h : Fin N → ℝ) :
    lam * ∑ i, (φ i * h i) ^ 2 ≤ (fun i => φ i * h i) ⬝ᵥ (A *ᵥ (fun i => φ i * h i)) := by
  rw [groundState_repr A hA φ lam hφ h]
  have : ∑ i, ∑ j, A i j * φ i * φ j * (h i - h j) ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : A i j * φ i * φ j ≤ 0 := by
        have := mul_nonneg (hφpos i).le (hφpos j).le
        nlinarith [hZ i j hij]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
  linarith

end PartC


/-! ## Part D. The one non-circular shape found: induction with a quantitative margin -/

section PartD

/-- Photon-free positivity at level `x` with an explicit `L²` margin `m`:
`m ∫ g² ≤ W_x(g)` on pole-free level-`x` windows. `QPF 0 x` is `PFLevel x`. -/
def QPF (m x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → m * (∫ w, g w ^ 2) ≤ weilForm x g

theorem pfLevel_of_qpf {m x : ℝ} (hm : 0 ≤ m) (h : QPF m x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  have h1 : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun w => sq_nonneg _
  exact le_trans (mul_nonneg hm h1) (h g hg hM)

/-- **RH from a margin induction.** If for some nonnegative sequence `m` (any sequence, however fast it decays)
`QPF (m 2) 2` holds and `QPF (m n) n → QPF (m (n+1)) (n+1)` for every `n ≥ 2`, then `RiemannHypothesis`.
This is NOT a reduction of `widen_core`: under RH the hypotheses hold with `m` = the true margin (the infimum of
`W_n(g)/∫g²`), so they are true exactly when RH is (given the base margin). What it changes is the proof
obligation: the induction hypothesis may carry a decay law for the margin instead of a sign. The data say the
margin is `≈ x^6.3 e^{-12.9 x}` (`parity_gap`), and a sign-only hypothesis (`PFLevel n`) cannot control a quantity
that small; a step `hstep` is a multiplicative-stability statement `μ(n+1) ≥ ρ μ(n)`-type for the true margin. -/
theorem rh_of_margin_induction (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (hbase : QPF (m 2) 2)
    (hstep : ∀ n : ℕ, 2 ≤ n → QPF (m n) (n : ℝ) → QPF (m (n + 1)) ((n : ℝ) + 1)) :
    _root_.RiemannHypothesis := by
  have hall : ∀ n : ℕ, 2 ≤ n → QPF (m n) (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using hbase
    | succ n hn ih => simpa using hstep n hn ih
  refine RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ g hg hM => ?_
  rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg]
  have h := hall (n + 1) (by omega)
  have h' : QPF (m (n + 1)) ((n : ℝ) + 1) := by simpa using h
  exact pfLevel_of_qpf (hm _) h' g hg hM

end PartD


/-! ## Part E. The photon is removed by `H = 1/4 - d²/dw²`: pole-free windows are `H`-images of windows -/

section PartE

/-- `H g = g/4 - g''`: the operator whose zero-energy leg is `e^{-w/2}` (the pole moment's weight). -/
noncomputable def Hop (g : ℝ → ℝ) : ℝ → ℝ := fun w => g w / 4 - deriv (deriv g) w

theorem hasCompactSupport_of_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  by_contra hcon
  rw [not_lt] at hcon
  exact hw (Set.mem_Icc.mpr (abs_le.mp hcon))

theorem hasDerivAt_deriv_of_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (w : ℝ) :
    HasDerivAt g (deriv g w) w :=
  (hg.differentiable (by simp)).differentiableAt.hasDerivAt

theorem deriv_even_odd {g : ℝ → ℝ} (he : ∀ w, g (-w) = g w) (w : ℝ) :
    deriv g (-w) = - deriv g w := by
  have h1 : (fun w => g (-w)) = g := funext he
  have h2 := congrArg (fun F => deriv F w) h1
  simp only [deriv_comp_neg] at h2
  linarith

theorem deriv_odd_even {g : ℝ → ℝ} (ho : ∀ w, g (-w) = - g w) (w : ℝ) :
    deriv g (-w) = deriv g w := by
  have h1 : (fun w => g (-w)) = fun w => - g w := funext ho
  have h2 := congrArg (fun F => deriv F w) h1
  have h3 : deriv (fun w => -g w) w = - deriv g w := by simp
  simp only [deriv_comp_neg] at h2
  rw [h3] at h2
  linarith

theorem isWindow_Hop {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (Hop g) where
  smooth := by
    have h1 := RH.Thesis.CC.deriv_contDiff hg.smooth
    have h2 := RH.Thesis.CC.deriv_contDiff h1
    exact (hg.smooth.div_const 4).sub h2
  even := by
    intro w
    have h1 : ∀ w, deriv g (-w) = - deriv g w := deriv_even_odd hg.even
    have h2 : deriv (deriv g) (-w) = deriv (deriv g) w := deriv_odd_even h1 w
    simp only [Hop, hg.even, h2]
  support := by
    intro w hw
    have hU : IsOpen {w : ℝ | Real.log x / 2 < |w|} := isOpen_lt continuous_const continuous_abs
    have hg0 : ∀ᶠ v in nhds w, g v = 0 := by
      filter_upwards [hU.mem_nhds hw] with v hv using hg.support v hv
    have hd1 : ∀ᶠ v in nhds w, deriv g v = 0 := by
      filter_upwards [hU.eventually_mem hw] with v hv
      have : ∀ᶠ u in nhds v, g u = 0 := by
        filter_upwards [hU.mem_nhds hv] with u hu using hg.support u hu
      rw [Filter.EventuallyEq.deriv_eq this]
      simp
    have hd2 : deriv (deriv g) w = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hd1]
      simp
    simp only [Hop, hg.support w hw, hd2]
    norm_num

/-- Integration by parts against the pole weight: `∫ G' e^{-w/2} = ½ ∫ G e^{-w/2}` for smooth compactly supported `G`. -/
theorem ibp_pole {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) :
    ∫ w, deriv G w * Real.exp (-w / 2) = (1 / 2) * ∫ w, G w * Real.exp (-w / 2) := by
  have hGd : ∀ w, HasDerivAt G (deriv G w) w := hasDerivAt_deriv_of_smooth hG
  have hE : ∀ w, HasDerivAt (fun w : ℝ => Real.exp (-w / 2)) (-(1 / 2) * Real.exp (-w / 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => -w / 2) (-(1 / 2)) w := by
      exact ((hasDerivAt_neg w).div_const 2).congr_deriv (by norm_num)
    simpa [mul_comm] using h1.exp
  have hcd : HasCompactSupport (deriv G) := hc.deriv
  have hGc : Continuous G := hG.continuous
  have hdc : Continuous (deriv G) := (RH.Thesis.CC.deriv_contDiff hG).continuous
  have hEc : Continuous (fun w : ℝ => Real.exp (-w / 2)) := by fun_prop
  have key := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun w : ℝ => Real.exp (-w / 2)) (v := G) (u' := fun w => -(1 / 2) * Real.exp (-w / 2)) (v' := deriv G)
    (fun x _ => hE x) (fun x _ => hGd x) ?_ ?_ ?_
  · have e1 : ∫ w, deriv G w * Real.exp (-w / 2) = ∫ w, Real.exp (-w / 2) * deriv G w := by
      congr 1; funext w; ring
    have e2 : ∫ w, -(1 / 2) * Real.exp (-w / 2) * G w = -(1 / 2) * ∫ w, G w * Real.exp (-w / 2) := by
      rw [← integral_const_mul]; congr 1; funext w; ring
    rw [e1]
    rw [key, e2]
    ring
  · exact (hEc.mul hdc).integrable_of_hasCompactSupport hcd.mul_left
  · exact ((continuous_const.mul hEc).mul hGc).integrable_of_hasCompactSupport hc.mul_left
  · exact (hEc.mul hGc).integrable_of_hasCompactSupport hc.mul_left

/-- **`H` maps windows to pole-free windows.** -/
theorem poleMoment_Hop {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : poleMoment (Hop g) = 0 := by
  have hc : HasCompactSupport g := hasCompactSupport_of_window hg
  have h1 := RH.Thesis.CC.deriv_contDiff hg.smooth
  have hc1 : HasCompactSupport (deriv g) := hc.deriv
  have a1 := ibp_pole hg.smooth hc
  have a2 := ibp_pole h1 hc1
  have hEc : Continuous (fun w : ℝ => Real.exp (-w / 2)) := by fun_prop
  have hi : MeasureTheory.Integrable (fun w => g w * Real.exp (-w / 2)) :=
    (hg.smooth.continuous.mul hEc).integrable_of_hasCompactSupport hc.mul_right
  have hdd : Continuous (deriv (deriv g)) := (RH.Thesis.CC.deriv_contDiff h1).continuous
  have hi2 : MeasureTheory.Integrable (fun w => deriv (deriv g) w * Real.exp (-w / 2)) :=
    (hdd.mul hEc).integrable_of_hasCompactSupport (hc1.deriv.mul_right)
  unfold poleMoment Hop
  have : (fun w => (g w / 4 - deriv (deriv g) w) * Real.exp (-w / 2))
      = fun w => (1 / 4) * (g w * Real.exp (-w / 2)) - deriv (deriv g) w * Real.exp (-w / 2) := by
    funext w; ring
  rw [this, integral_sub (hi.const_mul _) hi2, integral_const_mul, a2, a1]
  ring

/-- **Necessary half of the constraint-free form.** `PFLevel x` gives `0 ≤ W_x (H f)` for EVERY window `f` of level `x`:
the photon constraint is absorbed into the operator `H = 1/4 - d²/dw²` (symbol `τ² + 1/4`, i.e. the factor `s(s-1)` of `ξ`). -/
theorem weilForm_Hop_nonneg_of_pfLevel {x : ℝ} (h : RH.Thesis.Transfer.PFLevel x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    0 ≤ weilForm x (Hop f) :=
  h (Hop f) (isWindow_Hop hf) (poleMoment_Hop hf)

/-! ### Surjectivity: every pole-free window is `H` of a window (explicit Green's function) -/

section Surj

/-- A window vanishes on `|w| ≥ log x / 2` (continuity at the edge). -/
theorem window_zero_of_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {w : ℝ}
    (hw : Real.log x / 2 ≤ |w|) : g w = 0 := by
  rcases lt_or_eq_of_le hw with h | h
  · exact hg.support w h
  · -- |w| = L: approach from outside
    have hL : 0 < Real.log x / 2 := by have := Real.log_pos hx; linarith
    have hc : Continuous g := hg.smooth.continuous
    rcases abs_cases w with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · -- w = L ≥ 0 : approach from the right
      have hw' : w = Real.log x / 2 := by rw [hw1] at h; exact h.symm
      subst hw'
      have ht : Filter.Tendsto g (nhdsWithin (Real.log x / 2) (Set.Ioi (Real.log x / 2))) (nhds (g (Real.log x / 2))) :=
        (hc.tendsto _).mono_left nhdsWithin_le_nhds
      have h0 : Filter.Tendsto g (nhdsWithin (Real.log x / 2) (Set.Ioi (Real.log x / 2))) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        have : Real.log x / 2 < |v| := by
          rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hv])]; exact hv
        exact (hg.support v this).symm
      exact tendsto_nhds_unique ht h0
    · have hw' : w = -(Real.log x / 2) := by rw [hw1] at h; linarith
      subst hw'
      have ht : Filter.Tendsto g (nhdsWithin (-(Real.log x / 2)) (Set.Iio (-(Real.log x / 2)))) (nhds (g (-(Real.log x / 2)))) :=
        (hc.tendsto _).mono_left nhdsWithin_le_nhds
      have h0 : Filter.Tendsto g (nhdsWithin (-(Real.log x / 2)) (Set.Iio (-(Real.log x / 2)))) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        have : Real.log x / 2 < |v| := by
          have := Set.mem_Iio.mp hv
          rw [abs_of_neg (by linarith)]; linarith
        exact (hg.support v this).symm
      exact tendsto_nhds_unique ht h0

/-- Primitive from the base point `a`. -/
noncomputable def prim (φ : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ s in a..w, φ s

theorem prim_hasDerivAt {φ : ℝ → ℝ} (hφ : Continuous φ) (a w : ℝ) : HasDerivAt (prim φ a) (φ w) w :=
  (hφ.integral_hasStrictDerivAt a w).hasDerivAt

theorem prim_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (prim φ a) := by
  have hd : deriv (prim φ a) = φ := funext fun w => (prim_hasDerivAt hφ.continuous a w).deriv
  have : ContDiff ℝ (⊤ : ℕ∞) (prim φ a) ↔ _ := contDiff_infty_iff_deriv
  rw [this]
  exact ⟨fun w => (prim_hasDerivAt hφ.continuous a w).differentiableAt, by rw [hd]; exact hφ⟩

theorem prim_zero_left {φ : ℝ → ℝ} {L a w : ℝ} (hz : ∀ s, L ≤ |s| → φ s = 0) (ha : a ≤ -L) (hw : w ≤ -L) :
    prim φ a w = 0 := by
  unfold prim
  have : ∫ s in a..w, φ s = ∫ s in a..w, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ≤ -L := by
      rcases Set.mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hz s (by have := neg_le_abs s; linarith)
  rw [this]; simp

theorem prim_right {φ : ℝ → ℝ} {L a w : ℝ} (hz : ∀ s, L ≤ |s| → φ s = 0) (ha : a ≤ -L) (hL : 0 ≤ L)
    (hw : L ≤ w) : prim φ a w = ∫ s, φ s := by
  unfold prim
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  simp only [Set.mem_Ioc, not_and, not_le] at hs
  apply hz
  by_cases h : a < s
  · have := hs h
    rw [abs_of_pos (by linarith)]; linarith
  · have h' : s ≤ a := not_lt.mp h
    have := neg_le_abs s
    linarith

end Surj



end PartE


/-! ## Part F. The Banach route with Brandt / Hecke levels (Tom: "modular polynomials with the banach") -/

section PartF

open RH.WeilCS

/-- The exact content of the sealed Banach hypotheses (`widen_core_of_banach_approx_vendored`) is no more than the
conclusion: if `widen_core` holds, the constant family `Q n k = weilForm n` satisfies both. So the hypotheses
`hpos`, `hbanach` are satisfiable exactly when `widen_core` is; only an approximant built WITHOUT knowing `W_n >= 0` has
content. -/
theorem banach_hyps_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    ∃ Q : ℕ → ℕ → (ℝ → ℝ) → ℝ,
      (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
        ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → ∀ k, 0 ≤ Q n k g) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
          ∀ k, |Q n (k + 1) g - weilForm (n : ℝ) g| ≤ κ * |Q n k g - weilForm (n : ℝ) g|) := by
  refine ⟨fun n _ g => weilForm (n : ℝ) g, ?_, ?_⟩
  · intro n hn hPF g hg hM k
    exact hcore n hn hPF g hg hM
  · intro n hn g hg hM
    exact ⟨0, le_rfl, by norm_num, fun k => by simp⟩

/-- **Brandt approximants with the positivity discharged.** Let `L k` be a sequence of cascade levels (finite natural Hodge
models: photon `H`, `HodgeHyp`, Hecke operators; these are what Brandt matrices at the supersingular level `q_k` supply)
and `U n k g ∈ (L k).V` a vector attached to a window. Put `Q n k g = -B_k(U n k g, U n k g)`. If `U n k g` is
`B_k`-orthogonal to the photon whenever `g` is pole-free (photon compatibility), then `Q n k g ≥ 0` is automatic from the
Hodge hypothesis: `hpos` of the Banach route costs nothing. What is left is (i) the maps `U` and (ii) the contraction in `k`. -/
theorem widen_core_of_brandt_banach
    (L : ℕ → RH.CascadeBridge.CascadeLevel) (U : ∀ n k : ℕ, (ℝ → ℝ) → (L k).V)
    (horth : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∀ k, (L k).B (U n k g) (L k).H = 0)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(-(L (k + 1)).B (U n (k + 1) g) (U n (k + 1) g)) - weilForm (n : ℝ) g|
          ≤ κ * |(-(L k).B (U n k g) (U n k g)) - weilForm (n : ℝ) g|) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  refine RH.Thesis.BanachWiden.widen_core_of_banach_approx_vendored
    (fun n k g => -(L k).B (U n k g) (U n k g)) ?_ hbanach
  intro n hn _ g hg hM k
  have := (L k).hodge (U n k g) (horth n hn g hg hM k)
  show 0 ≤ -(L k).B (U n k g) (U n k g)
  linarith

/-- Mathlib's `RiemannHypothesis` from a Brandt-level Banach approximation (hypotheses `horth`, `hbanach` only). -/
theorem rh_of_brandt_banach
    (L : ℕ → RH.CascadeBridge.CascadeLevel) (U : ∀ n k : ℕ, (ℝ → ℝ) → (L k).V)
    (horth : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∀ k, (L k).B (U n k g) (L k).H = 0)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(-(L (k + 1)).B (U n (k + 1) g) (U n (k + 1) g)) - weilForm (n : ℝ) g|
          ≤ κ * |(-(L k).B (U n k g) (U n k g)) - weilForm (n : ℝ) g|) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core_vendored (widen_core_of_brandt_banach L U horth hbanach)

/-- The trivial cascade level `ℝ² ` with form `a c - b d`, photon `(1, 0)`, no Hecke operators. -/
noncomputable def trivLevel : RH.CascadeBridge.CascadeLevel where
  V := ℝ × ℝ
  B := LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - u.2 * v.2)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  H := (1, 0)
  F := LinearMap.id
  T := fun _ => LinearMap.id
  level := 2
  level_prime := Nat.prime_two
  primes := ∅
  primes_prime := fun p hp => absurd hp (Set.notMem_empty p)
  symm := fun a b => by simp [LinearMap.mk₂_apply]; ring
  pos := by simp [LinearMap.mk₂_apply]
  hodge := fun D hD => by
    simp only [LinearMap.mk₂_apply, mul_one, mul_zero, sub_zero] at hD ⊢
    rw [hD]; nlinarith [sq_nonneg D.2]
  F_invol := fun v => rfl
  F_isom := fun a b => rfl
  F_H := rfl
  T_selfAdj := fun p hp => absurd hp (Set.notMem_empty p)
  T_F := fun p hp => absurd hp (Set.notMem_empty p)
  T_H := fun p hp => absurd hp (Set.notMem_empty p)

theorem trivLevel_B (u v : ℝ × ℝ) : trivLevel.B u v = u.1 * v.1 - u.2 * v.2 := rfl

theorem trivLevel_H : trivLevel.H = ((1 : ℝ), (0 : ℝ)) := rfl

/-- **Triviality of an unconstrained `U`.** If `widen_core` holds, the hypotheses `horth` and `hbanach` of
`widen_core_of_brandt_banach` are satisfied by the one-level family `trivLevel` with `U g = (0, √W_n(g))` (contraction
constant `0`). So the Brandt-Banach hypotheses, with `U` an arbitrary function, are equivalent to `widen_core`; the
Brandt content has to come from constraints on `U` (linearity, Hecke intertwining, a level that carries the archimedean
term), not from the Hodge positivity. -/
theorem brandt_banach_hyps_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    ∃ (L : ℕ → RH.CascadeBridge.CascadeLevel) (U : ∀ n k : ℕ, (ℝ → ℝ) → (L k).V),
      (∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∀ k, (L k).B (U n k g) (L k).H = 0) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
          ∀ k, |(-(L (k + 1)).B (U n (k + 1) g) (U n (k + 1) g)) - weilForm (n : ℝ) g|
            ≤ κ * |(-(L k).B (U n k g) (U n k g)) - weilForm (n : ℝ) g|) := by
  refine ⟨fun _ => trivLevel, fun n _ g => (0, Real.sqrt (weilForm (n : ℝ) g)), ?_, ?_⟩
  · intro n hn g hg hM k
    show trivLevel.B _ trivLevel.H = 0
    rw [trivLevel_H, trivLevel_B]; simp
  · intro n hn g hg hM
    refine ⟨0, le_rfl, by norm_num, fun k => ?_⟩
    have h0 := hcore n hn g hg hM
    have : (-(trivLevel).B (0, Real.sqrt (weilForm (n : ℝ) g)) (0, Real.sqrt (weilForm (n : ℝ) g)))
        = weilForm (n : ℝ) g := by
      rw [trivLevel_B]; simp [Real.mul_self_sqrt h0]
    simp only [this, sub_self, abs_zero, zero_mul, le_refl]

end PartF

end RH.Plans.DoorWiden
