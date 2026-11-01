import Mathlib
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_leaf_iff_stability
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Vendor.Nov01.Polya
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all

/-!
# Attacking the Riemann–Roch effectivity for windows (2026-11-01)

Tom: "the hodge index is right there", "okay solve it, mine what we have and openai and connection".

Target: `WeilRR x` of `paths/WeilRiemannRoch.lean` (committed at 97f3f2dd). Intake files are not modules, so §0 copies the
structure and the two conditional theorems verbatim.

* §1 **The target as stated is degenerate.** Its `B` is `−W_x` (pole term included). Under RH, `W_x ≥ 0` on every window
  (sealed `leaf_iff_stability`, `leaf_iff_mathlibRH`; i.e. `stability_iff_rh`), so `rr` is vacuous and *any* `Eff` works, even `Eff = ⊥`. For every family of `Eff`
  satisfying `eff_pole`, `rr` at all supports is equivalent to RH (`rr_any_eff_iff_rh`): the choice of `Eff` carries no
  content.
* §2 **The repaired statement** `WeilRRQ`: `B = −Q`, `Q = W − 2M₀²` (the `A₀` of `hodge/Hodge.lean` §2, the arch-plus-prime
  Gram part). `WeilRRQ → WeilRR`, it still gives RH, every valid `Eff` contains the positive cone `{Q < 0, M₀ > 0}`
  (`posCone_subset_eff`), and `Nonempty (WeilRRQ x) ↔` photon-free positivity at `x` (`nonempty_weilRRQ_iff_pfAt`).
  Unconditional at `1 < x ≤ 2` (sealed base case).
* §3 **The OpenAI mechanism and its Weil dictionary.** OpenAI's `positive_square_eventually_effective` is
  `χ = h⁰ − h¹ + h²`, `χ(nM)` quadratic with leading term `n²M²/2`, `h¹ ≥ 0`, `h²` at most linear ⟹ `h⁰ > 0`. Abstracted
  (`eventually_h0_pos`, Mathlib only). Weil dictionary: `h⁰ = (∫ g e^{-w/2})²` (pole at `s = 1`), `h² = (∫ g e^{w/2})²`
  (pole at `s = 0`), `h¹ = W_x(g)` (the zero side), `χ = −Q = h⁰ − h¹ + h²` (`chiW_eq`); Serre duality `h⁰ = h²` is the
  flip `w ↦ −w` (`serre_duality_window`); `χ(c g) = c² χ(g)` (`chiW_smul`). The effectivity argument then runs verbatim
  from `h¹ ≥ 0` (`weilRRQ_of_h1_nonneg`), and `h¹ ≥ 0` at all supports is exactly RH (`h1_nonneg_iff_rh`).
* §4 **Natural effective classes with `eff_pole` proved:** nonnegative windows (`eff_pole_nonneg`), and autocorrelations of
  even `h` (`poleMoment_autocorr`, `eff_pole_auto`). Each fails `rr` as soon as a sign-changing window lies in the
  positive cone (`not_rr_of_witness`). On every receipted span (`A₀x₀ = c`, `R = ⟨c,x₀⟩ < 0`) the photon window
  `−Σ x₀ᵢφᵢ` is in the positive cone (`photon_mem_posCone`), so it is effective for every valid `Eff` (`photon_eff`).
* §5 **Riemann–Roch for `Spec ℤ` (the curve level), unconditional:** `h⁰(d) = log θ(e^{−2d})`, `h⁰(d) − h⁰(−d) = d`
  (`arakelov_rr`), from the sealed theta transformation law `psi_S_transform`. Serre duality = Poisson summation.

No holes: every declaration in this file is proved.
-/

namespace RH.RiemannRochAttack

open RH.Thesis MeasureTheory

/-! ## §0  The target, copied verbatim from `paths/WeilRiemannRoch.lean` @ 97f3f2dd -/

/-- A **Riemann–Roch effectivity for the Weil form** at support `x` (verbatim). -/
structure WeilRR (x : ℝ) where
  Eff : (ℝ → ℝ) → Prop
  eff_pole : ∀ g, IsWindow x g → Eff g → 0 < poleMoment g
  rr : ∀ g, IsWindow x g → 0 < -(weilForm x g) → Eff g ∨ Eff (fun w => -g w)

theorem isWindow_neg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (fun w => -g w) where
  smooth := hg.smooth.neg
  even := fun w => by simp [hg.even w]
  support := fun w hw => by simp [hg.support w hw]

theorem poleMoment_neg (g : ℝ → ℝ) : poleMoment (fun w => -g w) = -poleMoment g := by
  unfold poleMoment
  simp only [neg_mul]
  exact MeasureTheory.integral_neg _

theorem physical_of_weilRR {x : ℝ} (R : WeilRR x) :
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro g hg hM
  by_contra hneg
  push Not at hneg
  rcases R.rr g hg (by linarith) with h | h
  · have := R.eff_pole g hg h; linarith
  · have := R.eff_pole _ (isWindow_neg hg) h
    rw [poleMoment_neg, hM] at this; linarith

theorem rh_of_weilRR (R : ∀ x : ℝ, 1 < x → WeilRR x) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  exact physical_of_weilRR (R x hx) g hg hM

/-! ## §1  The target is degenerate: under RH `rr` is vacuous, and `Eff` carries no content -/

/-- RH ⟹ `W_x ≥ 0` on every window (sealed `leaf_iff_stability`, `leaf_iff_mathlibRH`; i.e. `stability_iff_rh`). -/
theorem weilForm_nonneg_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) : 0 ≤ weilForm x g :=
  (RH.Hub.leaf_iff_stability.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)) x hx g hg

/-- **Under RH the hypothesis of `rr` never holds.** -/
theorem rr_vacuous_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) : ¬ 0 < -(weilForm x g) := by
  have := weilForm_nonneg_of_rh hRH hx hg
  linarith

/-- Under RH, **every** class with `eff_pole` is a `WeilRR`, in particular the empty class. -/
def weilRR_of_rh_any (hRH : _root_.RiemannHypothesis) (x : ℝ) (hx : 1 < x) (E : (ℝ → ℝ) → Prop)
    (hE : ∀ g, IsWindow x g → E g → 0 < poleMoment g) : WeilRR x where
  Eff := E
  eff_pole := hE
  rr _ hg h := absurd h (rr_vacuous_of_rh hRH hx hg)

/-- With `Eff = ⊥`, `rr` is literally stability at `x`. -/
theorem rr_bot_iff (x : ℝ) :
    (∀ g, IsWindow x g → 0 < -(weilForm x g) → False ∨ False) ↔ ∀ g, IsWindow x g → 0 ≤ weilForm x g := by
  constructor
  · intro h g hg
    by_contra hc
    push Not at hc
    rcases h g hg (by linarith) with h | h <;> exact h
  · intro h g hg hpos
    have := h g hg
    exact absurd hpos (by linarith)

/-- **`rr` is RH, whatever `Eff` is.** For every family of classes satisfying `eff_pole`, `rr` at all supports is
equivalent to RH. -/
theorem rr_any_eff_iff_rh (E : ℝ → (ℝ → ℝ) → Prop)
    (hE : ∀ x, 1 < x → ∀ g, IsWindow x g → E x g → 0 < poleMoment g) :
    (∀ x, 1 < x → ∀ g, IsWindow x g → 0 < -(weilForm x g) → E x g ∨ E x (fun w => -g w)) ↔
      _root_.RiemannHypothesis := by
  constructor
  · intro hrr
    exact rh_of_weilRR fun x hx => ⟨E x, hE x hx, hrr x hx⟩
  · intro hRH x hx g hg h
    exact absurd h (rr_vacuous_of_rh hRH hx hg)

/-- `WeilRR` at every support is RH (both directions). -/
theorem exists_weilRR_iff_rh : (∀ x : ℝ, 1 < x → Nonempty (WeilRR x)) ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h
    exact rh_of_weilRR fun x hx => (h x hx).some
  · intro hRH x hx
    exact ⟨weilRR_of_rh_any hRH x hx (fun _ => False) (fun _ _ h => h.elim)⟩

/-! ## §2  The repaired statement: `B = −Q`, `Q = W − 2M₀²` -/

/-- `Q_x(g) = W_x(g) − 2M₀(g)²`: the arch-plus-prime part, the function-level `A₀` of `hodge/Hodge.lean` §2
(`gram` of `RH.ConnectWeil`). -/
noncomputable def photonFreePart (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g - 2 * poleMoment g ^ 2

theorem photonFreePart_eq (x : ℝ) (g : ℝ → ℝ) :
    photonFreePart x g =
      (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) - 2 * primeComb x g := by
  unfold photonFreePart weilForm; ring

/-- Riemann–Roch effectivity with the Hodge-correct form `B = −Q`. -/
structure WeilRRQ (x : ℝ) where
  Eff : (ℝ → ℝ) → Prop
  eff_pole : ∀ g, IsWindow x g → Eff g → 0 < poleMoment g
  rr : ∀ g, IsWindow x g → 0 < -(photonFreePart x g) → Eff g ∨ Eff (fun w => -g w)

/-- `WeilRRQ` is stronger than the target (same `Eff`): `−W > 0 ⟹ −Q = −W + 2M₀² > 0`. -/
def WeilRRQ.toWeilRR {x : ℝ} (R : WeilRRQ x) : WeilRR x where
  Eff := R.Eff
  eff_pole := R.eff_pole
  rr g hg h := R.rr g hg (by unfold photonFreePart; nlinarith [sq_nonneg (poleMoment g)])

theorem physical_of_weilRRQ {x : ℝ} (R : WeilRRQ x) :
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g :=
  physical_of_weilRR R.toWeilRR

theorem rh_of_weilRRQ (R : ∀ x : ℝ, 1 < x → WeilRRQ x) : _root_.RiemannHypothesis :=
  rh_of_weilRR fun x hx => (R x hx).toWeilRR

/-- **Every valid `Eff` contains the positive cone.** If `Q(g) < 0` and `M₀(g) > 0` then `g` is effective. So the
minimal effective class is `{Q < 0, M₀ > 0}` (plus anything with positive pole moment one likes to add). -/
theorem posCone_subset_eff {x : ℝ} (R : WeilRRQ x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hQ : photonFreePart x g < 0) (hM : 0 < poleMoment g) : R.Eff g := by
  rcases R.rr g hg (by linarith) with h | h
  · exact h
  · have := R.eff_pole _ (isWindow_neg hg) h
    rw [poleMoment_neg] at this; linarith

/-- The "trivial" effective class: positive pole moment. -/
def EffPole (g : ℝ → ℝ) : Prop := 0 < poleMoment g

/-- Photon-free positivity at one support. -/
def PFAt (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- From photon-free positivity at `x`, `WeilRRQ x` with `Eff = EffPole`. -/
def weilRRQ_of_pfAt {x : ℝ} (h : PFAt x) : WeilRRQ x where
  Eff := EffPole
  eff_pole _ _ hE := hE
  rr g hg hQ := by
    rcases lt_trichotomy (poleMoment g) 0 with hM | hM | hM
    · right; show 0 < poleMoment _; rw [poleMoment_neg]; linarith
    · have := h g hg hM
      unfold photonFreePart at hQ; rw [hM] at hQ
      exact absurd this (by linarith)
    · left; exact hM

/-- **Per support, the repaired effectivity is exactly photon-free positivity.** -/
theorem nonempty_weilRRQ_iff_pfAt (x : ℝ) : Nonempty (WeilRRQ x) ↔ PFAt x :=
  ⟨fun ⟨R⟩ => physical_of_weilRRQ R, fun h => ⟨weilRRQ_of_pfAt h⟩⟩

/-- **Unconditional base case:** `WeilRRQ x` for `1 < x ≤ 2`, from the sealed `photonFree_le_two`. -/
def weilRRQ_le_two {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : WeilRRQ x :=
  weilRRQ_of_pfAt (RH.Stitch.B2.photonFree_le_two x hx hx2)

theorem weilRRQ_iff_rh : (∀ x : ℝ, 1 < x → Nonempty (WeilRRQ x)) ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h; exact rh_of_weilRRQ fun x hx => (h x hx).some
  · intro hRH x hx
    rw [nonempty_weilRRQ_iff_pfAt]
    exact (RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)) x hx

/-! ## §3  OpenAI's effectivity mechanism, abstracted, and its Weil dictionary -/

/-- The one-step core of OpenAI's argument: `χ = h⁰ − h¹ + h²`, `h¹ ≥ 0`, `χ > 0` ⟹ `h⁰ + h² > 0`. -/
theorem euler_effectivity {h0 h1 h2 χ : ℝ} (hχ : χ = h0 - h1 + h2) (h1nn : 0 ≤ h1) (hpos : 0 < χ) :
    0 < h0 + h2 := by linarith

/-- **OpenAI's `positive_square_eventually_effective`, abstracted** (`Intersection/PositiveSquareEffectivity.lean`):
`2χ(n) = n(n−1)q + 2nl + 2c` with `q = M² > 0` (`arbitrary_power_euler_quadratic`), `h¹ ≥ 0` (a dimension),
`h²(n) ≤ B + Cn` (`power_H2_linear_bound`, from `L·M ≥ 0`) ⟹ `h⁰(n) > 0` for `n ≫ 0`. -/
theorem eventually_h0_pos (h0 h1 h2 : ℕ → ℤ) (q l c : ℤ) (B C : ℕ) (hq : 0 < q)
    (hχ : ∀ n : ℕ, 2 * (h0 n - h1 n + h2 n) = (n : ℤ) * ((n : ℤ) - 1) * q + 2 * (n : ℤ) * l + 2 * c)
    (h1nn : ∀ n, 0 ≤ h1 n) (h2b : ∀ n : ℕ, h2 n ≤ B + C * (n : ℤ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < h0 n := by
  refine ⟨(2 * |l| + 2 * |c| + 2 * (B : ℤ) + 2 * (C : ℤ) + 3).toNat, fun n hn => ?_⟩
  have hN : ((2 * |l| + 2 * |c| + 2 * (B : ℤ) + 2 * (C : ℤ) + 3).toNat : ℤ)
      = 2 * |l| + 2 * |c| + 2 * (B : ℤ) + 2 * (C : ℤ) + 3 := Int.toNat_of_nonneg (by positivity)
  have hn' : (2 * |l| + 2 * |c| + 2 * (B : ℤ) + 2 * (C : ℤ) + 3) ≤ (n : ℤ) := by
    rw [← hN]; exact_mod_cast hn
  have h1 := h1nn n
  have h2 := h2b n
  have he := hχ n
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have hC : (0 : ℤ) ≤ C := Nat.cast_nonneg C
  have hbase : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := mul_nonneg hn0 (by omega)
  have hmul : (n : ℤ) * ((n : ℤ) - 1) * 1 ≤ (n : ℤ) * ((n : ℤ) - 1) * q :=
    mul_le_mul_of_nonneg_left hq hbase
  have hl : -|l| ≤ l := neg_abs_le l
  have hc : -|c| ≤ c := neg_abs_le c
  have hlmul : 2 * (n : ℤ) * (-|l|) ≤ 2 * (n : ℤ) * l :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have habsl := abs_nonneg l
  have habsc := abs_nonneg c
  nlinarith

/-- `h⁰` of a window: the square of its pairing with the pole at `s = 1`. -/
noncomputable def h0W (g : ℝ → ℝ) : ℝ := (∫ w, g w * Real.exp (-w / 2)) ^ 2

/-- `h²` of a window: the square of its pairing with the pole at `s = 0`. -/
noncomputable def h2W (g : ℝ → ℝ) : ℝ := (∫ w, g w * Real.exp (w / 2)) ^ 2

/-- `h¹` of a window: the zero side of the explicit formula, `W_x(g)`. -/
noncomputable def h1W (x : ℝ) (g : ℝ → ℝ) : ℝ := weilForm x g

/-- `χ` of a window: `−Q_x(g) = B(g, g)`. -/
noncomputable def chiW (x : ℝ) (g : ℝ → ℝ) : ℝ := -photonFreePart x g

/-- **Serre duality for windows = the functional-equation flip `w ↦ −w`:** the two pole pairings agree on even `g`. -/
theorem serre_duality_window {g : ℝ → ℝ} (heven : ∀ w, g (-w) = g w) :
    ∫ w, g w * Real.exp (w / 2) = poleMoment g := by
  unfold poleMoment
  rw [← integral_neg_eq_self (fun w => g w * Real.exp (w / 2))]
  congr 1
  funext w
  rw [heven]

theorem h2W_eq_h0W {g : ℝ → ℝ} (heven : ∀ w, g (-w) = g w) : h2W g = h0W g := by
  unfold h2W h0W
  rw [serre_duality_window heven]; rfl

/-- **The Euler-characteristic identity** `χ = h⁰ − h¹ + h²` for windows (Serre duality is used for the pole split). -/
theorem chiW_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : chiW x g = h0W g - h1W x g + h2W g := by
  rw [h2W_eq_h0W hg.even]
  unfold chiW h1W h0W photonFreePart poleMoment
  ring

theorem poleMoment_smul (c : ℝ) (g : ℝ → ℝ) : poleMoment (fun w => c * g w) = c * poleMoment g := by
  unfold poleMoment
  simp only [mul_assoc]
  exact integral_const_mul c _

theorem cosTransform_smul (c : ℝ) (g : ℝ → ℝ) (τ : ℝ) :
    cosTransform (fun w => c * g w) τ = c * cosTransform g τ := by
  unfold cosTransform
  simp only [mul_assoc]
  exact integral_const_mul c _

theorem autocorr_smul (c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    autocorr (fun w => c * g w) t = c ^ 2 * autocorr g t := by
  unfold autocorr
  rw [← integral_const_mul]
  congr 1; funext w; ring

theorem weilForm_smul (x c : ℝ) (g : ℝ → ℝ) : weilForm x (fun w => c * g w) = c ^ 2 * weilForm x g := by
  unfold weilForm primeComb
  rw [poleMoment_smul]
  simp only [cosTransform_smul, autocorr_smul]
  have h1 : (∫ τ in Set.Ioi (0 : ℝ), (c * cosTransform g τ) ^ 2 * archKernel τ)
      = c ^ 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]; congr 1; funext τ; ring
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ)
        * (c ^ 2 * autocorr g (Real.log (n : ℝ)))
      = c ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ)
        * autocorr g (Real.log (n : ℝ)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  rw [h1, h2]
  ring

/-- **`χ(c·g) = c² χ(g)`**: the Weil Euler characteristic is a pure quadratic (no `K·D`, no `χ(O)` term). -/
theorem chiW_smul (x c : ℝ) (g : ℝ → ℝ) : chiW x (fun w => c * g w) = c ^ 2 * chiW x g := by
  unfold chiW photonFreePart
  rw [weilForm_smul, poleMoment_smul]; ring

/-- **OpenAI's argument, run verbatim on windows:** from `h¹ ≥ 0` at `x` (the only non-formal input), `χ > 0` gives
`h⁰ + h² = 2M₀² > 0`, so `±g` has positive pole moment: `WeilRRQ x` with `Eff = EffPole`. -/
def weilRRQ_of_h1_nonneg {x : ℝ} (h1 : ∀ g, IsWindow x g → 0 ≤ h1W x g) : WeilRRQ x where
  Eff := EffPole
  eff_pole _ _ hE := hE
  rr g hg hQ := by
    have hsum := euler_effectivity (chiW_eq hg) (h1 g hg) (by unfold chiW; exact hQ)
    rw [h2W_eq_h0W hg.even] at hsum
    have hM : poleMoment g ≠ 0 := by
      intro h0
      unfold h0W at hsum
      rw [show (∫ w, g w * Real.exp (-w / 2)) = poleMoment g from rfl, h0] at hsum
      norm_num at hsum
    rcases lt_or_gt_of_ne hM with hM | hM
    · right; show 0 < poleMoment _; rw [poleMoment_neg]; linarith
    · left; exact hM

/-- **The non-formal input `h¹ ≥ 0` is exactly RH** (sealed `leaf_iff_stability`, `leaf_iff_mathlibRH`; i.e. `stability_iff_rh`). -/
theorem h1_nonneg_iff_rh :
    (∀ x : ℝ, 1 < x → ∀ g, IsWindow x g → 0 ≤ h1W x g) ↔ _root_.RiemannHypothesis :=
  RH.Hub.leaf_iff_stability.symm.trans RH.Hub.leaf_iff_mathlibRH

/-! ## §4  Natural effective classes with `eff_pole` proved, and why they cannot satisfy `rr` -/

theorem window_hasCompactSupport_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (f : ℝ → ℝ) :
    HasCompactSupport (fun w => g w * f w) := by
  refine HasCompactSupport.intro (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc ?_
  intro w hw
  have : Real.log x / 2 < |w| := by
    by_contra h
    push Not at h
    exact hw (abs_le.mp h)
  simp [hg.support w this]

/-- Effective = nonnegative and nonzero (the analogue of an effective divisor). -/
def EffNonneg (g : ℝ → ℝ) : Prop := (∀ w, 0 ≤ g w) ∧ ∃ w, g w ≠ 0

/-- **Nonnegative windows pair positively with the photon** (the photon density `e^{−w/2}` is strictly positive: it is
"ample"). -/
theorem eff_pole_nonneg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (h : EffNonneg g) : 0 < poleMoment g := by
  obtain ⟨hnn, w₀, hw₀⟩ := h
  unfold poleMoment
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := w₀) ?_
    (window_hasCompactSupport_mul hg _) ?_ ?_
  · exact hg.smooth.continuous.mul (Real.continuous_exp.comp (by fun_prop))
  · intro w; exact mul_nonneg (hnn w) (Real.exp_pos _).le
  · exact mul_ne_zero hw₀ (Real.exp_pos _).ne'

/-- **Pole moment of an autocorrelation:** `M₀(A_h) = (∫ h e^{t/2}) (∫ h e^{−t/2})` for continuous compactly supported `h`.
(It is a product of the two pole pairings, not a square: positive-definiteness alone does not make it `≥ 0`.) -/
theorem poleMoment_autocorr {h : ℝ → ℝ} (hc : Continuous h) (a : ℝ) (hs : ∀ t, a < |t| → h t = 0) :
    poleMoment (autocorr h) = (∫ t, h t * Real.exp (t / 2)) * (∫ t, h t * Real.exp (-t / 2)) := by
  set F : ℝ → ℝ → ℝ := fun w t => h t * h (t + w) * Real.exp (-w / 2) with hF
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro (K := Set.Icc (-(2 * a)) (2 * a) ×ˢ Set.Icc (-a) a)
      (isCompact_Icc.prod isCompact_Icc) ?_
    rintro ⟨w, t⟩ hwt
    simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hwt
    simp only [hF]
    by_cases ht : a < |t|
    · simp [hs t ht]
    · push Not at ht
      have hta := abs_le.mp ht
      have : a < |t + w| := by
        rcases hwt with (h1 | h1) | (h1 | h1)
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
        · linarith
        · linarith
      simp [hs _ this]
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hFc.integrable_of_hasCompactSupport hFs
  have hinner : ∀ t, ∫ w, h (t + w) * Real.exp (-w / 2)
      = Real.exp (t / 2) * ∫ s, h s * Real.exp (-s / 2) := by
    intro t
    have e1 : (fun w => h (t + w) * Real.exp (-w / 2))
        = fun w => (fun s => h s * Real.exp (-(s - t) / 2)) (t + w) := by
      funext w; simp only [add_sub_cancel_left]
    rw [e1, integral_add_left_eq_self (fun s => h s * Real.exp (-(s - t) / 2)) t, ← integral_const_mul]
    congr 1; funext s
    rw [show -(s - t) / 2 = t / 2 + -s / 2 by ring, Real.exp_add]; ring
  unfold poleMoment autocorr
  have step1 : (fun w => (∫ t, h t * h (t + w)) * Real.exp (-w / 2)) = fun w => ∫ t, F w t := by
    funext w; rw [← integral_mul_const]
  rw [step1, integral_integral_swap hFi]
  have step2 : (fun t => ∫ w, F w t)
      = fun t => (h t * Real.exp (t / 2)) * ∫ s, h s * Real.exp (-s / 2) := by
    funext t
    simp only [hF, mul_assoc]
    rw [integral_const_mul, hinner t]
  rw [step2, integral_mul_const]

/-- For even `h` the two pole pairings agree, so `M₀(A_h)` is a square. -/
theorem poleMoment_autocorr_even {h : ℝ → ℝ} (hc : Continuous h) (a : ℝ) (hs : ∀ t, a < |t| → h t = 0)
    (heven : ∀ t, h (-t) = h t) :
    poleMoment (autocorr h) = (∫ t, h t * Real.exp (-t / 2)) ^ 2 := by
  rw [poleMoment_autocorr hc a hs, serre_duality_window heven, sq]; rfl

/-- Effective = autocorrelation of an even, continuous, compactly supported `h` with nonzero pole pairing
(the positive-definite / Lee–Yang-type class). -/
def EffAuto (g : ℝ → ℝ) : Prop :=
  ∃ (h : ℝ → ℝ) (a : ℝ), Continuous h ∧ (∀ t, a < |t| → h t = 0) ∧ (∀ t, h (-t) = h t) ∧
    g = autocorr h ∧ (∫ t, h t * Real.exp (-t / 2)) ≠ 0

/-- **Even autocorrelations pair positively with the photon.** -/
theorem eff_pole_auto {g : ℝ → ℝ} (h : EffAuto g) : 0 < poleMoment g := by
  obtain ⟨h, a, hc, hs, he, rfl, hne⟩ := h
  rw [poleMoment_autocorr_even hc a hs he]
  positivity

/-- **The obstruction for every non-open effective class.** If some window in the positive cone `{Q < 0, M₀ > 0}`
is not in `E`, no `WeilRRQ x` has `Eff = E`. For `EffNonneg` a witness is any positive-cone window taking a negative
value; for `EffAuto` any positive-cone window that is not an even autocorrelation. Because the positive cone is open
(it is cut out by two strict inequalities of continuous forms) and both classes have empty interior, such witnesses exist
as soon as the positive cone at `x` is nonempty (see `RR_NOTES.md` §4; the openness argument is not formalised here). -/
theorem not_rr_of_witness {x : ℝ} (E : (ℝ → ℝ) → Prop) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hQ : photonFreePart x g < 0) (hM : 0 < poleMoment g) (hE : ¬ E g) :
    ¬ ∃ R : WeilRRQ x, R.Eff = E := by
  rintro ⟨R, rfl⟩
  exact hE (posCone_subset_eff R hg hQ hM)

theorem not_rr_nonneg_of_witness {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (hQ : photonFreePart x g < 0) (hM : 0 < poleMoment g) (hneg : ∃ w, g w < 0) :
    ¬ ∃ R : WeilRRQ x, R.Eff = EffNonneg := by
  refine not_rr_of_witness EffNonneg hg hQ hM ?_
  rintro ⟨hnn, -⟩
  obtain ⟨w, hw⟩ := hneg
  linarith [hnn w]


/-- **The photon window lies in the positive cone** on every receipted span: if `A₀ x₀ = c` and `R = ⟨c, x₀⟩ < 0`, the
window `−Σ x₀ᵢ φᵢ` has `Q = R < 0` and `M₀ = −R > 0` (sealed `weilForm_combo_all`, vendored `poleMoment_combo'`). -/
theorem photon_mem_posCone {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow x (φ i))
    (x₀ : ι → ℝ) (hx : Matrix.mulVec (RH.ConnectWeil.gram x φ) x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) :
    IsWindow x (fun w => -RH.ConnectWeil.combo φ x₀ w) ∧
      photonFreePart x (fun w => -RH.ConnectWeil.combo φ x₀ w) < 0 ∧
      0 < poleMoment (fun w => -RH.ConnectWeil.combo φ x₀ w) := by
  have hw := RH.ConnectWeil.isWindow_combo hφ x₀
  have hM := RH.ConnectWeil.poleMoment_combo' hφ x₀
  have hW := RH.ConnectWeil.weilForm_combo_all hφ x x₀
  have hneg : (fun w => -RH.ConnectWeil.combo φ x₀ w) = fun w => (-1) * RH.ConnectWeil.combo φ x₀ w := by
    funext w; ring
  refine ⟨isWindow_neg hw, ?_, ?_⟩
  · rw [hneg]
    unfold photonFreePart
    rw [weilForm_smul, poleMoment_smul, hW, hM, hx, dotProduct_comm]
    nlinarith
  · rw [poleMoment_neg, hM]; linarith

/-- **The photon window is effective for every valid `Eff`** (the analogue of "an ample class is effective"). -/
theorem photon_eff {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow x (φ i))
    (x₀ : ι → ℝ) (hx : Matrix.mulVec (RH.ConnectWeil.gram x φ) x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) (R : WeilRRQ x) :
    R.Eff (fun w => -RH.ConnectWeil.combo φ x₀ w) := by
  obtain ⟨h1, h2, h3⟩ := photon_mem_posCone hφ x₀ hx hR
  exact posCone_subset_eff R h1 h2 h3

/-- So nonnegative windows fail `rr` at `x` as soon as a receipted photon window changes sign. -/
theorem not_rr_nonneg_of_photon_signChange {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx : Matrix.mulVec (RH.ConnectWeil.gram x φ) x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) (hsign : ∃ w, 0 < RH.ConnectWeil.combo φ x₀ w) :
    ¬ ∃ R : WeilRRQ x, R.Eff = EffNonneg := by
  obtain ⟨h1, h2, h3⟩ := photon_mem_posCone hφ x₀ hx hR
  obtain ⟨w, hw⟩ := hsign
  exact not_rr_nonneg_of_witness h1 h2 h3 ⟨w, by linarith⟩

/-! ## §5  Riemann–Roch for `Spec ℤ` (the curve level), unconditional

The Arakelov divisor of degree `d` on `Spec ℤ` has `H⁰ = ℤ` with the metric `|n|² e^{−2d}` (van der Geer–Schoof), and
`h⁰(d) = log Σ_n e^{−π n² e^{−2d}} = log θ(e^{−2d})`. Riemann–Roch `h⁰(D) − h⁰(K − D) = deg D` (`K = 0`, `|disc| = 1`)
is the theta transformation law, i.e. Poisson summation: **Serre duality is the functional equation.** -/

open RH.Thesis.Polya.HZero in
/-- `θ(t) = Σ_{n ∈ ℤ} e^{−π n² t} = 1 + 2ψ(t)`. -/
noncomputable def thetaR (t : ℝ) : ℝ := 1 + 2 * psi t

open RH.Thesis.Polya.HZero in
theorem psi_nonneg (t : ℝ) : 0 ≤ psi t := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem one_le_thetaR (t : ℝ) : 1 ≤ thetaR t := by
  unfold thetaR; linarith [psi_nonneg t]

theorem thetaR_pos (t : ℝ) : 0 < thetaR t := by linarith [one_le_thetaR t]

open RH.Thesis.Polya.HZero in
/-- `θ(1/t) = √t θ(t)` (sealed `psi_S_transform`). -/
theorem thetaR_S (t : ℝ) (ht : 0 < t) : thetaR (1 / t) = Real.sqrt t * thetaR t := by
  unfold thetaR
  rw [psi_S_transform t ht]; ring

/-- `h⁰` of the Arakelov divisor of degree `d` on `Spec ℤ`. -/
noncomputable def h0Ar (d : ℝ) : ℝ := Real.log (thetaR (Real.exp (-2 * d)))

/-- **Riemann–Roch on `Spec ℤ`:** `h⁰(D) − h⁰(−D) = deg D`. -/
theorem arakelov_rr (d : ℝ) : h0Ar d - h0Ar (-d) = d := by
  unfold h0Ar
  have ht : 0 < Real.exp (2 * d) := Real.exp_pos _
  have h1 : Real.exp (-2 * d) = 1 / Real.exp (2 * d) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  have h2 : Real.sqrt (Real.exp (2 * d)) = Real.exp d := by
    rw [show 2 * d = d + d by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos d).le]
  rw [h1, thetaR_S _ ht, h2, show -2 * -d = 2 * d by ring,
    Real.log_mul (Real.exp_pos d).ne' (thetaR_pos _).ne', Real.log_exp]
  ring

/-- `h⁰ ≥ 0` (every Arakelov divisor on `Spec ℤ` has `θ ≥ 1`). -/
theorem h0Ar_nonneg (d : ℝ) : 0 ≤ h0Ar d := Real.log_nonneg (one_le_thetaR _)

/-- **Effectivity from degree (Riemann's inequality):** `h⁰(D) ≥ deg D`. -/
theorem deg_le_h0Ar (d : ℝ) : d ≤ h0Ar d := by
  have := arakelov_rr d
  linarith [h0Ar_nonneg (-d)]

end RH.RiemannRochAttack
