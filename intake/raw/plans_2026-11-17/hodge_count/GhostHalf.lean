/-
The ghost half of Door 1 (`plans_2026-11-01/doors/door1/Door1.lean`), and the count form of the Hodge index as a door.

Door 1 writes the pole-free Weil form as `Aq x g = weilForm x g − 2 M₀(g)²` with bilinear form `Bq`, and splits the
widening step into `NoNegPlane` (no two-dimensional negative subspace: at most one negative direction) and
`GhostApprox` (a negative vector nearly `Bq`-orthogonal to any given pole-free window).

Proved here, with `PFAt x y` the statement `0 ≤ weilForm x g` on pole-free windows of level `y`:
* `Aq_lin3`, `Bq_lin_left`: the form on three windows, and linearity of `Bq` in its first argument;
* `false_of_noNegPlane_of_ghostAt`: Door 1's 2 × 2 argument for one window and one ghost, at any cut and level;
* `pf_of_noNegPlane_of_ghost`: `NoNegPlane x y → GhostApprox x y → PFAt x y` (Door 1's theorem at any `x`, `y`);
* `ghostApprox_of_negPlane`: a negative plane gives `GhostApprox`;
* `ghostApprox_of_pf`: `PFAt` and one negative window give `GhostApprox`;
* `ghostApprox_iff`: given one negative window, `GhostApprox x y ↔ (NoNegPlane x y → PFAt x y)`.
So at a fixed level the ghost half is exactly the implication it is used for.

The door. `FarGhost`: for every pole-free window `w` and every `ε` there is, at some level `y` at or above `w`'s, a
window `e` with `Aq y e ≤ −1` and `|Bq y e w| < ε` (the ghost is allowed to live higher up the ladder).
* `photonFree_of_noNegPlane_of_farGhost`, `riemannHypothesis_of_noNegPlane_of_farGhost`: `FarGhost` and
  `NoNegPlane y y` at every level `y > 1` give photon-free positivity and Mathlib's `RiemannHypothesis`;
* `noNegPlane_of_riemannHypothesis`: the converse, with no hypothesis;
* `riemannHypothesis_iff_noNegPlane_of_farGhost`: given `FarGhost`, RH is "at most one negative direction at every level".
`FarGhost` is a named input, not proved here.
-/
import Door1
import Theorems.Thm_RH_EisChain_isWindow_mono
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

set_option linter.unusedSectionVars false

open Matrix
open RH.Thesis RH.ConnectWeil

namespace RH.Door1

/-- Photon-free positivity at prime cut `x` on windows of level `y`: `0 ≤ weilForm x g` for every window `g` of level
`y` with zero pole moment. Proof path: the Hodge-index route in count form; the conclusion of Door 1's two halves. -/
def PFAt (x y : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g

/-- Expansion of `Aq` on a combination of three windows. Proof path: the Hodge-index route in count form; it gives
the linearity of `Bq` that the ghost constructions use. -/
theorem Aq_lin3 {y : ℝ} (x : ℝ) {f g h : ℝ → ℝ} (hf : IsWindow y f) (hg : IsWindow y g) (hh : IsWindow y h)
    (a b c : ℝ) :
    Aq x (fun w => a * f w + b * g w + c * h w) =
      a ^ 2 * Aq x f + b ^ 2 * Aq x g + c ^ 2 * Aq x h
        + 2 * a * b * Bq x f g + 2 * a * c * Bq x f h + 2 * b * c * Bq x g h := by
  have key : ∀ i : Fin 3, IsWindow y ((![f, g, h] : Fin 3 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have hcomb : (fun w => a * f w + b * g w + c * h w) = combo ![f, g, h] ![a, b, c] := by
    ext w; simp [combo, Fin.sum_univ_three]
  have h1 := weilForm_combo_all_vendored key x ![a, b, c]
  have h2 := poleMoment_combo' key ![a, b, c]
  have hT := gram_transpose (x := x) key
  have hT01 := congrFun (congrFun hT 0) 1
  have hT02 := congrFun (congrFun hT 0) 2
  have hT12 := congrFun (congrFun hT 1) 2
  have h3 := weilForm_eq_Aq_add x (combo ![f, g, h] ![a, b, c])
  rw [hcomb]
  rw [h1, h2] at h3
  have e00 : gram x ![f, g, h] 0 0 = Aq x f := rfl
  have e11 : gram x ![f, g, h] 1 1 = Aq x g := rfl
  have e22 : gram x ![f, g, h] 2 2 = Aq x h := rfl
  have e01 : gram x ![f, g, h] 0 1 = Bq x f g := rfl
  have e10 : gram x ![f, g, h] 1 0 = Bq x g f := rfl
  have e02 : gram x ![f, g, h] 0 2 = Bq x f h := rfl
  have e20 : gram x ![f, g, h] 2 0 = Bq x h f := rfl
  have e12 : gram x ![f, g, h] 1 2 = Bq x g h := rfl
  have e21 : gram x ![f, g, h] 2 1 = Bq x h g := rfl
  simp only [Matrix.transpose_apply, e01, e10] at hT01
  simp only [Matrix.transpose_apply, e02, e20] at hT02
  simp only [Matrix.transpose_apply, e12, e21] at hT12
  have : Aq x (combo ![f, g, h] ![a, b, c]) =
      ![a, b, c] ⬝ᵥ (gram x ![f, g, h] *ᵥ ![a, b, c]) := by linarith
  rw [this]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, e00, e11, e22, e01, e10, e02, e20, e12, e21,
    ← hT01, ← hT02, ← hT12]
  ring

/-- `Bq` is linear in its first argument on windows. Proof path: the Hodge-index route in count form; it lets a
ghost be chosen `Bq`-orthogonal to a given window inside a plane. -/
theorem Bq_lin_left {y : ℝ} (x : ℝ) {f g h : ℝ → ℝ} (hf : IsWindow y f) (hg : IsWindow y g) (hh : IsWindow y h)
    (a b : ℝ) :
    Bq x (fun w => a * f w + b * g w) h = a * Bq x f h + b * Bq x g h := by
  have hu := isWindow_lin2 hf hg a b
  have hfun : (fun w => 1 * (a * f w + b * g w) + 1 * h w) = (fun w => a * f w + b * g w + 1 * h w) := by
    funext w; ring
  have h1 : Aq x (fun w => 1 * (a * f w + b * g w) + 1 * h w) =
      1 ^ 2 * Aq x (fun w => a * f w + b * g w) + 2 * 1 * 1 * Bq x (fun w => a * f w + b * g w) h
        + 1 ^ 2 * Aq x h := Aq_lin2 x hu hh 1 1
  rw [hfun, Aq_lin3 x hf hg hh a b 1, Aq_lin2 x hf hg a b] at h1
  linear_combination (-1 / 2 : ℝ) * h1

/-- Door 1's 2 × 2 argument for one window and one ghost: with no negative plane at cut `X` on level `Y`, a window `g`
with `Aq X g = −d < 0` and a window `e` with `Aq X e ≤ −δ < 0` cannot have `|Bq X e g| < min 1 (δ d / 2)`. Proof path:
the Hodge-index route in count form; the step shared by the fixed-level statement and the door. -/
theorem false_of_noNegPlane_of_ghostAt {X Y : ℝ} (hN : NoNegPlane X Y) {g e : ℝ → ℝ}
    (hg : IsWindow Y g) (he : IsWindow Y e) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hAg : Aq X g = -d) (hAe : Aq X e ≤ -δ) (hB : |Bq X e g| < min 1 (δ * d / 2)) : False := by
  obtain ⟨a, b, hab, hnn⟩ := hN e g he hg
  rw [Aq_lin2 _ he hg, hAg] at hnn
  generalize Bq X e g = B at hB hnn
  have hB1 : |B| < 1 := lt_of_lt_of_le hB (min_le_left _ _)
  have hB2 : |B| < δ * d / 2 := lt_of_lt_of_le hB (min_le_right _ _)
  have hδd : 0 < δ * d := mul_pos hδ hd
  have hBsq : B ^ 2 < δ * d := by
    have : B ^ 2 ≤ |B| := by
      rw [← sq_abs]; nlinarith [abs_nonneg B]
    linarith
  have hpos : 0 < δ * a ^ 2 - 2 * a * b * B + d * b ^ 2 := by
    have hid : δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) =
        (δ * a - B * b) ^ 2 + (δ * d - B ^ 2) * b ^ 2 := by ring
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by rcases hab with h | h; exact h; exact absurd rfl h
      have : 0 < δ * a ^ 2 := by positivity
      simpa using this
    · have h1 : 0 < (δ * d - B ^ 2) * b ^ 2 := mul_pos (by linarith) (by positivity)
      have h2 : 0 < δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) := by
        rw [hid]; nlinarith [sq_nonneg (δ * a - B * b)]
      exact pos_of_mul_pos_right h2 hδ.le
  nlinarith [sq_nonneg a, hAe]

/-- With no negative plane and a weak ghost at cut `x` on level `y`, the Weil form is nonnegative on pole-free windows
of level `y`. Proof path: the Hodge-index route in count form; Door 1's reduction at any cut and level. -/
theorem pf_of_noNegPlane_of_ghost {x y : ℝ} (hN : NoNegPlane x y) (hG : GhostApprox x y) : PFAt x y := by
  intro g hg hM
  by_contra hneg
  push Not at hneg
  have hA : Aq x g < 0 := by
    have := weilForm_eq_Aq_add x g
    rw [hM] at this
    linarith
  obtain ⟨δ, hδ, hgh⟩ := hG
  have hdpos : 0 < -Aq x g := by linarith
  have hε : 0 < min 1 (δ * (-Aq x g) / 2) := lt_min one_pos (by have := mul_pos hδ hdpos; linarith)
  obtain ⟨e, he, hAe, hBe⟩ := hgh g hg hM _ hε
  exact false_of_noNegPlane_of_ghostAt hN hg he hδ hdpos (by ring) hAe hBe

/-- A negative plane at cut `x` on level `y` gives a weak ghost there. Proof path: the Hodge-index route in count
form; one half of the description of what Door 1's ghost statement says. -/
theorem ghostApprox_of_negPlane {x y : ℝ} (h : ¬ NoNegPlane x y) : GhostApprox x y := by
  unfold NoNegPlane at h
  push Not at h
  obtain ⟨p, q, hp, hq, hneg⟩ := h
  refine ⟨1, one_pos, fun w hw _ ε hε => ?_⟩
  obtain ⟨a, b, hab, hzero⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * Bq x p w + b * Bq x q w = 0 := by
    by_cases h1 : Bq x p w = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h1]; ring⟩
    · exact ⟨Bq x q w, -Bq x p w, Or.inr (neg_ne_zero.mpr h1), by ring⟩
  have hN := hneg a b hab
  have hexp := Aq_lin2 x hp hq a b
  generalize Aq x (fun w => a * p w + b * q w) = N at hN hexp
  have hN0 : N ≠ 0 := ne_of_lt hN
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 * N = -1 := by
    refine ⟨(Real.sqrt (-N))⁻¹, ?_⟩
    have hsq : Real.sqrt (-N) ^ 2 = -N := Real.sq_sqrt (by linarith)
    rw [inv_pow, hsq, ← neg_inv, neg_mul, inv_mul_cancel₀ hN0]
  refine ⟨fun w => (s * a) * p w + (s * b) * q w, isWindow_lin2 hp hq _ _, ?_, ?_⟩
  · rw [Aq_lin2 x hp hq (s * a) (s * b)]
    have hval : (s * a) ^ 2 * Aq x p + 2 * (s * a) * (s * b) * Bq x p q + (s * b) ^ 2 * Aq x q = s ^ 2 * N := by
      rw [hexp]; ring
    linarith
  · rw [Bq_lin_left x hp hq hw (s * a) (s * b)]
    have h0 : s * a * Bq x p w + s * b * Bq x q w = 0 := by linear_combination s * hzero
    rw [h0, abs_zero]; exact hε

/-- Photon-free positivity at cut `x` on level `y`, with one window on which `Aq x` is negative, gives a weak ghost
there. Proof path: the Hodge-index route in count form; the other half of the description of Door 1's ghost statement. -/
theorem ghostApprox_of_pf {x y : ℝ} (hex : ∃ e₀ : ℝ → ℝ, IsWindow y e₀ ∧ Aq x e₀ < 0) (hpf : PFAt x y) :
    GhostApprox x y := by
  obtain ⟨e₀, he₀, ha⟩ := hex
  refine ⟨-Aq x e₀, by linarith, fun w hw hM ε hε => ?_⟩
  have hd : 0 ≤ Aq x w := by
    have h1 := hpf w hw hM
    have h2 := weilForm_eq_Aq_add x w
    rw [hM] at h2
    linarith
  have hB : ∀ α β : ℝ, Bq x (fun v => α * e₀ v + β * w v) w = α * Bq x e₀ w + β * Aq x w :=
    fun α β => Bq_lin_left x he₀ hw hw α β
  have hA : ∀ α β : ℝ, Aq x (fun v => α * e₀ v + β * w v) =
      α ^ 2 * Aq x e₀ + 2 * α * β * Bq x e₀ w + β ^ 2 * Aq x w := fun α β => Aq_lin2 x he₀ hw α β
  generalize Bq x e₀ w = c at hB hA
  generalize Aq x w = d at hd hB hA
  generalize Aq x e₀ = A at ha hA
  rcases hd.lt_or_eq with hdpos | hd0
  · -- `d > 0`: subtract the multiple of `w` that makes the pairing vanish
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * d = -c := ⟨-c / d, by field_simp⟩
    refine ⟨fun v => 1 * e₀ v + t * w v, isWindow_lin2 he₀ hw _ _, ?_, ?_⟩
    · rw [hA 1 t]
      have hval : (1 : ℝ) ^ 2 * A + 2 * 1 * t * c + t ^ 2 * d = A - t ^ 2 * d := by
        linear_combination (2 * t) * ht
      have := mul_nonneg (sq_nonneg t) hdpos.le
      linarith
    · rw [hB 1 t]
      have h0 : 1 * c + t * d = 0 := by linear_combination ht
      rw [h0, abs_zero]; exact hε
  · -- `d = 0`: a large multiple of `w`, then scale down
    subst hd0
    by_cases hc : c = 0
    · refine ⟨fun v => 1 * e₀ v + 0 * w v, isWindow_lin2 he₀ hw _ _, ?_, ?_⟩
      · rw [hA 1 0]; linarith
      · rw [hB 1 0, hc]; simpa using hε
    · have hεne : ε ≠ 0 := hε.ne'
      have hm1 : 0 < c ^ 2 / ε ^ 2 + 1 := by positivity
      obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * t * c = (c ^ 2 / ε ^ 2 + 1 - 1) * A :=
        ⟨(c ^ 2 / ε ^ 2 + 1 - 1) * A / (2 * c), by field_simp⟩
      obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 * (c ^ 2 / ε ^ 2 + 1) = 1 := by
        refine ⟨(Real.sqrt (c ^ 2 / ε ^ 2 + 1))⁻¹, ?_⟩
        rw [inv_pow, Real.sq_sqrt hm1.le, inv_mul_cancel₀ hm1.ne']
      have hεm : ε ^ 2 * (c ^ 2 / ε ^ 2 + 1) = c ^ 2 + ε ^ 2 := by field_simp
      refine ⟨fun v => s * e₀ v + (s * t) * w v, isWindow_lin2 he₀ hw _ _, ?_, ?_⟩
      · rw [hA s (s * t)]
        have hval : s ^ 2 * A + 2 * s * (s * t) * c + (s * t) ^ 2 * 0 = A := by
          linear_combination (s ^ 2) * ht + A * hs2
        linarith
      · rw [hB s (s * t)]
        have h0 : s * c + s * t * 0 = s * c := by ring
        rw [h0]
        have h1 : s ^ 2 * c ^ 2 + s ^ 2 * ε ^ 2 = ε ^ 2 := by
          linear_combination (-(s ^ 2)) * hεm + (ε ^ 2) * hs2
        have hs0 : s ≠ 0 := by
          rintro rfl
          norm_num at hs2
        have h2 : 0 < s ^ 2 * ε ^ 2 := by positivity
        exact abs_lt_of_sq_lt_sq (by nlinarith) hε.le

/-- Given one window of level `y` on which `Aq x` is negative: there is a weak ghost at cut `x` on level `y` exactly
when "no negative plane" implies photon-free positivity there. Proof path: the Hodge-index route in count form; it says
what Door 1's second open statement is. -/
theorem ghostApprox_iff {x y : ℝ} (hex : ∃ e₀ : ℝ → ℝ, IsWindow y e₀ ∧ Aq x e₀ < 0) :
    GhostApprox x y ↔ (NoNegPlane x y → PFAt x y) := by
  constructor
  · intro hG hN
    exact pf_of_noNegPlane_of_ghost hN hG
  · intro h
    by_cases hN : NoNegPlane x y
    · exact ghostApprox_of_pf hex (h hN)
    · exact ghostApprox_of_negPlane hN

/-- A ghost anywhere up the ladder: for every pole-free window `w` of a level `x > 1` and every `ε > 0` there are a
level `y ≥ x` and a window `e` of level `y` with `Aq y e ≤ −1` and `|Bq y e w| < ε`. Proof path: the Hodge-index route
in count form; the input that replaces Door 1's fixed-level ghost in the door below. -/
def FarGhost : Prop :=
  ∀ x : ℝ, 1 < x → ∀ w : ℝ → ℝ, IsWindow x w → poleMoment w = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ y : ℝ, x ≤ y ∧ ∃ e : ℝ → ℝ, IsWindow y e ∧ Aq y e ≤ -1 ∧ |Bq y e w| < ε

/-- On a window of level `x > 1` the pole-free form does not depend on a cut `y ≥ x`. Proof path: the Hodge-index
route in count form; it carries a window's value up to the level of its ghost. -/
theorem Aq_eq_of_level {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Aq y g = Aq x g := by
  have h1 := weilForm_eq_Aq_add y g
  have h2 := weilForm_eq_Aq_add x g
  have h3 := RH.Thesis.Transfer.weilForm_eq_of_le (hy := hx) (hyx := hxy) (hg := hg)
  linarith

/-- With a ghost somewhere up the ladder and no negative plane at any level, the Weil form is nonnegative on every
pole-free window of every level. Proof path: the Hodge-index route in count form; the door's step onto
`PhotonFreePositivity`. -/
theorem photonFree_of_noNegPlane_of_farGhost (hG : FarGhost) (hN : ∀ y : ℝ, 1 < y → NoNegPlane y y) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by
  intro x hx g hg hM
  by_contra hneg
  push Not at hneg
  have hA : Aq x g < 0 := by
    have := weilForm_eq_Aq_add x g
    rw [hM] at this
    linarith
  have hdpos : 0 < -Aq x g := by linarith
  have hε : 0 < min 1 (1 * (-Aq x g) / 2) := lt_min one_pos (by linarith)
  obtain ⟨y, hxy, e, he, hAe, hBe⟩ := hG x hx g hg hM _ hε
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hgy : IsWindow y g := RH.EisChain.isWindow_mono (hy := hx) (hyx := hxy) (hg := hg)
  have hAg : Aq y g = -(-Aq x g) := by rw [Aq_eq_of_level hx hxy hg]; ring
  exact false_of_noNegPlane_of_ghostAt (hN y hy) hgy he one_pos hdpos hAg hAe hBe

/-- If there is a ghost somewhere up the ladder (`FarGhost`) and the pole-free Weil form has no negative plane at any
level `y > 1`, then Mathlib's `RiemannHypothesis` holds. Proof path: a door of the Hodge-index route in count form; its
hypotheses are the count (at most one negative direction at every level) and `FarGhost`. -/
theorem riemannHypothesis_of_noNegPlane_of_farGhost (hG : FarGhost)
    (hN : ∀ y : ℝ, 1 < y → NoNegPlane y y) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (photonFree_of_noNegPlane_of_farGhost hG hN) s hs

/-- Mathlib's `RiemannHypothesis` gives no negative plane of the pole-free Weil form at any level `y > 1`. Proof path:
the Hodge-index route in count form; the converse of the door, so that the count is necessary. -/
theorem noNegPlane_of_riemannHypothesis (h : _root_.RiemannHypothesis) (y : ℝ) (hy : 1 < y) : NoNegPlane y y :=
  noNegPlane_of_pf fun g hg hM =>
    (RH.Thesis.PhotonFree.photonFree_iff_rh.mpr (RH.Connections.thesisRH_iff_rh.mpr h)) y hy g hg hM

/-- Given `FarGhost`: Mathlib's `RiemannHypothesis` holds exactly when the pole-free Weil form has no negative plane at
any level `y > 1`. Proof path: the Hodge-index route in count form; it states that route's open input as the count. -/
theorem riemannHypothesis_iff_noNegPlane_of_farGhost (hG : FarGhost) :
    _root_.RiemannHypothesis ↔ ∀ y : ℝ, 1 < y → NoNegPlane y y :=
  ⟨noNegPlane_of_riemannHypothesis, riemannHypothesis_of_noNegPlane_of_farGhost hG⟩

end RH.Door1

#print axioms RH.Door1.Aq_lin3
#print axioms RH.Door1.Bq_lin_left
#print axioms RH.Door1.false_of_noNegPlane_of_ghostAt
#print axioms RH.Door1.pf_of_noNegPlane_of_ghost
#print axioms RH.Door1.ghostApprox_of_negPlane
#print axioms RH.Door1.ghostApprox_of_pf
#print axioms RH.Door1.ghostApprox_iff
#print axioms RH.Door1.Aq_eq_of_level
#print axioms RH.Door1.photonFree_of_noNegPlane_of_farGhost
#print axioms RH.Door1.riemannHypothesis_of_noNegPlane_of_farGhost
#print axioms RH.Door1.noNegPlane_of_riemannHypothesis
#print axioms RH.Door1.riemannHypothesis_iff_noNegPlane_of_farGhost
