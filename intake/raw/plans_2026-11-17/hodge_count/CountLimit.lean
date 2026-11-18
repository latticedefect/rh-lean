import FarGhost

/-!
The Hodge-index route in count form: the count carried through a limit.

`NoNegPlane y y` at every level is the route's one open input. Here: a symmetric bilinear form has "no negative plane"
if every pair of vectors has a nontrivial combination of nonnegative square; that property is kept by pulling back
along a linear map, it holds for a positive form minus the square of one functional, and it passes to pointwise
limits. So a level whose pole-free form is a pointwise limit, on windows, of forms with no negative plane has the
count, and such limits at every level give Mathlib's `RiemannHypothesis`.

Compile (repository root): `sh intake/raw/plans_2026-11-17/hodge_count/test.sh CountLimit`.
-/

open MeasureTheory Set Filter Topology
open RH.Thesis RH.ConnectWeil

namespace RH.Door1

/-! ### Two windows -/

/-- `Aq` on a combination of two windows. Proof path: the Hodge-index route in count form; it turns the count at a
level into a statement about the three numbers `Aq g`, `Bq g h`, `Aq h`. -/
theorem Aq_comb {y : ℝ} (x : ℝ) {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (a b : ℝ) :
    Aq x (fun w => a * g w + b * h w) = a ^ 2 * Aq x g + 2 * a * b * Bq x g h + b ^ 2 * Aq x h := by
  have h3 := Aq_lin3 x hg hh hh a b 0
  have hfun : (fun w => a * g w + b * h w + 0 * h w) = (fun w => a * g w + b * h w) := by
    funext w; ring
  rw [hfun] at h3
  rw [h3]
  ring

/-! ### Binary forms: negative definite is an open condition -/

/-- A binary form negative on every nonzero vector has negative leading coefficient and positive determinant. Proof
path: the count through a limit; it names the two strict inequalities that survive a small change of the form. -/
theorem negdef_of_forall {A B C : ℝ}
    (h : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 * A + 2 * a * b * B + b ^ 2 * C < 0) :
    A < 0 ∧ 0 < A * C - B ^ 2 := by
  have hA : A < 0 := by
    have h1 := h 1 0 (Or.inl one_ne_zero)
    have e : (1 : ℝ) ^ 2 * A + 2 * 1 * 0 * B + 0 ^ 2 * C = A := by ring
    rw [e] at h1
    exact h1
  refine ⟨hA, ?_⟩
  have h2 := h B (-A) (Or.inr (neg_ne_zero.mpr hA.ne))
  have e : B ^ 2 * A + 2 * B * (-A) * B + (-A) ^ 2 * C = A * (A * C - B ^ 2) := by ring
  rw [e] at h2
  by_contra hc
  push Not at hc
  have h3 : 0 ≤ A * (A * C - B ^ 2) := mul_nonneg_of_nonpos_of_nonpos hA.le hc
  linarith

/-- A binary form with negative leading coefficient and positive determinant is negative on every nonzero vector.
Proof path: the count through a limit; with `negdef_of_forall` it makes "negative plane" an open condition on the
three coefficients. -/
theorem neg_of_negdef {A B C : ℝ} (hA : A < 0) (hdet : 0 < A * C - B ^ 2) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 * A + 2 * a * b * B + b ^ 2 * C < 0 := by
  have key : A * (a ^ 2 * A + 2 * a * b * B + b ^ 2 * C)
      = (a * A + b * B) ^ 2 + b ^ 2 * (A * C - B ^ 2) := by ring
  have pos : 0 < (a * A + b * B) ^ 2 + b ^ 2 * (A * C - B ^ 2) := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        rcases hab with h | h
        · exact h
        · exact absurd hb h
      have hne : a * A ≠ 0 := mul_ne_zero ha hA.ne
      have h1 : 0 < (a * A) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
      have e : (a * A + 0 * B) ^ 2 + (0 : ℝ) ^ 2 * (A * C - B ^ 2) = (a * A) ^ 2 := by ring
      rw [hb, e]
      exact h1
    · have h1 : 0 < b ^ 2 * (A * C - B ^ 2) :=
        mul_pos (lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))) hdet
      have h2 := sq_nonneg (a * A + b * B)
      linarith
  have hAQ : 0 < A * (a ^ 2 * A + 2 * a * b * B + b ^ 2 * C) := by
    rw [key]
    exact pos
  by_contra hQ
  push Not at hQ
  have h3 : 0 ≤ (-A) * (a ^ 2 * A + 2 * a * b * B + b ^ 2 * C) := mul_nonneg (neg_nonneg.mpr hA.le) hQ
  have h4 : (-A) * (a ^ 2 * A + 2 * a * b * B + b ^ 2 * C)
      = -(A * (a ^ 2 * A + 2 * a * b * B + b ^ 2 * C)) := by ring
  rw [h4] at h3
  linarith

/-- If binary forms that each have a nontrivial vector of nonnegative square converge coefficientwise, the limit form
has one too. Proof path: the count through a limit; this is the step where the limit is taken. -/
theorem exists_nonneg_comb_of_tendsto {A B C : ℝ} {Ak Bk Ck : ℕ → ℝ}
    (hA : Tendsto Ak atTop (𝓝 A)) (hB : Tendsto Bk atTop (𝓝 B)) (hC : Tendsto Ck atTop (𝓝 C))
    (hk : ∀ k, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ a ^ 2 * Ak k + 2 * a * b * Bk k + b ^ 2 * Ck k) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ a ^ 2 * A + 2 * a * b * B + b ^ 2 * C := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hAneg, hdet⟩ := negdef_of_forall hcon
  have e1 : ∀ᶠ k in atTop, Ak k < 0 := hA.eventually (Iio_mem_nhds hAneg)
  have e2 : ∀ᶠ k in atTop, 0 < Ak k * Ck k - Bk k ^ 2 :=
    ((hA.mul hC).sub (hB.pow 2)).eventually (Ioi_mem_nhds hdet)
  obtain ⟨k, h1, h2⟩ := (e1.and e2).exists
  obtain ⟨a, b, hab, hnn⟩ := hk k
  exact absurd hnn (not_le.mpr (neg_of_negdef h1 h2 hab))

/-! ### Forms with no negative plane -/

/-- A bilinear form has no negative plane: every two vectors have a nontrivial combination of nonnegative square.
This is "at most one negative direction" for any real vector space, the count that the route asks of the pole-free
Weil form on windows. -/
def NoNegPlaneForm {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ u v : V, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ B (a • u + b • v) (a • u + b • v)

/-- The square of a combination of two vectors under a symmetric bilinear form. Proof path: the count through a
limit; it reduces a form with no negative plane to its three numbers on a pair. -/
theorem bilin_comb {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ u v : V, B u v = B v u) (u v : V) (a b : ℝ) :
    B (a • u + b • v) (a • u + b • v) = a ^ 2 * B u u + 2 * a * b * B u v + b ^ 2 * B v v := by
  have hvu : B v u = B u v := hs v u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hvu]
  ring

/-- The count is pulled back by a linear map: if a form has no negative plane, so has its composition with any
linear map on both sides. Proof path: the count carried from a space where it is known to the windows mapped into
it. -/
theorem NoNegPlaneForm.comp {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ V} (hB : NoNegPlaneForm B) (T : W →ₗ[ℝ] V) :
    NoNegPlaneForm (B.comp T T) := by
  intro u v
  obtain ⟨a, b, hab, h⟩ := hB (T u) (T v)
  refine ⟨a, b, hab, ?_⟩
  rw [LinearMap.BilinForm.comp_apply, map_add, map_smul, map_smul]
  exact h

/-- A form that is nonnegative on every vector, minus the square of one linear functional, has no negative plane.
Proof path: the shape of the pole-free form when the zeros are on the line, a positive sum over the zeros minus the
square of the pole moment; every form of this shape has the count. -/
theorem noNegPlaneForm_of_psd_sub_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearMap.BilinForm ℝ V) (ℓ : V →ₗ[ℝ] ℝ) (hP : ∀ w : V, 0 ≤ P w w)
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ u v : V, B u v = P u v - ℓ u * ℓ v) :
    NoNegPlaneForm B := by
  intro u v
  have key : ∀ a b : ℝ, a * ℓ u + b * ℓ v = 0 → 0 ≤ B (a • u + b • v) (a • u + b • v) := by
    intro a b hab
    have hl : ℓ (a • u + b • v) = 0 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact hab
    rw [hB, hl, mul_zero, sub_zero]
    exact hP _
  by_cases hv : ℓ v = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, key 0 1 (by rw [hv]; ring)⟩
  · exact ⟨ℓ v, -ℓ u, Or.inl hv, key (ℓ v) (-ℓ u) (by ring)⟩

/-! ### The door -/

/-- The count through a limit. If symmetric bilinear forms on functions, each with no negative plane, converge to
`Bq x` on every pair of windows of level `y`, then the windows of level `y` carry no negative plane for the pole-free
form at cut `x`. Proof path: the Hodge-index route in count form; it carries the count from forms where it is known
to the Weil form. -/
theorem noNegPlane_of_limit {x y : ℝ} (Qk : ℕ → LinearMap.BilinForm ℝ (ℝ → ℝ))
    (hsymm : ∀ k (u v : ℝ → ℝ), Qk k u v = Qk k v u)
    (hcount : ∀ k, NoNegPlaneForm (Qk k))
    (hlim : ∀ g h : ℝ → ℝ, IsWindow y g → IsWindow y h →
      Tendsto (fun k => Qk k g h) atTop (𝓝 (Bq x g h))) :
    NoNegPlane x y := by
  intro g h hg hh
  have hA : Tendsto (fun k => Qk k g g) atTop (𝓝 (Aq x g)) := hlim g g hg hg
  have hB : Tendsto (fun k => Qk k g h) atTop (𝓝 (Bq x g h)) := hlim g h hg hh
  have hC : Tendsto (fun k => Qk k h h) atTop (𝓝 (Aq x h)) := hlim h h hh hh
  have hk : ∀ k, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ a ^ 2 * Qk k g g + 2 * a * b * Qk k g h + b ^ 2 * Qk k h h := by
    intro k
    obtain ⟨a, b, hab, hnn⟩ := hcount k g h
    refine ⟨a, b, hab, ?_⟩
    rw [bilin_comb (Qk k) (hsymm k) g h a b] at hnn
    exact hnn
  obtain ⟨a, b, hab, hnn⟩ := exists_nonneg_comb_of_tendsto hA hB hC hk
  refine ⟨a, b, hab, ?_⟩
  rw [Aq_comb x hg hh a b]
  exact hnn

/-- Mathlib's `RiemannHypothesis` from the count in the limit: at every level `y > 1`, symmetric bilinear forms with
no negative plane that converge to the pole-free form on the windows of that level. Proof path: the Hodge-index route
in count form; its open input, the count on windows, is replaced by a count on approximating forms and a limit. -/
theorem riemannHypothesis_of_count_limit
    (H : ∀ y : ℝ, 1 < y → ∃ Qk : ℕ → LinearMap.BilinForm ℝ (ℝ → ℝ),
      (∀ k (u v : ℝ → ℝ), Qk k u v = Qk k v u) ∧ (∀ k, NoNegPlaneForm (Qk k)) ∧
      ∀ g h : ℝ → ℝ, IsWindow y g → IsWindow y h →
        Tendsto (fun k => Qk k g h) atTop (𝓝 (Bq y g h))) :
    _root_.RiemannHypothesis := by
  apply riemannHypothesis_of_noNegPlane
  intro y hy
  obtain ⟨Qk, hs, hc, hl⟩ := H y hy
  exact noNegPlane_of_limit Qk hs hc hl

/-- Mathlib's `RiemannHypothesis` from a spectrum in the limit: at every level `y > 1`, forms `P_k - ℓ_k ⊗ ℓ_k`, with
`P_k` symmetric and nonnegative on every vector and `ℓ_k` one linear functional, that converge to the pole-free form
on the windows of that level. Proof path: the Hodge-index route in count form; the approximating forms are a positive
part with one subtracted square, the shape the zeros on the line and the pole give. -/
theorem riemannHypothesis_of_spectrum_limit
    (H : ∀ y : ℝ, 1 < y →
      ∃ (Qk Pk : ℕ → LinearMap.BilinForm ℝ (ℝ → ℝ)) (ℓk : ℕ → ((ℝ → ℝ) →ₗ[ℝ] ℝ)),
        (∀ k (u v : ℝ → ℝ), Pk k u v = Pk k v u) ∧ (∀ k (w : ℝ → ℝ), 0 ≤ Pk k w w) ∧
        (∀ k (u v : ℝ → ℝ), Qk k u v = Pk k u v - ℓk k u * ℓk k v) ∧
        ∀ g h : ℝ → ℝ, IsWindow y g → IsWindow y h →
          Tendsto (fun k => Qk k g h) atTop (𝓝 (Bq y g h))) :
    _root_.RiemannHypothesis := by
  apply riemannHypothesis_of_count_limit
  intro y hy
  obtain ⟨Qk, Pk, ℓk, hs, hp, hq, hl⟩ := H y hy
  refine ⟨Qk, ?_, ?_, hl⟩
  · intro k u v
    rw [hq, hq, hs k u v, mul_comm]
  · intro k
    exact noNegPlaneForm_of_psd_sub_sq (Pk k) (ℓk k) (hp k) (Qk k) (hq k)

end RH.Door1

#print axioms RH.Door1.Aq_comb
#print axioms RH.Door1.exists_nonneg_comb_of_tendsto
#print axioms RH.Door1.NoNegPlaneForm.comp
#print axioms RH.Door1.noNegPlaneForm_of_psd_sub_sq
#print axioms RH.Door1.noNegPlane_of_limit
#print axioms RH.Door1.riemannHypothesis_of_count_limit
#print axioms RH.Door1.riemannHypothesis_of_spectrum_limit
