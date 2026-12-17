import Mathlib

/-!
# Spherical designs of the glued objects

A finite set `X ⊂ ℚⁿ` of vectors of squared norm `r²` is a spherical `t`-design when every polynomial of degree `≤ t`
has the same average on `X` as on the sphere. Equivalently (the moment form, `IsDesign`): for every `k ≤ t` and every
`u`, `∑_{x ∈ X} (x·u)^k = c(n,k) |X| r^k |u|^k`, with `c(n,k) = (k−1)!!/(n(n+2)⋯(n+k−2))` for even `k` and `0` for odd
`k` (the sphere's moments). Delsarte–Goethals–Seidel give a finite test (`IsDesignDelsarte`): `X` is a `t`-design exactly
when `∑_{x,y ∈ X} C_k^{(n/2−1)}(⟨x,y⟩/r²) = 0` for `1 ≤ k ≤ t`, `C_k^{(λ)}` the Gegenbauer polynomials. That equivalence
is cited, not proved here.

For the 240 roots of `E8` (`e8Roots`, squared norm 2):
- `e8_isDesignDelsarte_seven`: the Gegenbauer sums vanish for `k = 1, …, 7` (the kernel counts the inner products: from
  each root, 1, 56, 126, 56, 1 roots at `⟨x,y⟩ = 2, 1, 0, −1, −2`);
- `e8_not_isDesignDelsarte_eight`: the sum for `k = 8` is `1555200 ≠ 0`;
- `e8_not_isDesign_eight`: in the moment form itself, at `u = e₁`, `∑ x₁⁸ = 57/2` while the sphere gives `30`.
-/

namespace RH.GluedGenus

open Finset

/-- The sphere's moments: the average of `(x·u)^k` over the unit sphere of `ℝⁿ` for a unit vector `u`, namely
`(k−1)!!/(n(n+2)⋯(n+k−2))` for even `k` and `0` for odd `k`. -/
def sphereMoment (n k : ℕ) : ℚ :=
  if k % 2 = 0 then (∏ j ∈ range (k / 2), (2 * j + 1 : ℚ)) / ∏ j ∈ range (k / 2), ((n : ℚ) + 2 * j) else 0

/-- `X` (vectors of squared norm `r2`) is a spherical `t`-design, in the moment form: for every `k ≤ t` and every `u`,
`∑_{x ∈ X} (x·u)^k = sphereMoment n k · |X| · r2^{k/2} · (u·u)^{k/2}`. On the gluing picture it measures how far each
glued object looks like the round sphere. -/
def IsDesign {n : ℕ} (t : ℕ) (r2 : ℚ) (X : Finset (Fin n → ℚ)) : Prop :=
  ∀ k ≤ t, ∀ u : Fin n → ℚ,
    ∑ x ∈ X, (x ⬝ᵥ u) ^ k = sphereMoment n k * X.card * r2 ^ (k / 2) * (u ⬝ᵥ u) ^ (k / 2)

/-- The Gegenbauer polynomial `C_k^{(λ)}(x)`, by `(k+2) C_{k+2} = 2x(k+1+λ) C_{k+1} − (k+2λ) C_k`. -/
def gegenbauer (lam : ℚ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => 2 * lam * x
  | k + 2, x => (2 * x * (k + 1 + lam) * gegenbauer lam (k + 1) x - (k + 2 * lam) * gegenbauer lam k x) / (k + 2)

/-- Delsarte's test, degree by degree: `∑_{x,y ∈ X} C_k^{(n/2−1)}(⟨x,y⟩/r2) = 0` for `1 ≤ k ≤ t`. -/
def IsDesignDelsarte {n : ℕ} (t : ℕ) (r2 : ℚ) (X : Finset (Fin n → ℚ)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ t → ∑ x ∈ X, ∑ y ∈ X, gegenbauer ((n : ℚ) / 2 - 1) k ((x ⬝ᵥ y) / r2) = 0

/-! ## The E8 roots -/

/-- `x = 2v` for `v ∈ E8`: the coordinates of `x` are all even or all odd, and `∑ xᵢ ≡ 0 (mod 4)`. -/
def InE8Dbl (x : Fin 8 → ℤ) : Prop := (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0

instance (x : Fin 8 → ℤ) : Decidable (InE8Dbl x) := by unfold InE8Dbl; infer_instance

/-- The E8 roots in doubled coordinates (`∑ xᵢ² = 8`): 112 of shape `(±2, ±2, 0⁶)` and 128 of shape `(±1)⁸`. -/
def e8RootsDbl : Finset (Fin 8 → ℤ) :=
  ((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8) ∪
  ((Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8)

theorem e8RootsDbl_card : e8RootsDbl.card = 240 := by decide +kernel

/-- Halving the doubled coordinates. -/
def halve (x : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (x i : ℚ) / 2

theorem halve_injective : Function.Injective halve := fun x y h => funext fun i => by
  have := congrFun h i
  simp only [halve] at this
  exact_mod_cast (div_left_inj' (two_ne_zero)).1 this

/-- The 240 roots of `E8`, squared norm 2. -/
def e8Roots : Finset (Fin 8 → ℚ) := e8RootsDbl.image halve

theorem e8Roots_card : e8Roots.card = 240 := by
  rw [e8Roots, card_image_of_injective _ halve_injective, e8RootsDbl_card]

theorem halve_dot (x y : Fin 8 → ℤ) : halve x ⬝ᵥ halve y = ((∑ i, x i * y i : ℤ) : ℚ) / 4 := by
  simp only [halve, dotProduct, Int.cast_sum, Int.cast_mul, sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- From every root the other roots sit at `⟨x,y⟩ = 2, 1, 0, −1, −2` (doubled: `8, 4, 0, −4, −8`), 1, 56, 126, 56, 1 of
them. Kernel enumeration. -/
theorem e8_inner_values : ∀ x ∈ e8RootsDbl, ∀ y ∈ e8RootsDbl,
    (∑ i, x i * y i) ∈ ({8, 4, 0, -4, -8} : Finset ℤ) := by decide +kernel

theorem e8_inner_counts : ∀ x ∈ e8RootsDbl,
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 8).card = 1 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 4).card = 56 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 0).card = 126 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = -4).card = 56 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = -8).card = 1 := by decide +kernel

/-- A sum over a finite set through a function taking values in `V` is the sum over `V` of the fibre sizes. -/
theorem sum_comp_of_mem {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℤ) (F : ℤ → ℚ) (V : Finset ℤ)
    (hV : ∀ a ∈ s, g a ∈ V) : ∑ a ∈ s, F (g a) = ∑ v ∈ V, ((s.filter (g · = v)).card : ℚ) * F v := by
  rw [← sum_fiberwise_of_maps_to hV]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]

/-- The double sum of any function of the inner product over the E8 roots, by the inner-product counts. -/
theorem e8_double_sum (F : ℚ → ℚ) :
    ∑ x ∈ e8Roots, ∑ y ∈ e8Roots, F (x ⬝ᵥ y) =
      240 * (F 2 + 56 * F 1 + 126 * F 0 + 56 * F (-1) + F (-2)) := by
  rw [e8Roots, sum_image fun x _ y _ h => halve_injective h]
  have hrow : ∀ x ∈ e8RootsDbl, ∑ y ∈ e8RootsDbl.image halve, F (halve x ⬝ᵥ y) =
      F 2 + 56 * F 1 + 126 * F 0 + 56 * F (-1) + F (-2) := by
    intro x hx
    rw [sum_image fun a _ b _ h => halve_injective h]
    simp only [halve_dot]
    rw [sum_comp_of_mem e8RootsDbl (fun y => ∑ i, x i * y i) (fun v => F ((v : ℚ) / 4)) _
      (e8_inner_values x hx)]
    obtain ⟨h8, h4, h0, hm4, hm8⟩ := e8_inner_counts x hx
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    rw [h8, h4, h0, hm4, hm8]
    norm_num
    ring
  rw [sum_congr rfl hrow, sum_const, e8RootsDbl_card, nsmul_eq_mul]
  norm_num

/-- **The E8 roots pass Delsarte's test up to degree 7.** -/
theorem e8_isDesignDelsarte_seven : IsDesignDelsarte 7 2 e8Roots := by
  intro k hk1 hk7
  rw [e8_double_sum fun v => gegenbauer ((8 : ℕ) / 2 - 1) k (v / 2)]
  interval_cases k <;> norm_num [gegenbauer]

/-- **The E8 roots fail Delsarte's test in degree 8**: the Gegenbauer sum is `1555200`. -/
theorem e8_not_isDesignDelsarte_eight : ¬ IsDesignDelsarte 8 2 e8Roots := by
  intro h
  have := h 8 (by norm_num) le_rfl
  rw [e8_double_sum fun v => gegenbauer ((8 : ℕ) / 2 - 1) 8 (v / 2)] at this
  norm_num [gegenbauer] at this

/-- `∑_{roots} x₁⁸ = 57/2`: 28 roots `±e₁ ± eⱼ` give 1 each, the 128 roots `(±½)⁸` give `1/256` each. -/
theorem e8_moment_eight_e1 : ∑ x ∈ e8Roots, (x ⬝ᵥ Pi.single 0 1) ^ 8 = 57 / 2 := by
  rw [e8Roots, sum_image fun a _ b _ h => halve_injective h]
  simp only [dotProduct_single, mul_one, halve]
  decide +kernel

/-- **The E8 roots are not an 8-design**, in the moment form: at `u = e₁` the degree-8 moment is `57/2`, the sphere's is
`sphereMoment 8 8 · 240 · 2⁴ = 30`. -/
theorem e8_not_isDesign_eight : ¬ IsDesign 8 2 e8Roots := by
  intro h
  have := h 8 le_rfl (Pi.single 0 1)
  rw [e8_moment_eight_e1, e8Roots_card] at this
  norm_num [sphereMoment, prod_range_succ, dotProduct_single] at this

end RH.GluedGenus

#print axioms RH.GluedGenus.e8RootsDbl_card
#print axioms RH.GluedGenus.e8_inner_values
#print axioms RH.GluedGenus.e8_inner_counts
#print axioms RH.GluedGenus.e8_double_sum
#print axioms RH.GluedGenus.e8_isDesignDelsarte_seven
#print axioms RH.GluedGenus.e8_not_isDesignDelsarte_eight
#print axioms RH.GluedGenus.e8_moment_eight_e1
#print axioms RH.GluedGenus.e8_not_isDesign_eight
