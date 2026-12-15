import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec14.FreyStitch.Conductor
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke
import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.FLT.Theorems.Thm_TateCurve_pointX_inv
import Vendor.FLT.Theorems.Thm_TateCurve_pointY_inv
import Vendor.FLT.Theorems.Thm_TateCurve_nodal_xfun_yfun

/-!
# The Frey curve collapses to a node at the primes of `abc`

Tom, 2026-12-14: "so it looks to me that frey curve on abc is like have the frobiense as dimensional collpase and then
it creates the galois oribits", "so its like a inversion twist", "Yes, build it".

At an odd prime `p ∣ ABC` (`A, B` coprime, `C = A + B`) the Frey curve `E_{A,B} : y² = x(x − A)(x + B)` reduces to a
node. Its smooth points are the multiplicative group (split) or the norm-one torus (non-split), and the curve's own
`P ↦ −P` becomes `u ↦ u⁻¹`. At `p ∤ 2ABC` the curve has good reduction and its Frobenius pair is on the spin circle.

* **The node** (`frey_roots`, `freyAB_Δ_eq_zero`, `freyAB_c₄_ne_zero`, `freyAB_node`, `frey_node_mod_p`): exactly
  two of `0, A, −B` meet mod `p`, `Δ ≡ 0`, `c₄` is a unit, `(freyR, 0)` is the one singular point.
* **The standard node** (`freyAB_variableChange`, `freyC_eq`): `x = x' + freyR` gives `y² = x²(x + c)` with
  `c = B, −A, A` (`p ∣ A, B, C`), uniformly `c = (B − A)(2A + B)(A + 2B)/(2(A² + AB + B²))`.
* **Smooth points** (`tEquiv`, `card_point`, `card_freyAB`): `t = y/x` puts them in bijection with `{∞} ∪ {t² ≠ c}`,
  so `#E_ns(K) = |K| − χ(c)`; over `𝔽_{pᵐ}` this is `pᵐ − εᵐ` (`quadraticChar_map`, `card_frey_tower`).
* **The group law** (`tOf_add`): Mathlib's chord-tangent addition reads `t₁ ⋆ t₂ = (t₁t₂ + c)/(t₁ + t₂)`.
* **The inversion twist** (`toUnits`, `uOf_add`, `uOf_neg`, `x_eq_of_uOf`): for `c = s²`, `u = (t − s)/(t + s)` is a
  group isomorphism onto `Kˣ`; `−P` is `t ↦ −t`, which is `u ↦ u⁻¹`; `x = 4c/(u + u⁻¹ − 2)`.
* **The torus** (`torus_equiv`, `freyAB_nonsplit_torus`): for `c` a non-square, the same map with `s = √c` in an
  extension `L` is a group isomorphism onto `μ_{q+1}(L)`, the norm-one elements.
* **Frobenius on the axis** (`apOfModel_frey_bad`, `ap_with_node_eq`): counting the node, `a_p = ε`. The FLT tree's
  `apOfModel` counts Mathlib's `Point`, which leaves the node out, and so reads `1 + ε`.
* **Mathlib's reduction types** (`isMinimal_of_c₄`, `frey_hasMultiplicativeReduction`, `frey_split_iff`,
  `frey_localPolynomial`, `frey_padic`): over `ℚ_p`, `E_{A,B}` is `HasMultiplicativeReduction`, split exactly when
  `ε = 1`, and its `localPolynomial` is `1 − εT`.
* **Conductor** (`frey_conductorExponent_bad`, `frey_conductorExponent_good`): Alpöge's exponent is `1` at odd
  `p ∣ ABC` and `0` at odd `p ∤ ABC`.
* **The switch** (`frey_switch`): both sides in one theorem; the good side through P2M's Hasse theorem
  (`WeilConjectures.hasse_elliptic_curve`, via `RH.FreyStitch.freyAB_spin_circle`).
* **The axis pair** (`axis_factor`, `lucasV_axis`, `split_pair_vacuum`): `(1 − εT)(1 − εpT) = 1 − ε(p + 1)T + pT²`;
  the split pair `(1, p)` is the record's vacuum (`lucasV_vacuum`), the boost `p + 1 = 2√p cosh η`, the Kerr photon,
  and the Hawking–Page pair of horizons `ρ = 1, 1/p`.
* **The Tate curve** (`kloostermanCurve_zero`, `cayley_eq_tate`, `tate_inversion`, `nsmul_eq_zero_iff`): at `c = 1/4`
  the Cayley coordinate is the Tate parameter at `q = 0` (`TateCurve.xfun`, `yfun`); `u ↦ u⁻¹` is `−P` both at
  `q = 0` and on the FLT tree's Tate curve (`TateCurve.pointX_inv`, `pointY_inv`); the `n`-torsion of the split node
  is `μ_n`.

Cited, not proved here: the second `ℓ`-adic eigenvalue `εp` of Frobenius at `p ∣ ABC` (Tate's uniformisation of
`E/ℚ_p` and the Galois module `0 → ℤ_ℓ(1) ⊗ χ → T_ℓE → ℤ_ℓ ⊗ χ → 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WeierstrassCurve WeierstrassCurve.Affine

namespace RH.FreyCollapse

section Node

variable {K : Type*} [Field K]

/-- The standard node `y² = x²(x + c)`: `a₂ = c`, every other coefficient `0`. -/
def nodal (c : K) : WeierstrassCurve K := ⟨0, c, 0, 0, 0⟩

theorem nodal_Δ (c : K) : (nodal c).Δ = 0 := by
  simp only [nodal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem nodal_c₄ (c : K) : (nodal c).c₄ = 16 * c ^ 2 := by
  simp only [nodal, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem nodal_equation {c x y : K} : (nodal c).toAffine.Equation x y ↔ y ^ 2 = x ^ 2 * (x + c) := by
  rw [equation_iff]
  simp only [nodal]
  constructor <;> intro h <;> linear_combination h

theorem nodal_nonsingular_iff (hK : ringChar K ≠ 2) {c x y : K} (hc : c ≠ 0) :
    (nodal c).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 2 * (x + c) ∧ x ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  rw [nonsingular_iff, nodal_equation]
  simp only [nodal]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, fun hx => ?_⟩
    subst hx
    have hy : y = 0 := by simpa using he
    subst hy
    simp at hn
  · rintro ⟨he, hx⟩
    refine ⟨he, ?_⟩
    by_cases hy : y = 0
    · left
      subst hy
      have : x + c = 0 := by
        have : x ^ 2 * (x + c) = 0 := by rw [← he]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hx
        · exact h
      have hxc : x = -c := by linear_combination this
      subst hxc
      intro h
      apply hc
      have : c ^ 2 = 0 := by linear_combination -h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · right
      intro h
      apply hy
      have : 2 * y = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2

/-- The node `(0, 0)` lies on the curve and is singular. -/
theorem nodal_node (c : K) : (nodal c).toAffine.Equation 0 0 ∧ ¬ (nodal c).toAffine.Nonsingular 0 0 := by
  refine ⟨nodal_equation.mpr (by ring), fun h => ?_⟩
  rw [nonsingular_iff] at h
  simp [nodal] at h

variable (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0)
include hK hc

/-- The point of parameter `t`, `t² ≠ c`: `x = t² − c`, `y = t(t² − c)`, on the line `y = tx` through the node. -/
theorem nonsingular_param {t : K} (ht : t ^ 2 ≠ c) :
    (nodal c).toAffine.Nonsingular (t ^ 2 - c) (t * (t ^ 2 - c)) :=
  (nodal_nonsingular_iff hK hc).mpr ⟨by ring, sub_ne_zero.mpr ht⟩

/-- On a smooth point, `t = y/x` has `t² = x + c`. -/
theorem sq_div_eq {x y : K} (h : (nodal c).toAffine.Nonsingular x y) : (y / x) ^ 2 = x + c := by
  obtain ⟨he, hx⟩ := (nodal_nonsingular_iff hK hc).mp h
  rw [div_pow, he]
  field_simp

theorem sq_div_ne {x y : K} (h : (nodal c).toAffine.Nonsingular x y) : (y / x) ^ 2 ≠ c := by
  rw [sq_div_eq hK hc h]
  intro h'
  exact ((nodal_nonsingular_iff hK hc).mp h).2 (by linear_combination h')

omit hK hc in
theorem some_eq_some {W : WeierstrassCurve K} {x₁ y₁ x₂ y₂ : K} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (Point.some x₁ y₁ h₁ : W.toAffine.Point) = Point.some x₂ y₂ h₂ := by
  subst hx hy; rfl

/-- **The smooth points of the node are the line minus the two tangent slopes.** `P ↦ t = y/x` is a bijection from
the smooth points of `y² = x²(x + c)` (the point at infinity included) to `{∞} ∪ {t : t² ≠ c}`. -/
noncomputable def tEquiv : (nodal c).toAffine.Point ≃ Option {t : K // t ^ 2 ≠ c} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨y / x, sq_div_ne hK hc h⟩
  invFun o := match o with
    | none => .zero
    | some t => .some _ _ (nonsingular_param hK hc t.2)
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · have hx := ((nodal_nonsingular_iff hK hc).mp h).2
      have hsq := sq_div_eq hK hc h
      have hX : (y / x) ^ 2 - c = x := by rw [hsq]; ring
      refine some_eq_some hX ?_
      rw [hX]; field_simp
  right_inv o := by
    rcases o with _ | ⟨t, ht⟩
    · rfl
    · have : t ^ 2 - c ≠ 0 := sub_ne_zero.mpr ht
      simp only [Option.some.injEq, Subtype.mk.injEq]
      field_simp

/-- **#E_ns(K) = |K| − χ(c)** over a finite field of odd characteristic: `|K| − 1` when `c` is a square (split, the
multiplicative group), `|K| + 1` when it is not (non-split, the norm-one torus). The point at infinity is counted; the
node is not (Mathlib's `Point` is the smooth points). -/
theorem card_point [Fintype K] [DecidableEq K] :
    (Nat.card (nodal c).toAffine.Point : ℤ) = Fintype.card K - quadraticChar K c := by
  rw [Nat.card_congr (tEquiv hK hc), Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have h := quadraticChar_card_sqrts hK c
  rw [Set.toFinset_card] at h
  have hle : Fintype.card {t : K // t ^ 2 = c} ≤ Fintype.card K := Fintype.card_subtype_le _
  push_cast [hle]
  have : (Fintype.card {t : K // t ^ 2 = c} : ℤ) = quadraticChar K c + 1 := by
    rw [← h]; rfl
  linarith

/-- The smooth point of parameter `t`. -/
noncomputable def param {t : K} (ht : t ^ 2 ≠ c) : (nodal c).toAffine.Point :=
  .some _ _ (nonsingular_param hK hc ht)

omit hK hc in
/-- The torus law on `{∞} ∪ K`: `t₁ ⋆ t₂ = (t₁t₂ + c)/(t₁ + t₂)`, `∞` the identity, `t ⋆ (−t) = ∞`. -/
def tLaw [DecidableEq K] (c : K) : Option K → Option K → Option K
  | none, b => b
  | some a, none => some a
  | some a, some b => if a + b = 0 then none else some ((a * b + c) / (a + b))

omit hK hc in
/-- The parameter `t = y/x` of a smooth point, `∞` at the point at infinity. -/
def tOf {c : K} : (nodal c).toAffine.Point → Option K
  | .zero => none
  | .some x y _ => some (y / x)

omit hK hc in
theorem tLaw_param_ne {t₁ t₂ : K} (ht₁ : t₁ ^ 2 ≠ c) (ht₂ : t₂ ^ 2 ≠ c) (hS : t₁ + t₂ ≠ 0) :
    ((t₁ * t₂ + c) / (t₁ + t₂)) ^ 2 ≠ c := by
  rw [div_pow, Ne, div_eq_iff (pow_ne_zero 2 hS)]
  intro h
  have : (t₁ ^ 2 - c) * (t₂ ^ 2 - c) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact ht₁ (by linear_combination h')
  · exact ht₂ (by linear_combination h')

/-- **The chord law of the node in the parameter `t`.** The slope of the chord (or tangent) through the points of
parameters `t₁, t₂` with `t₁ + t₂ ≠ 0` is `(t₁² + t₁t₂ + t₂² − c)/(t₁ + t₂)`. -/
theorem slope_param [DecidableEq K] {t₁ t₂ : K} (ht₁ : t₁ ^ 2 ≠ c) (hS : t₁ + t₂ ≠ 0) :
    (nodal c).toAffine.slope (t₁ ^ 2 - c) (t₂ ^ 2 - c) (t₁ * (t₁ ^ 2 - c)) (t₂ * (t₂ ^ 2 - c)) =
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - c) / (t₁ + t₂) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have hx₁ : t₁ ^ 2 - c ≠ 0 := sub_ne_zero.mpr ht₁
  by_cases hx : t₁ ^ 2 - c = t₂ ^ 2 - c
  · have ht : t₁ = t₂ := by
      have : (t₁ - t₂) * (t₁ + t₂) = 0 := by linear_combination hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hS)
    subst ht
    have ht0 : t₁ ≠ 0 := by
      intro h0; apply hS; rw [h0]; ring
    have hy : t₁ * (t₁ ^ 2 - c) ≠ (nodal c).toAffine.negY (t₁ ^ 2 - c) (t₁ * (t₁ ^ 2 - c)) := by
      simp only [negY, nodal]
      intro h
      have : 2 * t₁ * (t₁ ^ 2 - c) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact h2 h''
        · exact ht0 h''
      · exact hx₁ h'
    rw [slope_of_Y_ne rfl hy]
    have hden : t₁ * (t₁ ^ 2 - c) - (nodal c).toAffine.negY (t₁ ^ 2 - c) (t₁ * (t₁ ^ 2 - c)) =
        2 * t₁ * (t₁ ^ 2 - c) := by
      simp only [negY, nodal]; ring
    have hnum : 3 * (t₁ ^ 2 - c) ^ 2 + 2 * (nodal c).toAffine.a₂ * (t₁ ^ 2 - c) + (nodal c).toAffine.a₄ -
        (nodal c).toAffine.a₁ * (t₁ * (t₁ ^ 2 - c)) = (t₁ ^ 2 - c) * (3 * t₁ ^ 2 - c) := by
      simp only [nodal]; ring
    rw [hden, hnum, div_eq_div_iff (mul_ne_zero (mul_ne_zero h2 ht0) hx₁) hS]
    ring
  · rw [slope_of_X_ne hx]
    have hd : t₁ - t₂ ≠ 0 := by
      intro h; apply hx; rw [sub_eq_zero.mp h]
    have : t₁ ^ 2 - c - (t₂ ^ 2 - c) = (t₁ - t₂) * (t₁ + t₂) := by ring
    rw [this]
    field_simp
    ring

/-- **The group law of the node in the parameter `t`** (Mathlib's chord-tangent addition): the points of parameters
`t₁, t₂` add to `∞` when `t₁ + t₂ = 0`, and otherwise to the point of parameter `(t₁t₂ + c)/(t₁ + t₂)`. -/
theorem param_add [DecidableEq K] {t₁ t₂ : K} (ht₁ : t₁ ^ 2 ≠ c) (ht₂ : t₂ ^ 2 ≠ c) (hS : t₁ + t₂ ≠ 0) :
    param hK hc ht₁ + param hK hc ht₂ = param hK hc (tLaw_param_ne ht₁ ht₂ hS) := by
  have hx₁ : t₁ ^ 2 - c ≠ 0 := sub_ne_zero.mpr ht₁
  have hxy : ¬((t₁ ^ 2 - c) = (t₂ ^ 2 - c) ∧
      t₁ * (t₁ ^ 2 - c) = (nodal c).toAffine.negY (t₂ ^ 2 - c) (t₂ * (t₂ ^ 2 - c))) := by
    rintro ⟨hx, hy⟩
    simp only [negY, nodal] at hy
    rw [← hx] at hy
    have : (t₁ + t₂) * (t₁ ^ 2 - c) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp this with h | h
    · exact hS h
    · exact hx₁ h
  simp only [param]
  rw [Point.add_some hxy]
  have hsl := slope_param hK hc ht₁ hS
  have hX : (nodal c).toAffine.addX (t₁ ^ 2 - c) (t₂ ^ 2 - c)
      ((nodal c).toAffine.slope (t₁ ^ 2 - c) (t₂ ^ 2 - c) (t₁ * (t₁ ^ 2 - c)) (t₂ * (t₂ ^ 2 - c))) =
      ((t₁ * t₂ + c) / (t₁ + t₂)) ^ 2 - c := by
    rw [hsl]
    simp only [addX, nodal]
    field_simp
    ring
  refine some_eq_some hX ?_
  simp only [addY, negY, negAddY]
  rw [hX, hsl]
  simp only [nodal]
  field_simp
  ring

theorem param_add_neg [DecidableEq K] {t₁ t₂ : K} (ht₁ : t₁ ^ 2 ≠ c) (ht₂ : t₂ ^ 2 ≠ c) (hS : t₁ + t₂ = 0) :
    param hK hc ht₁ + param hK hc ht₂ = 0 := by
  have ht₂' : t₂ = -t₁ := by linear_combination hS
  subst ht₂'
  simp only [param]
  refine Point.add_of_Y_eq (by ring) ?_
  simp only [negY, nodal]
  ring

/-- Every smooth affine point is the point of its own parameter. -/
theorem some_eq_param {x y : K} (h : (nodal c).toAffine.Nonsingular x y) :
    (Point.some x y h : (nodal c).toAffine.Point) = param hK hc (sq_div_ne hK hc h) :=
  ((tEquiv hK hc).left_inv (.some x y h)).symm

theorem tOf_param {t : K} (ht : t ^ 2 ≠ c) : tOf (param hK hc ht) = some t := by
  have : t ^ 2 - c ≠ 0 := sub_ne_zero.mpr ht
  simp only [param, tOf, Option.some.injEq]
  field_simp

theorem tOf_injective : Function.Injective (tOf (c := c)) := by
  intro P Q h
  have hP : ∀ P : (nodal c).toAffine.Point, (tEquiv hK hc P).map Subtype.val = tOf P := by
    rintro (_ | ⟨x, y, h⟩) <;> rfl
  apply (tEquiv hK hc).injective
  rw [← hP, ← hP] at h
  exact Option.map_injective Subtype.val_injective h

/-- **The group law of the smooth part of the node is the torus law** `t₁ ⋆ t₂ = (t₁t₂ + c)/(t₁ + t₂)`: for all
smooth points `P, Q`, `t(P + Q) = t(P) ⋆ t(Q)`. -/
theorem tOf_add [DecidableEq K] (P Q : (nodal c).toAffine.Point) :
    tOf (P + Q) = tLaw c (tOf P) (tOf Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  rw [some_eq_param hK hc h₁, some_eq_param hK hc h₂, tOf_param, tOf_param]
  by_cases hS : y₁ / x₁ + y₂ / x₂ = 0
  · rw [param_add_neg hK hc _ _ hS]
    simp [tLaw, hS, tOf]
  · rw [param_add hK hc _ _ hS, tOf_param]
    simp [tLaw, hS]

omit hK hc in
/-- **Inversion is `t ↦ −t`**: `t(−P) = −t(P)`. -/
theorem tOf_neg (P : (nodal c).toAffine.Point) : tOf (-P) = (tOf P).map Neg.neg := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Point.neg_some]
    simp only [tOf, negY, nodal, Option.map_some, Option.some.injEq]
    ring

end Node

/-! ## The split case: the inversion twist `u = (t − s)/(t + s)` onto `Kˣ` -/

section Split

variable {K : Type*} [Field K] (hK : ringChar K ≠ 2) {s : K} (hs : s ≠ 0)

/-- The Cayley map of the split node, `t ↦ u = (t − s)/(t + s)`, `∞ ↦ 1`. -/
def cayley (s : K) : Option K → K
  | none => 1
  | some t => (t - s) / (t + s)

/-- `u(P)`: the multiplicative coordinate of a smooth point of `y² = x²(x + s²)`. -/
def uOf (s : K) (P : (nodal (s ^ 2)).toAffine.Point) : K := cayley s (tOf P)

/-- The parameters that occur: `∞`, or `t` with `t² ≠ s²`. -/
def Valid (s : K) (o : Option K) : Prop := ∀ t, o = some t → t ^ 2 ≠ s ^ 2

include hK hs

theorem valid_tOf (P : (nodal (s ^ 2)).toAffine.Point) : Valid s (tOf P) := by
  rcases P with _ | ⟨x, y, h⟩
  · intro t ht; cases ht
  · intro t ht
    simp only [tOf, Option.some.injEq] at ht
    subst ht
    exact sq_div_ne hK (pow_ne_zero 2 hs) h

omit hK hs in
theorem add_ne_of_sq_ne {t : K} (ht : t ^ 2 ≠ s ^ 2) : t + s ≠ 0 := by
  intro h; apply ht; rw [show t = -s by linear_combination h]; ring

omit hK hs in
theorem sub_ne_of_sq_ne {t : K} (ht : t ^ 2 ≠ s ^ 2) : t - s ≠ 0 := by
  intro h; apply ht; rw [show t = s by linear_combination h]

omit hK hs in
theorem cayley_ne_zero {o : Option K} (ho : Valid s o) : cayley s o ≠ 0 := by
  rcases o with _ | t
  · exact one_ne_zero
  · have ht := ho t rfl
    exact div_ne_zero (sub_ne_of_sq_ne ht) (add_ne_of_sq_ne ht)

theorem uOf_ne_zero (P : (nodal (s ^ 2)).toAffine.Point) : uOf s P ≠ 0 :=
  cayley_ne_zero (valid_tOf hK hs P)

omit hK hs in
/-- **The Cayley map turns the torus law into multiplication**: `u(t₁ ⋆ t₂) = u(t₁) u(t₂)`. -/
theorem cayley_tLaw [DecidableEq K] {a b : Option K} (ha : Valid s a) (hb : Valid s b) :
    cayley s (tLaw (s ^ 2) a b) = cayley s a * cayley s b := by
  rcases a with _ | a
  · simp [tLaw, cayley]
  rcases b with _ | b
  · simp [tLaw, cayley]
  have ha' := ha a rfl
  have hb' := hb b rfl
  have h1 := add_ne_of_sq_ne ha'
  have h2 := sub_ne_of_sq_ne ha'
  have h3 := add_ne_of_sq_ne hb'
  have h4 := sub_ne_of_sq_ne hb'
  by_cases hS : a + b = 0
  · have hb : b = -a := by linear_combination hS
    subst hb
    simp only [tLaw, hS, if_true, cayley]
    have h3' : -a + s ≠ 0 := by intro h; apply h2; linear_combination -h
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h1 h3')]
    ring
  · simp only [tLaw, hS, if_false, cayley]
    have hnum : (a * b + s ^ 2) / (a + b) - s = (a - s) * (b - s) / (a + b) := by
      field_simp; ring
    have hden : (a * b + s ^ 2) / (a + b) + s = (a + s) * (b + s) / (a + b) := by
      field_simp; ring
    rw [hnum, hden, div_mul_div_comm, div_div_div_cancel_right₀ hS]

/-- **`u` is a homomorphism**: `u(P + Q) = u(P) u(Q)` for Mathlib's chord-tangent addition. -/
theorem uOf_add [DecidableEq K] (P Q : (nodal (s ^ 2)).toAffine.Point) :
    uOf s (P + Q) = uOf s P * uOf s Q := by
  simp only [uOf]
  rw [tOf_add hK (pow_ne_zero 2 hs)]
  exact cayley_tLaw (valid_tOf hK hs P) (valid_tOf hK hs Q)

/-- **The inversion twist**: `−P` is `t ↦ −t`, which is `u ↦ u⁻¹`. -/
theorem uOf_neg (P : (nodal (s ^ 2)).toAffine.Point) : uOf s (-P) = (uOf s P)⁻¹ := by
  simp only [uOf]
  rw [tOf_neg]
  rcases P with _ | ⟨x, y, h⟩
  · simp [tOf, cayley]
  · have ht := valid_tOf hK hs (.some x y h) (y / x) rfl
    have h1 := add_ne_of_sq_ne ht
    have h2 := sub_ne_of_sq_ne ht
    simp only [tOf, Option.map_some, cayley, inv_div]
    rw [div_eq_div_iff (by intro h; apply h2; linear_combination -h) h2]
    ring

theorem uOf_injective : Function.Injective (uOf (s := s)) := by
  intro P Q h
  apply tOf_injective hK (pow_ne_zero 2 hs)
  have hP := valid_tOf hK hs P
  have hQ := valid_tOf hK hs Q
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  simp only [uOf] at h
  revert hP hQ h
  generalize tOf P = a
  generalize tOf Q = b
  intro h hP hQ
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso
    have hb := hQ b rfl
    simp only [cayley] at h
    rw [eq_div_iff (add_ne_of_sq_ne hb)] at h
    exact mul_ne_zero h2 hs (by linear_combination h)
  · exfalso
    have ha := hP a rfl
    simp only [cayley] at h
    rw [div_eq_iff (add_ne_of_sq_ne ha)] at h
    exact mul_ne_zero h2 hs (by linear_combination -h)
  · have ha := hP a rfl
    have hb := hQ b rfl
    simp only [cayley] at h
    rw [div_eq_div_iff (add_ne_of_sq_ne ha) (add_ne_of_sq_ne hb)] at h
    have : (2 * s) * (a - b) = 0 := by linear_combination h
    rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs))]

theorem uOf_surjective (u : K) (hu : u ≠ 0) : ∃ P : (nodal (s ^ 2)).toAffine.Point, uOf s P = u := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  by_cases h1 : u = 1
  · exact ⟨0, by rw [h1]; rfl⟩
  have h1' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  set t := s * (1 + u) / (1 - u) with ht
  have htt : t ^ 2 ≠ s ^ 2 := by
    rw [ht, div_pow, Ne, div_eq_iff (pow_ne_zero 2 h1')]
    intro h
    have : s ^ 2 * (2 * 2) * u = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'')
      · exact h2 (by simpa using mul_self_eq_zero.mp h'')
    · exact hu h'
  refine ⟨param hK (pow_ne_zero 2 hs) htt, ?_⟩
  simp only [uOf]
  rw [tOf_param]
  simp only [cayley, ht]
  have hd : s * (1 + u) / (1 - u) + s ≠ 0 := add_ne_of_sq_ne htt
  rw [div_eq_iff hd]
  field_simp
  ring

/-- The Cayley map `P ↦ u(P)` as an additive homomorphism into `Additive Kˣ`. -/
noncomputable def toUnitsHom [DecidableEq K] : (nodal (s ^ 2)).toAffine.Point →+ Additive Kˣ where
  toFun P := Additive.ofMul (Units.mk0 (uOf s P) (uOf_ne_zero hK hs P))
  map_zero' := by
    apply Additive.toMul.injective
    ext; rfl
  map_add' P Q := by
    apply Additive.toMul.injective
    ext
    simp [uOf_add hK hs]

/-- **The smooth part of the split node is the multiplicative group.** `P ↦ u(P)` is a group isomorphism from the
smooth points of `y² = x²(x + s²)` (Mathlib's `Point`, with Mathlib's chord-tangent addition) onto `Kˣ`. -/
noncomputable def toUnits [DecidableEq K] : (nodal (s ^ 2)).toAffine.Point ≃+ Additive Kˣ :=
  AddEquiv.ofBijective (toUnitsHom hK hs)
    ⟨fun P Q h => uOf_injective hK hs (by
        have := congrArg (fun z => ((Additive.toMul z : Kˣ) : K)) h
        simpa [toUnitsHom] using this),
      fun z => by
        obtain ⟨P, hP⟩ := uOf_surjective hK hs ((Additive.toMul z : Kˣ) : K) (Units.ne_zero _)
        refine ⟨P, ?_⟩
        apply Additive.toMul.injective
        ext
        simpa [toUnitsHom] using hP⟩

theorem toUnits_apply [DecidableEq K] (P : (nodal (s ^ 2)).toAffine.Point) :
    ((Additive.toMul (toUnits hK hs P) : Kˣ) : K) = uOf s P := by
  simp [toUnits, toUnitsHom]

/-- **The Weierstrass `x` depends only on `u + u⁻¹`**: on a smooth affine point, `u ≠ 1` and
`x = 4c/(u + u⁻¹ − 2)`, `c = s²`. So `P` and `−P` (`u` and `u⁻¹`) share `x`. -/
theorem x_eq_of_uOf {x y : K} (h : (nodal (s ^ 2)).toAffine.Nonsingular x y) :
    uOf s (.some x y h) ≠ 1 ∧
      x = 4 * s ^ 2 / (uOf s (.some x y h) + (uOf s (.some x y h))⁻¹ - 2) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have ht := valid_tOf hK hs (.some x y h) (y / x) rfl
  have hX : x = (y / x) ^ 2 - s ^ 2 := by rw [sq_div_eq hK (pow_ne_zero 2 hs) h]; ring
  have h1 := add_ne_of_sq_ne ht
  have h3 := sub_ne_of_sq_ne ht
  simp only [uOf, tOf, cayley]
  generalize y / x = t at hX ht h1 h3
  subst hX
  refine ⟨fun h' => ?_, ?_⟩
  · rw [div_eq_one_iff_eq h1] at h'
    exact mul_ne_zero h2 hs (by linear_combination -h')
  · have hd : (t - s) / (t + s) + ((t - s) / (t + s))⁻¹ - 2 = 4 * s ^ 2 / ((t - s) * (t + s)) := by
      field_simp; ring
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    rw [hd]
    field_simp
    ring

end Split

/-! ## The node at `(r, 0)` and the translation `x ↦ x − r` -/

section Translate

variable {K : Type*} [Field K]

/-- The node at `(r, 0)`: `y² = (x − r)²(x − r + c)`. -/
def nodalAt (r c : K) : WeierstrassCurve K := ⟨0, c - 3 * r, 0, 3 * r ^ 2 - 2 * r * c, r ^ 2 * c - r ^ 3⟩

/-- **Translating the node to the origin**: the change of variables `x = x' + r` takes `nodalAt r c` to `nodal c`. -/
theorem variableChange_nodalAt (r c : K) : (⟨1, r, 0, 0⟩ : VariableChange K) • nodalAt r c = nodal c := by
  ext <;> simp [variableChange_def, nodalAt, nodal] <;> ring

theorem nodalAt_equation {r c x y : K} :
    (nodalAt r c).toAffine.Equation x y ↔ (nodal c).toAffine.Equation (x - r) y := by
  rw [nodal_equation, equation_iff]
  simp only [nodalAt]
  constructor <;> intro h <;> linear_combination h

theorem nodalAt_nonsingular {r c x y : K} :
    (nodalAt r c).toAffine.Nonsingular x y ↔ (nodal c).toAffine.Nonsingular (x - r) y := by
  rw [nonsingular_iff, nonsingular_iff, nodalAt_equation]
  simp only [nodalAt, nodal]
  have : 3 * x ^ 2 + 2 * (c - 3 * r) * x + (3 * r ^ 2 - 2 * r * c) = 3 * (x - r) ^ 2 + 2 * c * (x - r) + 0 := by
    ring
  rw [this]
  simp

theorem negY_nodalAt (r c x y x' : K) :
    (nodalAt r c).toAffine.negY x y = (nodal c).toAffine.negY x' y := by
  simp [negY, nodalAt, nodal]

theorem slope_nodalAt [DecidableEq K] (r c x₁ x₂ y₁ y₂ : K) :
    (nodalAt r c).toAffine.slope x₁ x₂ y₁ y₂ = (nodal c).toAffine.slope (x₁ - r) (x₂ - r) y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · have hx' : x₁ - r = x₂ - r := by rw [hx]
    by_cases hy : y₁ = (nodalAt r c).toAffine.negY x₂ y₂
    · rw [slope_of_Y_eq hx hy, slope_of_Y_eq hx' (by rwa [← negY_nodalAt r c x₂ y₂ (x₂ - r)])]
    · rw [slope_of_Y_ne hx hy, slope_of_Y_ne hx' (by rwa [← negY_nodalAt r c x₂ y₂ (x₂ - r)])]
      rw [← negY_nodalAt r c x₁ y₁ (x₁ - r)]
      congr 1
      simp only [nodalAt, nodal]
      ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (by linear_combination h)
    rw [slope_of_X_ne hx, slope_of_X_ne hx']
    congr 1
    ring

/-- **The translation is a group isomorphism** of the smooth points, for Mathlib's addition on both sides. -/
noncomputable def shift [DecidableEq K] (r c : K) : (nodalAt r c).toAffine.Point ≃+ (nodal c).toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h => .some (x - r) y (nodalAt_nonsingular.mp h)
  invFun P := match P with
    | .zero => .zero
    | .some x y h => .some (x + r) y (nodalAt_nonsingular.mpr (by rwa [add_sub_cancel_right]))
  left_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · exact some_eq_some (by ring) rfl
  right_inv P := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · exact some_eq_some (by ring) rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rcases Q with _ | ⟨x₂, y₂, h₂⟩ <;> rfl
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (nodalAt r c).toAffine.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      symm
      exact Point.add_of_Y_eq (by rw [hxy.1]) (by rw [hxy.2]; exact negY_nodalAt r c x₂ y₂ _)
    · have hxy' : ¬(x₁ - r = x₂ - r ∧ y₁ = (nodal c).toAffine.negY (x₂ - r) y₂) := by
        rintro ⟨h1, h2⟩
        exact hxy ⟨by linear_combination h1, by rw [h2]; exact (negY_nodalAt r c x₂ y₂ _).symm⟩
      rw [Point.add_some hxy]
      show Point.some _ _ _ = Point.some (x₁ - r) y₁ _ + Point.some (x₂ - r) y₂ _
      rw [Point.add_some hxy']
      have hsl := slope_nodalAt r c x₁ x₂ y₁ y₂
      refine some_eq_some ?_ ?_
      · simp only [addX]; rw [hsl]; simp only [nodalAt, nodal]; ring
      · simp only [addY, negY, negAddY, addX]; rw [hsl]; simp only [nodalAt, nodal]; ring

end Translate

/-! ## The Frey curve at a prime of `abc`: two roots meet -/

section FreyNode

variable {K : Type*} [Field K] (a b : K)

open Classical in
/-- The double root of `x(x − a)(x + b)` when two of `0, a, −b` meet. -/
noncomputable def freyR : K := if a = 0 ∨ b = 0 then 0 else a

open Classical in
/-- The node's `c`: `b` if `a = 0`, `−a` if `b = 0`, `a` if `a + b = 0`. -/
noncomputable def freyC : K := if a = 0 then b else if b = 0 then -a else a

variable {a b} (hab : ¬(a = 0 ∧ b = 0)) (h : a * b * (a + b) = 0)
include hab h

/-- **Exactly two of the roots `0, a, −b` coincide** when `a, b` are not both `0` and `ab(a + b) = 0`. -/
theorem frey_roots :
    (0 = a ∧ 0 ≠ -b ∧ a ≠ -b) ∨ (0 = -b ∧ 0 ≠ a ∧ a ≠ -b) ∨ (a = -b ∧ 0 ≠ a ∧ 0 ≠ -b) := by
  rcases mul_eq_zero.mp h with h' | h'
  · rcases mul_eq_zero.mp h' with ha | hb
    · subst ha
      have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
      left; refine ⟨rfl, ?_, ?_⟩ <;> intro h'' <;> apply hb <;> linear_combination h''
    · subst hb
      have ha : a ≠ 0 := fun ha => hab ⟨ha, rfl⟩
      right; left; refine ⟨by ring, Ne.symm ha, ?_⟩; intro h''; apply ha; linear_combination h''
  · have hb : b = -a := by linear_combination h'
    subst hb
    have ha : a ≠ 0 := fun ha => hab ⟨ha, by rw [ha]; ring⟩
    right; right; refine ⟨by ring, Ne.symm ha, ?_⟩; intro h''; apply ha; linear_combination -h''

/-- The Frey curve is the node at `(freyR, 0)` with `c = freyC`. -/
theorem freyAB_eq_nodalAt : RH.FreyStitch.freyAB a b = nodalAt (freyR a b) (freyC a b) := by
  simp only [RH.FreyStitch.freyAB, nodalAt, freyR, freyC]
  rcases mul_eq_zero.mp h with h' | h'
  · rcases mul_eq_zero.mp h' with ha | hb
    · subst ha; simp only [true_or, if_true]; congr 1 <;> ring
    · subst hb
      have ha : a ≠ 0 := fun ha => hab ⟨ha, rfl⟩
      simp only [ha, false_or, if_true, if_false]; congr 1 <;> ring
  · have hb : b = -a := by linear_combination h'
    subst hb
    have ha : a ≠ 0 := fun ha => hab ⟨ha, by rw [ha]; ring⟩
    have hb : -a ≠ 0 := neg_ne_zero.mpr ha
    simp only [ha, hb, or_self, if_false]; congr 1 <;> ring

theorem freyC_ne_zero : freyC a b ≠ 0 := by
  unfold freyC
  split_ifs with ha hb
  · exact fun hb => hab ⟨ha, hb⟩
  · exact neg_ne_zero.mpr ha
  · exact ha

/-- `c² = a² + ab + b²`: the node's `c₄ = 16c²` is the Frey curve's `c₄ = 16(a² + ab + b²)`. -/
theorem freyC_sq : freyC a b ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  unfold freyC
  split_ifs with ha hb
  · subst ha; ring
  · subst hb; ring
  · have hb' : b = -a := by
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha
        · exact absurd h'' hb
      · linear_combination h'
    subst hb'; ring

/-- **The node's `c` explicitly**: `c = (b − a)(2a + b)(a + 2b) / (2(a² + ab + b²))`, which is `−c₆/(4c₄)` of the
Frey curve. Case by case: `c = b` (`a = 0`), `c = −a` (`b = 0`), `c = a` (`a + b = 0`). -/
theorem freyC_eq (h2 : (2 : K) ≠ 0) :
    freyC a b = (b - a) * (2 * a + b) * (a + 2 * b) / (2 * (a ^ 2 + a * b + b ^ 2)) := by
  have hq : a ^ 2 + a * b + b ^ 2 ≠ 0 := by rw [← freyC_sq hab h]; exact pow_ne_zero 2 (freyC_ne_zero hab h)
  rw [eq_div_iff (mul_ne_zero h2 hq)]
  unfold freyC
  split_ifs with ha hb
  · subst ha; ring
  · subst hb; ring
  · have hb' : b = -a := by
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha
        · exact absurd h'' hb
      · linear_combination h'
    subst hb'; ring

/-- **The discriminant vanishes**: `Δ(E_{a,b}) = 16(ab(a + b))² = 0`. -/
theorem freyAB_Δ_eq_zero : (RH.FreyStitch.freyAB a b).Δ = 0 := by
  rw [RH.FreyStitch.freyAB_Δ, h]; ring

/-- **`c₄` is a unit**: `c₄(E_{a,b}) = 16(a² + ab + b²) = 16c² ≠ 0` in odd characteristic. -/
theorem freyAB_c₄_ne_zero (hK : ringChar K ≠ 2) : (RH.FreyStitch.freyAB a b).c₄ ≠ 0 := by
  rw [RH.FreyStitch.freyAB_c₄, ← freyC_sq hab h]
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  have : (16 : K) = 2 ^ 4 := by norm_num
  rw [this]
  exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 (freyC_ne_zero hab h))

/-- **The node of the Frey curve.** `(freyR, 0)` is on `E_{a,b}` and singular; every other point of `E_{a,b}` is
smooth. -/
theorem freyAB_node (hK : ringChar K ≠ 2) :
    (RH.FreyStitch.freyAB a b).toAffine.Equation (freyR a b) 0 ∧
      ¬ (RH.FreyStitch.freyAB a b).toAffine.Nonsingular (freyR a b) 0 ∧
      ∀ x y, (RH.FreyStitch.freyAB a b).toAffine.Equation x y → ¬(x = freyR a b ∧ y = 0) →
        (RH.FreyStitch.freyAB a b).toAffine.Nonsingular x y := by
  rw [freyAB_eq_nodalAt hab h]
  refine ⟨?_, ?_, ?_⟩
  · rw [nodalAt_equation, sub_self]; exact (nodal_node _).1
  · rw [nodalAt_nonsingular, sub_self]; exact (nodal_node _).2
  · intro x y he hne
    rw [nodalAt_nonsingular, nodal_nonsingular_iff hK (freyC_ne_zero hab h)]
    rw [nodalAt_equation, nodal_equation] at he
    refine ⟨he, fun hx => hne ⟨by linear_combination hx, ?_⟩⟩
    rw [hx] at he
    simpa using he

/-- **The Frey curve translated to the standard node**: `x = x' + freyR` takes `E_{a,b}` to `y² = x²(x + c)`,
`c = freyC a b`. -/
theorem freyAB_variableChange :
    (⟨1, freyR a b, 0, 0⟩ : VariableChange K) • RH.FreyStitch.freyAB a b = nodal (freyC a b) := by
  rw [freyAB_eq_nodalAt hab h, variableChange_nodalAt]

/-- **#E_ns(K) = |K| − χ(c)** for the Frey curve at a prime of `abc`. -/
theorem card_freyAB [Fintype K] [DecidableEq K] (hK : ringChar K ≠ 2) :
    (Nat.card (RH.FreyStitch.freyAB a b).toAffine.Point : ℤ) = Fintype.card K - quadraticChar K (freyC a b) := by
  rw [freyAB_eq_nodalAt hab h, Nat.card_congr (shift (freyR a b) (freyC a b)).toEquiv]
  exact card_point hK (freyC_ne_zero hab h)

/-- **Split: the smooth part of the Frey curve is `Kˣ`.** When `c` is a square, Mathlib's group of smooth points of
`E_{a,b}` is isomorphic to `Kˣ`, through the translation and the Cayley map `u = (t − s)/(t + s)`. -/
theorem freyAB_split_units [DecidableEq K] (hK : ringChar K ≠ 2) (hsq : IsSquare (freyC a b)) :
    Nonempty ((RH.FreyStitch.freyAB a b).toAffine.Point ≃+ Additive Kˣ) := by
  have hc := freyC_ne_zero hab h
  rw [freyAB_eq_nodalAt hab h]
  obtain ⟨s, hs⟩ := hsq
  generalize freyC a b = c at hs hc ⊢
  subst hs
  have hs0 : s ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
  rw [← sq]
  exact ⟨(shift _ _).trans (toUnits hK hs0)⟩

end FreyNode

/-! ## Over `𝔽_{qⁿ}`: `χ(c)` becomes `χ(c)ⁿ` -/

section Tower

/-- For `c` in a finite field with `q` elements, `q` odd: `c^(qⁿ/2) = (c^(q/2))ⁿ` (Frobenius fixes `c^(qᵏ/2)`). -/
theorem pow_card_pow_div_two {K : Type*} [Field K] [Fintype K] (hq : Odd (Fintype.card K)) (c : K) (n : ℕ) :
    c ^ (Fintype.card K ^ n / 2) = (c ^ (Fintype.card K / 2)) ^ n := by
  set q := Fintype.card K
  induction n with
  | zero => simp
  | succ n ih =>
    have hqn : Odd (q ^ n) := hq.pow
    have hexp : q ^ (n + 1) / 2 = q * (q ^ n / 2) + q / 2 := by
      obtain ⟨a, ha⟩ := hqn
      obtain ⟨b, hb⟩ := hq
      rw [pow_succ, ha, hb]
      have h1 : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
      rw [h1, Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num)]
      norm_num
      ring
    rw [hexp, pow_add, pow_mul, FiniteField.pow_card, ih, pow_succ]

/-- **`χ_{𝔽_{qⁿ}}(c) = χ_{𝔽_q}(c)ⁿ`** for `c ∈ 𝔽_q`, `q` odd: a non-square of `𝔽_q` becomes a square exactly in the
even-degree extensions. -/
theorem quadraticChar_map {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L]
    (f : K →+* L) (hK : ringChar K ≠ 2) {n : ℕ} (hn : n ≠ 0) (hcard : Fintype.card L = Fintype.card K ^ n)
    (c : K) : quadraticChar L (f c) = quadraticChar K c ^ n := by
  have hL : ringChar L ≠ 2 := by
    intro h
    apply Ring.two_ne_zero hK
    apply f.injective
    rw [map_ofNat, map_zero]
    have := ringChar.Nat.cast_ringChar (R := L)
    rw [h] at this
    exact_mod_cast this
  have hq : Odd (Fintype.card K) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hK)
  by_cases hc : c = 0
  · subst hc; simp [zero_pow hn]
  apply Int.cast_injOn_of_ringChar_ne_two hL
  · rcases quadraticChar_dichotomy (F := L) ((map_ne_zero f).mpr hc) with h | h <;> simp [h]
  · rcases quadraticChar_dichotomy (F := K) hc with h | h <;> rw [h]
    · simp
    · rcases neg_one_pow_eq_or ℤ n with h' | h' <;> simp [h']
  · rw [quadraticChar_eq_pow_of_char_ne_two' hL, hcard, ← map_pow, pow_card_pow_div_two hq,
      ← quadraticChar_eq_pow_of_char_ne_two' hK, map_pow, map_intCast, Int.cast_pow]

end Tower

/-! ## The Frey curve of a coprime pair at an odd prime of `abc` -/

section FreyInt

open RH.FreyStitch Alpoge.SzpiroConjecture.Corollaries.ConductorCount

theorem freyC_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (a b : K) :
    freyC (f a) (f b) = f (freyC a b) := by
  unfold freyC
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, map_eq_zero_iff f f.injective]

theorem freyAB_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (a b : K) :
    (freyAB a b).map f = freyAB (f a) (f b) := by
  ext <;> simp [freyAB]

variable {p : ℕ} [hp : Fact p.Prime] {A B : ℤ}

theorem ringChar_zmod_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact hp2

theorem zmod_not_both_zero (hAB : IsCoprime A B) : ¬((A : ZMod p) = 0 ∧ (B : ZMod p) = 0) := by
  rintro ⟨ha, hb⟩
  obtain ⟨u, v, huv⟩ := hAB
  have := congrArg (Int.cast : ℤ → ZMod p) huv
  push_cast at this
  rw [ha, hb] at this
  simp at this

theorem zmod_abc_zero (hdvd : (p : ℤ) ∣ A * B * (A + B)) : (A : ZMod p) * B * (A + B) = 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A * B * (A + B)) p).mpr hdvd
  push_cast at this; exact this

variable (p A B) in
/-- **`ε = (c/p)`**, the Legendre symbol of the node's `c` modulo `p`: `+1` split, `−1` non-split. -/
noncomputable def frobSign : ℤ := quadraticChar (ZMod p) (freyC (A : ZMod p) (B : ZMod p))

variable (hp2 : p ≠ 2) (hAB : IsCoprime A B) (hdvd : (p : ℤ) ∣ A * B * (A + B))
include hAB hdvd

theorem frobSign_eq : frobSign p A B = 1 ∨ frobSign p A B = -1 :=
  quadraticChar_dichotomy (freyC_ne_zero (zmod_not_both_zero hAB) (zmod_abc_zero hdvd))

/-- `ε = 1` exactly when `c` is a square mod `p` (split multiplicative reduction). -/
theorem frobSign_eq_one_iff : frobSign p A B = 1 ↔ IsSquare (freyC (A : ZMod p) (B : ZMod p)) :=
  quadraticChar_one_iff_isSquare (freyC_ne_zero (zmod_not_both_zero hAB) (zmod_abc_zero hdvd))

include hp2

/-- **The Frey curve mod an odd prime of `abc` has a node.** Exactly two of the roots `0, A, −B` meet mod `p`;
`Δ ≡ 0`; `c₄` is a unit; `(freyR, 0)` is the one singular point; and `x = x' + freyR` takes the curve to the standard
node `y² = x²(x + c)`, `c = freyC A B mod p`, `c ≢ 0`. -/
theorem frey_node_mod_p :
    let a : ZMod p := A
    let b : ZMod p := B
    ((0 = a ∧ 0 ≠ -b ∧ a ≠ -b) ∨ (0 = -b ∧ 0 ≠ a ∧ a ≠ -b) ∨ (a = -b ∧ 0 ≠ a ∧ 0 ≠ -b)) ∧
      (freyAB a b).Δ = 0 ∧ (freyAB a b).c₄ ≠ 0 ∧
      (freyAB a b).toAffine.Equation (freyR a b) 0 ∧ ¬ (freyAB a b).toAffine.Nonsingular (freyR a b) 0 ∧
      (∀ x y, (freyAB a b).toAffine.Equation x y → ¬(x = freyR a b ∧ y = 0) →
        (freyAB a b).toAffine.Nonsingular x y) ∧
      (⟨1, freyR a b, 0, 0⟩ : VariableChange (ZMod p)) • freyAB a b = nodal (freyC a b) ∧ freyC a b ≠ 0 := by
  intro a b
  have hab := zmod_not_both_zero (p := p) hAB
  have h := zmod_abc_zero (p := p) hdvd
  have hK := ringChar_zmod_ne_two hp2
  obtain ⟨n1, n2, n3⟩ := freyAB_node hab h hK
  exact ⟨frey_roots hab h, freyAB_Δ_eq_zero hab h, freyAB_c₄_ne_zero hab h hK, n1, n2, n3,
    freyAB_variableChange hab h, freyC_ne_zero hab h⟩

/-- **The smooth points mod `p`: `#E_ns(𝔽_p) = p − ε`** (Mathlib's `Point`: the smooth affine points and `∞`). -/
theorem card_frey_mod_p :
    (Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point : ℤ) = p - frobSign p A B := by
  rw [card_freyAB (zmod_not_both_zero hAB) (zmod_abc_zero hdvd) (ringChar_zmod_ne_two hp2), ZMod.card]
  rfl

/-- **The FLT tree's `a_p` at a prime of `abc` is `1 + ε`.** `apOfModel` is `p + 1 − #W(𝔽_p)` with `#W` Mathlib's
`Point`, which leaves the node out; so it reads `1 + ε` (`2` split, `0` non-split). -/
theorem apOfModel_frey_bad : (freyAB A B).apOfModel p = 1 + frobSign p A B := by
  rw [apOfModel_freyAB, card_frey_mod_p hp2 hAB hdvd]
  ring

/-- **Counting the node, `a_p = ε`**: with all `p − ε + 1` points of the reduced model (the smooth ones, `∞` and the
node), `p + 1 − #W(𝔽_p) = ε`. -/
theorem ap_with_node_eq :
    (p : ℤ) + 1 - (Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point + 1) = frobSign p A B := by
  rw [card_frey_mod_p hp2 hAB hdvd]
  ring

/-- **The tower at a prime of `abc`: `#E_ns(𝔽_{pᵐ}) = pᵐ − εᵐ`**, on the same fields as the spin-circle tower of
`RH.FreyStitch.freyAB_card_tower`; counting the node, `pᵐ + 1 − #W(𝔽_{pᵐ}) = εᵐ`. -/
theorem card_frey_tower (m : ℕ) [NeZero m] :
    (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point : ℤ) = (p : ℤ) ^ m - frobSign p A B ^ m ∧
    (p : ℤ) ^ m + 1 - (Nat.card ((freyAB (A : ZMod p) (B : ZMod p)).baseChange
        (FiniteField.Extension (ZMod p) p m)).toAffine.Point + 1) = frobSign p A B ^ m := by
  classical
  set L := FiniteField.Extension (ZMod p) p m
  let _ : Fintype L := Fintype.ofFinite L
  set f := algebraMap (ZMod p) L
  have hab := zmod_not_both_zero (p := p) hAB
  have h := zmod_abc_zero (p := p) hdvd
  have hK := ringChar_zmod_ne_two hp2
  have hab' : ¬(f A = 0 ∧ f B = 0) := by
    simpa only [map_eq_zero_iff f f.injective] using hab
  have h' : f A * f B * (f A + f B) = 0 := by rw [← map_add, ← map_mul, ← map_mul, h, map_zero]
  have hL : ringChar L ≠ 2 := by
    intro h2
    apply Ring.two_ne_zero hK
    apply f.injective
    rw [map_ofNat, map_zero]
    have := ringChar.Nat.cast_ringChar (R := L)
    rw [h2] at this
    exact_mod_cast this
  have hcardL : Fintype.card L = Fintype.card (ZMod p) ^ m := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_zmod]
  have hbc : (freyAB (A : ZMod p) (B : ZMod p)).baseChange L = freyAB (f A) (f B) := freyAB_map f _ _
  have hcard := card_freyAB hab' h' hL
  rw [freyC_map, quadraticChar_map f hK (NeZero.ne m) hcardL, hcardL, ZMod.card] at hcard
  rw [hbc]
  constructor
  · rw [hcard]; push_cast; rfl
  · rw [hcard]; unfold frobSign; push_cast; ring

/-- **The conductor exponent at an odd prime of `abc` is `1`** (Alpöge's `conductorExponent`, Ogg's formula over
Tate's forms): the model `E_{A,B}` over `ℤ_p` has `p ∣ Δ` and `p ∤ c₄` (`conductorExponent_eq_one` of
`RH.FreyStitch`). -/
theorem frey_conductorExponent_bad (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    conductorExponent ((freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p]) = 1 := by
  have hdvdZ : ∀ n : ℤ, (p : ℤ_[p]) ∣ (n : ℤ_[p]) ↔ (p : ℤ) ∣ n := fun n => by
    simpa using PadicInt.pow_p_dvd_int_iff (p := p) 1 n
  have hmodel : IsModelOf (freyAB (A : ℤ_[p]) (B : ℤ_[p])) ((freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p]) :=
    ⟨1, by rw [one_smul]; ext <;> simp [freyAB, WeierstrassCurve.baseChange]⟩
  have hE : ((freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, freyAB_Δ]
    have : ((A : ℚ) * B * (A + B)) ≠ 0 := by
      have : ((A * B * (A + B) : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (mul_ne_zero hA hB) hC
      push_cast at this; exact this
    exact (map_ne_zero _).mpr (by positivity)
  refine conductorExponent_eq_one hE hmodel ?_ ?_
  · rw [freyAB_Δ, show (16 : ℤ_[p]) * ((A : ℤ_[p]) * B * (A + B)) ^ 2 =
      ((16 * (A * B * (A + B)) ^ 2 : ℤ) : ℤ_[p]) by push_cast; ring, hdvdZ]
    exact (hdvd.pow two_ne_zero).mul_left _
  · rw [freyAB_c₄, show (16 : ℤ_[p]) * ((A : ℤ_[p]) ^ 2 + A * B + B ^ 2) =
      ((16 * (A ^ 2 + A * B + B ^ 2) : ℤ) : ℤ_[p]) by push_cast; ring, hdvdZ]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := freyAB_c₄_ne_zero (zmod_not_both_zero (p := p) hAB) (zmod_abc_zero hdvd) (ringChar_zmod_ne_two hp2)
    rw [freyAB_c₄] at this
    push_cast; exact this

end FreyInt

/-! ## Mathlib's reduction types and local polynomial -/

section Quadratic

open Polynomial

variable {k : Type*} [Field k]

omit [Field k] in
/-- The node's tangent-cone polynomial of `Reduction.lean`, `c₄T² + a₁c₄T − (54b₆ − 3b₂b₄ + a₂c₄)`. -/
noncomputable def tangentPoly {S : Type*} [CommRing S] (I : WeierstrassCurve S) : S[X] :=
  C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)

theorem tangentPoly_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (I : WeierstrassCurve S) :
    (tangentPoly I).map f = tangentPoly (I.map f) := by
  simp [tangentPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_c₄, map_b₂, map_b₄,
    map_b₆, map_ofNat]

/-- A quadratic `αT² + βT + γ`, `α ≠ 0`, splits exactly when it has a root. -/
theorem splits_quadratic_iff (α β γ : k) (hα : α ≠ 0) :
    Splits (C α * X ^ 2 + C β * X + C γ) ↔ ∃ r, α * (r * r) + β * r + γ = 0 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h.exists_eval_eq_zero (by rw [degree_quadratic hα]; decide)
    exact ⟨r, by simpa [eval_add, eval_mul, sq] using hr⟩
  · rintro ⟨r, hr⟩
    set r' := -β / α - r
    have e1 : α * (r + r') = -β := by simp only [r']; field_simp; ring
    have e2 : α * (r * r') = γ := by
      simp only [r']; field_simp; linear_combination -hr
    have hfac : C α * X ^ 2 + C β * X + C γ = C α * ((X - C r) * (X - C r')) := by
      have : C α * ((X - C r) * (X - C r')) = C α * X ^ 2 - C (α * (r + r')) * X + C (α * (r * r')) := by
        simp only [map_mul, map_add]; ring
      rw [this, e1, e2, map_neg]; ring
    rw [hfac]
    exact (Splits.C α).mul ((Splits.X_sub_C r).mul (Splits.X_sub_C r'))

/-- **Split iff `−c₄c₆` is a square.** For a Weierstrass curve over a field of odd characteristic with `c₄ ≠ 0`, the
tangent-cone polynomial of `HasSplitMultiplicativeReduction` splits exactly when `−c₄c₆` is a square: its
discriminant is `−c₄c₆`. -/
theorem splits_tangentPoly_iff (hk : ringChar k ≠ 2) (I : WeierstrassCurve k) (hc : I.c₄ ≠ 0) :
    Splits (tangentPoly I) ↔ IsSquare (-(I.c₄ * I.c₆)) := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero hk⟩
  have hp : tangentPoly I = C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X +
      C (-(54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) := by
    rw [tangentPoly, map_neg, sub_eq_add_neg]
  have hd : discrim I.c₄ (I.a₁ * I.c₄) (-(54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) = -(I.c₄ * I.c₆) := by
    simp only [discrim, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  rw [hp, splits_quadratic_iff _ _ _ hc]
  constructor
  · rintro ⟨r, hr⟩
    rw [← hd, discrim_eq_sq_of_quadratic_eq_zero hr]
    exact ⟨_, sq _⟩
  · rintro ⟨s, hs⟩
    exact exists_quadratic_eq_zero hc ⟨s, by rw [hd, hs]⟩

omit [Field k] in
theorem isSquare_mul_sq_iff {k : Type*} [Field k] {w x : k} (hw : w ≠ 0) : IsSquare (w ^ 2 * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r / w, by field_simp; linear_combination hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨w * r, by rw [hr]; ring⟩

/-- For the node of the Frey curve, `−c₄c₆ = (32c²)² c`: split iff `c` is a square. -/
theorem frey_neg_c₄_c₆ {a b : k} (hab : ¬(a = 0 ∧ b = 0)) (h : a * b * (a + b) = 0) (hk : ringChar k ≠ 2) :
    -((RH.FreyStitch.freyAB a b).c₄ * (RH.FreyStitch.freyAB a b).c₆) =
      (32 * freyC a b ^ 2) ^ 2 * freyC a b := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have hq := freyC_sq hab h
  have hc := freyC_eq hab h h2
  have hq0 : a ^ 2 + a * b + b ^ 2 ≠ 0 := by rw [← hq]; exact pow_ne_zero 2 (freyC_ne_zero hab h)
  have hc' : freyC a b * (2 * (a ^ 2 + a * b + b ^ 2)) = (b - a) * (2 * a + b) * (a + 2 * b) := by
    rw [hc, div_mul_cancel₀ _ (mul_ne_zero h2 hq0)]
  have hcube : (b - a) * (2 * a + b) * (a + 2 * b) = 2 * freyC a b ^ 3 := by
    rw [← hc', ← hq]; ring
  simp only [RH.FreyStitch.freyAB, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination (512 * (a ^ 2 + a * b + b ^ 2)) * hcube - 1024 * freyC a b ^ 3 * hq

theorem frey_splits_iff {a b : k} (hab : ¬(a = 0 ∧ b = 0)) (h : a * b * (a + b) = 0) (hk : ringChar k ≠ 2) :
    Splits (tangentPoly (RH.FreyStitch.freyAB a b)) ↔ IsSquare (freyC a b) := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  rw [splits_tangentPoly_iff hk _ (freyAB_c₄_ne_zero hab h hk), frey_neg_c₄_c₆ hab h hk]
  have : (32 : k) * freyC a b ^ 2 ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 2 (freyC_ne_zero hab h))
    have : (32 : k) = 2 ^ 5 := by norm_num
    rw [this]; exact pow_ne_zero 5 h2
  exact isSquare_mul_sq_iff this

end Quadratic

section Reduction

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial

theorem ringChar_ne_two_of {k : Type*} [Field k] (h : (2 : k) ≠ 0) : ringChar k ≠ 2 := by
  intro h'
  apply h
  have := ringChar.Nat.cast_ringChar (R := k)
  rw [h'] at this
  exact_mod_cast this

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "𝓋" => IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)

theorem val_c₄_le_one (W : WeierstrassCurve K) [IsIntegral R W] : 𝓋 W.c₄ ≤ 1 := by
  rw [← integralModel_c₄_eq R W]; exact valuation_le_one _ _

/-- If `W` is integral with `c₄` a unit, every integral model `C • W` has `|u⁻¹| ≤ 1`, from `c₄(C • W) = u⁻⁴c₄(W)`. -/
theorem val_u_le_one (W : WeierstrassCurve K) (hc : 𝓋 W.c₄ = 1) (C : VariableChange K)
    (hC : IsIntegral R (C • W)) : 𝓋 (↑C.u⁻¹ : K) ≤ 1 := by
  have h1 := val_c₄_le_one R (C • W)
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one] at h1
  exact (pow_le_one_iff (by norm_num)).mp h1

/-- **An integral model with `c₄` a unit is minimal** (Mathlib's `IsMinimal`): every other integral model has
`v(Δ') = v(u⁻¹)¹² v(Δ) ≤ v(Δ)`. -/
theorem isMinimal_of_c₄ (W : WeierstrassCurve K) [hW : IsIntegral R W] (hc : 𝓋 W.c₄ = 1) : IsMinimal R W := by
  refine ⟨⟨by beta_reduce; rw [one_smul]; exact hW, fun j hj _ => ?_⟩⟩
  have hj' : IsIntegral R (j • W) := hj
  beta_reduce
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (j • W), one_smul,
    valuation_Δ_aux_eq_of_isIntegral R W, variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left' (pow_le_one' (val_u_le_one R W hc j hj') 12)

theorem val_algebraMap_eq_one_iff (r : R) :
    𝓋 (algebraMap R K r) = 1 ↔ algebraMap R (ResidueField R) r ≠ 0 := by
  rw [valuation_eq_one_iff_notMem, IsLocalRing.ResidueField.algebraMap_eq, Ne, residue_eq_zero_iff]
  rfl

theorem val_algebraMap_lt_one_iff (r : R) :
    𝓋 (algebraMap R K r) < 1 ↔ algebraMap R (ResidueField R) r = 0 := by
  rw [valuation_lt_one_iff_mem, IsLocalRing.ResidueField.algebraMap_eq, residue_eq_zero_iff]
  rfl

variable {R} (a b : R)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem frey_isIntegral :
    IsIntegral R (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)) :=
  ⟨RH.FreyStitch.freyAB a b, (freyAB_map _ a b).symm⟩

variable (hab : ¬(algebraMap R (ResidueField R) a = 0 ∧ algebraMap R (ResidueField R) b = 0))
  (h : algebraMap R (ResidueField R) a * algebraMap R (ResidueField R) b *
    (algebraMap R (ResidueField R) a + algebraMap R (ResidueField R) b) = 0)
  (hk : ringChar (ResidueField R) ≠ 2)

include hab h hk in
theorem frey_val_c₄ : 𝓋 (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)).c₄ = 1 := by
  rw [← freyAB_map, map_c₄, val_algebraMap_eq_one_iff, ← map_c₄, freyAB_map]
  exact freyAB_c₄_ne_zero hab h hk

include hab h in
theorem frey_val_Δ : 𝓋 (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)).Δ < 1 := by
  rw [← freyAB_map, map_Δ, val_algebraMap_lt_one_iff, ← map_Δ, freyAB_map]
  exact freyAB_Δ_eq_zero hab h

include hab h hk in
/-- **Mathlib's multiplicative reduction for the Frey curve**: over the fraction field of a DVR with residue field
of odd characteristic, `E_{a,b}` with `ab(a + b) ≡ 0`, `a, b` not both `≡ 0`, is minimal and
`HasMultiplicativeReduction`. -/
theorem frey_hasMultiplicativeReduction :
    (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)).HasMultiplicativeReduction R :=
  have := frey_isIntegral (K := K) a b
  { toIsMinimal := isMinimal_of_c₄ R _ (frey_val_c₄ a b hab h hk)
    badReduction := frey_val_Δ a b hab h
    multiplicativeReduction := frey_val_c₄ a b hab h hk }

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem frey_integralModel [IsIntegral R (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b))] :
    integralModel R (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)) = RH.FreyStitch.freyAB a b := by
  have inj := IsFractionRing.injective R K
  ext
  · apply inj; rw [integralModel_a₁_eq]; simp [RH.FreyStitch.freyAB]
  · apply inj; rw [integralModel_a₂_eq]; simp [RH.FreyStitch.freyAB]
  · apply inj; rw [integralModel_a₃_eq]; simp [RH.FreyStitch.freyAB]
  · apply inj; rw [integralModel_a₄_eq]; simp [RH.FreyStitch.freyAB]
  · apply inj; rw [integralModel_a₆_eq]; simp [RH.FreyStitch.freyAB]

include hab h hk in
/-- **Split exactly when `c` is a square** in the residue field (Mathlib's `HasSplitMultiplicativeReduction`). -/
theorem frey_split_iff :
    (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)).HasSplitMultiplicativeReduction R ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
  have hm := frey_hasMultiplicativeReduction (K := K) a b hab h hk
  have := frey_isIntegral (K := K) a b
  have key : Splits ((tangentPoly (integralModel R (RH.FreyStitch.freyAB (algebraMap R K a)
      (algebraMap R K b)))).map (algebraMap R (ResidueField R))) ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
    rw [frey_integralModel, tangentPoly_map, freyAB_map]
    exact frey_splits_iff hab h hk
  rw [hasSplitMultiplicativeReduction_iff]
  exact ⟨fun ⟨_, hs⟩ => key.mp hs, fun hsq => ⟨hm, key.mpr hsq⟩⟩

open Classical in
include hab h hk in
/-- **The local polynomial of the Frey curve is Mathlib's multiplicative one**: `1 − T` when `c` is a square
(split), `1 + T` when not. Through Mathlib's `minimal` model: it differs from `E_{a,b}` by `u` with `|u| = 1`, so it
has `c₄` a unit and the same `−c₄c₆` up to a square. -/
theorem frey_localPolynomial (hΔ : a * b * (a + b) ≠ 0) :
    (RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)).localPolynomial R =
      if IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) then (1 - X : ℤ[X])
      else 1 + X := by
  set W := RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b) with hWdef
  have := frey_isIntegral (K := K) a b
  have hc := frey_val_c₄ (K := K) a b hab h hk
  have hΔv := frey_val_Δ (K := K) a b hab h
  set C₀ := (W.exists_isMinimal R).choose with hC₀
  have hmin' : IsMinimal R (C₀ • W) := (W.exists_isMinimal R).choose_spec
  have hint' : IsIntegral R (C₀ • W) := inferInstance
  have hu1 : 𝓋 (↑C₀.u⁻¹ : K) ≤ 1 := val_u_le_one R W hc C₀ hint'
  have hWΔ : W.Δ ≠ 0 := by
    rw [hWdef, ← freyAB_map, map_Δ, RH.FreyStitch.freyAB_Δ]
    have : (16 * (a * b * (a + b)) ^ 2 : R) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 2 hΔ)
      intro h16
      apply Ring.two_ne_zero hk
      have : algebraMap R (ResidueField R) 16 = 0 := by rw [h16, map_zero]
      rw [map_ofNat, show (16 : ResidueField R) = 2 ^ 4 by norm_num] at this
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr this
  have hvΔ : 𝓋 W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hWΔ
  -- `|u₀| = 1`: test the minimality of `C₀ • W` at `C₀⁻¹`
  have hu : 𝓋 (↑C₀.u⁻¹ : K) = 1 := by
    have hP : IsIntegral R (C₀⁻¹ • C₀ • W) := by rw [inv_smul_smul]; infer_instance
    have hle := hmin'.val_Δ_maximal.2 hP (by
      beta_reduce
      rw [one_smul, inv_smul_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C₀ • W),
        valuation_Δ_aux_eq_of_isIntegral R W, variableChange_Δ, map_mul, map_pow]
      exact mul_le_of_le_one_left' (pow_le_one' hu1 12))
    beta_reduce at hle
    rw [one_smul, inv_smul_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C₀ • W),
      valuation_Δ_aux_eq_of_isIntegral R W, variableChange_Δ, map_mul, map_pow] at hle
    have h12 : 1 ≤ 𝓋 (↑C₀.u⁻¹ : K) ^ 12 := by
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr hvΔ)
      rw [one_mul] at this
      exact absurd hle (not_le.mpr this)
    exact le_antisymm hu1 ((one_le_pow_iff (by norm_num)).mp h12)
  have hc' : 𝓋 (C₀ • W).c₄ = 1 := by rw [variableChange_c₄, map_mul, map_pow, hu, hc]; simp
  have hΔ' : 𝓋 (C₀ • W).Δ < 1 := by rw [variableChange_Δ, map_mul, map_pow, hu, one_pow, one_mul]; exact hΔv
  have hmult' : HasMultiplicativeReduction R (C₀ • W) :=
    { toIsMinimal := hmin', badReduction := hΔ', multiplicativeReduction := hc' }
  have hngood : ¬ HasGoodReduction R (C₀ • W) := hmult'.not_hasGoodReduction
  -- the split test for the minimal model: `−c₄c₆` changes by `u⁻¹⁰`, a unit square
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu1
  have hwres : algebraMap R (ResidueField R) w ≠ 0 :=
    (val_algebraMap_eq_one_iff (K := K) R w).mp (by rw [hw, hu])
  have hWc₄ : W.c₄ = algebraMap R K (RH.FreyStitch.freyAB a b).c₄ := by rw [hWdef, ← freyAB_map, map_c₄]
  have hWc₆ : W.c₆ = algebraMap R K (RH.FreyStitch.freyAB a b).c₆ := by rw [hWdef, ← freyAB_map, map_c₆]
  have hI' : (integralModel R (C₀ • W)).c₄ * (integralModel R (C₀ • W)).c₆ =
      w ^ 10 * ((RH.FreyStitch.freyAB a b).c₄ * (RH.FreyStitch.freyAB a b).c₆) := by
    apply IsFractionRing.injective R K
    rw [map_mul, integralModel_c₄_eq, integralModel_c₆_eq, variableChange_c₄, variableChange_c₆, map_mul,
      map_pow, map_mul, hw, hWc₄, hWc₆]
    ring
  have hc₄res : ((integralModel R (C₀ • W)).map (algebraMap R (ResidueField R))).c₄ ≠ 0 := by
    rw [map_c₄]
    apply (val_algebraMap_eq_one_iff (K := K) R _).mp
    rw [integralModel_c₄_eq]
    exact hc'
  have hsplit' : HasSplitMultiplicativeReduction R (C₀ • W) ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
    have key : Splits ((tangentPoly (integralModel R (C₀ • W))).map (algebraMap R (ResidueField R))) ↔
        IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
      rw [tangentPoly_map, splits_tangentPoly_iff hk _ hc₄res, map_c₄, map_c₆, ← map_mul, hI', map_mul,
        map_pow, map_mul, ← map_c₄, ← map_c₆, freyAB_map,
        show ∀ x y : ResidueField R, -(x ^ 10 * y) = (x ^ 5) ^ 2 * -y from fun x y => by ring,
        isSquare_mul_sq_iff (pow_ne_zero 5 hwres)]
      exact (splits_tangentPoly_iff hk _ (freyAB_c₄_ne_zero hab h hk)).symm.trans (frey_splits_iff hab h hk)
    rw [hasSplitMultiplicativeReduction_iff]
    exact ⟨fun ⟨_, hs⟩ => key.mp hs, fun hsq => ⟨hmult', key.mpr hsq⟩⟩
  have hngood' : ¬ HasGoodReduction R (W.minimal R) := hngood
  have hmult'' : HasMultiplicativeReduction R (W.minimal R) := hmult'
  have hsplit'' : HasSplitMultiplicativeReduction R (W.minimal R) ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := hsplit'
  simp only [localPolynomial]
  rw [if_neg hngood']
  by_cases hsq : IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b))
  · rw [if_pos (hsplit''.mpr hsq), if_pos hsq]
  · rw [if_neg (mt hsplit''.mp hsq), if_pos hmult'', if_neg hsq]

end Reduction

/-! ## The Frey curve over `ℚ_p` in Mathlib's language -/

section Padic

open RH.FreyStitch Polynomial IsLocalRing

theorem isSquare_map_equiv {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k') (x : k) :
    IsSquare (e x) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩; exact ⟨e.symm r, by apply e.injective; rw [hr, map_mul, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨r, hr⟩; exact ⟨e r, by rw [hr, map_mul]⟩

variable {p : ℕ} [hp : Fact p.Prime] {A B : ℤ} (hp2 : p ≠ 2) (hAB : IsCoprime A B)
  (hdvd : (p : ℤ) ∣ A * B * (A + B))
include hp2 hAB hdvd

/-- **The Frey curve at an odd prime of `abc`, in Mathlib's reduction theory.** Over `ℚ_p` with valuation ring
`ℤ_p`: `E_{A,B}` has (minimal model and) `HasMultiplicativeReduction`; it is `HasSplitMultiplicativeReduction`
exactly when `ε = (c/p) = 1`; and its local polynomial (`WeierstrassCurve.localPolynomial`, the Euler factor of
Mathlib's `LFunction`) is `1 − εT`: `1 − T` split, `1 + T` non-split. -/
theorem frey_padic (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    (freyAB (A : ℚ_[p]) (B : ℚ_[p])).HasMultiplicativeReduction ℤ_[p] ∧
      ((freyAB (A : ℚ_[p]) (B : ℚ_[p])).HasSplitMultiplicativeReduction ℤ_[p] ↔ frobSign p A B = 1) ∧
      (freyAB (A : ℚ_[p]) (B : ℚ_[p])).localPolynomial ℤ_[p] = 1 - C (frobSign p A B) * X := by
  set e := PadicInt.residueField (p := p)
  set ρ := algebraMap ℤ_[p] (ResidueField ℤ_[p])
  have hρ : ∀ n : ℤ, e (ρ (n : ℤ_[p])) = (n : ZMod p) := fun n => by simp only [map_intCast]
  have hcast : freyAB (A : ℚ_[p]) (B : ℚ_[p]) =
      freyAB (algebraMap ℤ_[p] ℚ_[p] (A : ℤ_[p])) (algebraMap ℤ_[p] ℚ_[p] (B : ℤ_[p])) := by
    simp only [map_intCast]
  have hab : ¬(ρ (A : ℤ_[p]) = 0 ∧ ρ (B : ℤ_[p]) = 0) := by
    rintro ⟨ha, hb⟩
    apply zmod_not_both_zero (p := p) hAB
    rw [← hρ, ← hρ, ha, hb, map_zero]
    exact ⟨rfl, rfl⟩
  have h : ρ (A : ℤ_[p]) * ρ (B : ℤ_[p]) * (ρ (A : ℤ_[p]) + ρ (B : ℤ_[p])) = 0 := by
    apply e.injective
    rw [map_zero, map_mul, map_mul, map_add, hρ, hρ]
    exact zmod_abc_zero hdvd
  have hk : ringChar (ResidueField ℤ_[p]) ≠ 2 := by
    apply ringChar_ne_two_of
    intro h2
    apply Ring.two_ne_zero (ringChar_zmod_ne_two hp2)
    have := congrArg e h2
    rwa [map_ofNat, map_zero] at this
  have hsq : IsSquare (freyC (ρ (A : ℤ_[p])) (ρ (B : ℤ_[p]))) ↔ frobSign p A B = 1 := by
    rw [frobSign_eq_one_iff hAB hdvd, ← isSquare_map_equiv e, ← RingEquiv.coe_toRingHom, ← freyC_map,
      RingEquiv.coe_toRingHom, hρ, hρ]
  have hΔ : (A : ℤ_[p]) * B * (A + B) ≠ 0 := by
    have : ((A * B * (A + B) : ℤ) : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hB) hC)
    push_cast at this; exact this
  rw [hcast]
  refine ⟨frey_hasMultiplicativeReduction _ _ hab h hk, (frey_split_iff _ _ hab h hk).trans hsq, ?_⟩
  rw [frey_localPolynomial _ _ hab h hk hΔ]
  rcases frobSign_eq hAB hdvd with h1 | h1
  · rw [if_pos (hsq.mpr h1), h1]; simp
  · rw [if_neg (fun hs => by have := hsq.mp hs; omega), h1]; simp

end Padic

/-! ## The non-split case: the norm-one torus -/

section Torus

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] (hK : ringChar K ≠ 2) {c : K}
  (hc : c ≠ 0) (f : K →+* L) {s : L} (hs : s ^ 2 = f c)

omit [DecidableEq K] [DecidableEq L] in
theorem cayley_injOn {s : L} (h2 : (2 : L) ≠ 0) (hs0 : s ≠ 0) {a b : Option L} (ha : Valid s a) (hb : Valid s b)
    (h : cayley s a = cayley s b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso
    have hb' := hb b rfl
    simp only [cayley] at h
    rw [eq_div_iff (add_ne_of_sq_ne hb')] at h
    exact mul_ne_zero h2 hs0 (by linear_combination h)
  · exfalso
    have ha' := ha a rfl
    simp only [cayley] at h
    rw [div_eq_iff (add_ne_of_sq_ne ha')] at h
    exact mul_ne_zero h2 hs0 (by linear_combination -h)
  · have ha' := ha a rfl
    have hb' := hb b rfl
    simp only [cayley] at h
    rw [div_eq_div_iff (add_ne_of_sq_ne ha') (add_ne_of_sq_ne hb')] at h
    have : (2 * s) * (a - b) = 0 := by linear_combination h
    rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs0))]

omit hK in
theorem tLaw_map (a b : Option K) : (tLaw c a b).map f = tLaw (f c) (a.map f) (b.map f) := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · rfl
  · rfl
  · by_cases h : a + b = 0
    · have h' : f a + f b = 0 := by rw [← map_add, h, map_zero]
      simp [tLaw, h, h']
    · have h' : f a + f b ≠ 0 := by rw [← map_add]; exact (map_ne_zero f).mpr h
      simp [tLaw, h, h', map_div₀]

/-- The Cayley coordinate of a smooth `K`-point in an extension `L` where `c = s²`. -/
def uIn (s : L) (P : (nodal c).toAffine.Point) : L := cayley s ((tOf P).map f)

include hK hc hs

omit [DecidableEq K] [DecidableEq L] in
theorem valid_uIn (P : (nodal c).toAffine.Point) : Valid s ((tOf P).map f) := by
  rcases P with _ | ⟨x, y, h⟩
  · intro t ht; cases ht
  · intro t ht
    simp only [tOf, Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [hs, ← map_pow, Ne, f.injective.eq_iff]
    exact sq_div_ne hK hc h

theorem uIn_add (P Q : (nodal c).toAffine.Point) : uIn f s (P + Q) = uIn f s P * uIn f s Q := by
  unfold uIn
  rw [tOf_add hK hc, tLaw_map, ← hs]
  exact cayley_tLaw (valid_uIn hK hc f hs P) (valid_uIn hK hc f hs Q)

theorem uIn_ne_zero (P : (nodal c).toAffine.Point) : uIn f s P ≠ 0 :=
  cayley_ne_zero (valid_uIn hK hc f hs P)

omit [DecidableEq K] [DecidableEq L] in
theorem two_ne_zero_L : (2 : L) ≠ 0 := by
  rw [← map_ofNat f 2]; exact (map_ne_zero f).mpr (Ring.two_ne_zero hK)

omit [DecidableEq K] [DecidableEq L] in
theorem s_ne_zero : s ≠ 0 := by
  intro h0; apply hc; apply f.injective; rw [map_zero, ← hs, h0]; ring

theorem uIn_injective : Function.Injective (uIn f s (c := c)) := by
  intro P Q h
  apply tOf_injective hK hc
  exact Option.map_injective f.injective
    (cayley_injOn (two_ne_zero_L hK hc f hs) (s_ne_zero hK hc f hs) (valid_uIn hK hc f hs P)
      (valid_uIn hK hc f hs Q) h)

/-- The smooth points of `y² = x²(x + c)` over `K` into `Lˣ`, `L ∋ s = √c`, by the Cayley map: an injective group
homomorphism. -/
noncomputable def toUnitsIn : (nodal c).toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (uIn f s P) (uIn_ne_zero hK hc f hs P))
  map_zero' := by
    apply Additive.toMul.injective
    ext; rfl
  map_add' P Q := by
    apply Additive.toMul.injective
    ext
    simp [uIn_add hK hc f hs]

theorem toUnitsIn_injective : Function.Injective (toUnitsIn hK hc f hs) := by
  intro P Q h
  apply uIn_injective hK hc f hs
  have := congrArg (fun z => ((Additive.toMul z : Lˣ) : L)) h
  simpa [toUnitsIn] using this

/-- **Non-split: the smooth part is the norm-one torus.** Over a finite field `K` of odd characteristic with `c` a
non-square, and any field `L ⊇ K` with `s² = c`, the Cayley map is a group isomorphism from the `q + 1` smooth points
onto `μ_{q+1}(L)`, the `(q + 1)`-th roots of unity: for `L = 𝔽_{q²}` these are the elements of norm `u^{1+q} = 1`. -/
theorem torus_equiv [Fintype K] (hχ : quadraticChar K c = -1) :
    Nonempty ((nodal c).toAffine.Point ≃+ Additive (rootsOfUnity (Fintype.card K + 1) L)) := by
  have hcard : Nat.card (nodal c).toAffine.Point = Fintype.card K + 1 := by
    have := card_point hK hc
    rw [hχ] at this
    omega
  have : Finite (nodal c).toAffine.Point := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hpow : ∀ P : (nodal c).toAffine.Point,
      (Additive.toMul (toUnitsIn hK hc f hs P)) ^ (Fintype.card K + 1) = 1 := by
    intro P
    have h1 : (Fintype.card K + 1) • P = 0 := by
      rw [← hcard]; exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp (addOrderOf_dvd_natCard P)
    have := congrArg (fun z => Additive.toMul (toUnitsIn hK hc f hs z)) h1
    simpa [toMul_nsmul] using this
  let φ : (nodal c).toAffine.Point →+ Additive (rootsOfUnity (Fintype.card K + 1) L) :=
    { toFun := fun P => Additive.ofMul ⟨Additive.toMul (toUnitsIn hK hc f hs P), hpow P⟩
      map_zero' := by
        apply Additive.toMul.injective; ext; simp
      map_add' := fun P Q => by
        apply Additive.toMul.injective; ext; simp }
  have hinj : Function.Injective φ := by
    intro P Q h
    apply toUnitsIn_injective hK hc f hs
    apply Additive.toMul.injective
    have := congrArg (fun z => ((Additive.toMul z : rootsOfUnity (Fintype.card K + 1) L) : Lˣ)) h
    simpa [φ] using this
  have hle : Nat.card (Additive (rootsOfUnity (Fintype.card K + 1) L)) ≤ Nat.card (nodal c).toAffine.Point := by
    rw [hcard, Nat.card_congr Additive.toMul]
    exact card_rootsOfUnity L _
  exact ⟨AddEquiv.ofBijective φ (hinj.bijective_of_nat_card_le hle)⟩

end Torus

/-- **Non-split: the Frey curve's smooth part is the norm-one torus** `μ_{q+1}(L)`, through the translation and the
Cayley map with `s = √c ∈ L`. -/
theorem freyAB_nonsplit_torus {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [DecidableEq L]
    {a b : K} (hab : ¬(a = 0 ∧ b = 0)) (h : a * b * (a + b) = 0) (hK : ringChar K ≠ 2)
    (hχ : quadraticChar K (freyC a b) = -1) (f : K →+* L) {s : L} (hs : s ^ 2 = f (freyC a b)) :
    Nonempty ((RH.FreyStitch.freyAB a b).toAffine.Point ≃+ Additive (rootsOfUnity (Fintype.card K + 1) L)) := by
  rw [freyAB_eq_nodalAt hab h]
  obtain ⟨e⟩ := torus_equiv hK (freyC_ne_zero hab h) f hs hχ
  exact ⟨(shift _ _).trans e⟩


/-! ## The switch at the primes of `abc` -/

section Switch

open RH.FreyStitch ComplexConjugate

/-- **The conductor exponent at an odd prime off `abc` is `0`**: the model `E_{A,B}` over `ℤ_p` has `p ∤ Δ`
(`conductorExponent_eq_zero` of `RH.FreyStitch`). With `frey_conductorExponent_bad`, the odd part of the conductor of
`E_{A,B}` is the odd part of `rad(ABC)`. -/
theorem frey_conductorExponent_good {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ A * B * (A + B)) :
    Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductorExponent
      ((freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p]) = 0 := by
  have hdvdZ : ∀ n : ℤ, (p : ℤ_[p]) ∣ (n : ℤ_[p]) ↔ (p : ℤ) ∣ n := fun n => by
    simpa using PadicInt.pow_p_dvd_int_iff (p := p) 1 n
  have hmodel : Alpoge.SzpiroConjecture.Corollaries.ConductorCount.IsModelOf (freyAB (A : ℤ_[p]) (B : ℤ_[p]))
      ((freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p]) :=
    ⟨1, by rw [one_smul]; ext <;> simp [freyAB, WeierstrassCurve.baseChange]⟩
  refine conductorExponent_eq_zero hmodel ?_
  rw [freyAB_Δ, show (16 : ℤ_[p]) * ((A : ℤ_[p]) * B * (A + B)) ^ 2 =
    ((16 * (A * B * (A + B)) ^ 2 : ℤ) : ℤ_[p]) by push_cast; ring, hdvdZ]
  intro h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rcases hpr.dvd_or_dvd h with h16 | h2
  · have : (p : ℤ) ∣ 2 ^ 4 := by simpa using h16
    have := hpr.dvd_of_dvd_pow this
    have : p ∣ 2 := by exact_mod_cast this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  · exact hndvd (hpr.dvd_of_dvd_pow h2)

/-- **The switch.** At an odd prime `p` and a coprime pair `A, B` (`C = A + B`):

* `p ∣ ABC`: the Frey curve mod `p` is a node (`Δ ≡ 0`, `c₄` a unit); `ε = (c/p) = ±1`; its smooth points number
  `p − ε` and, counting the node, `a_p = ε`; when `ε = 1` the smooth points are the group `𝔽_pˣ` (Mathlib's
  addition), with `−P` the inversion `u ↦ u⁻¹` (`uOf_neg`); when `ε = −1` they are the norm-one torus `μ_{p+1}` of
  any `L ∋ √c`; the conductor exponent is `1` (`frey_conductorExponent_bad`).
* `p ∤ ABC`: `Δ ≢ 0` (good reduction), the conductor exponent is `0`, and the Frobenius pair is on the spin circle:
  `|α| = √p`, `α + ᾱ = a_p`, `αᾱ = p`, and `a_p² < 4p` (P2M's Hasse theorem, `WeilConjectures.hasse_elliptic_curve`,
  through `RH.FreyStitch.freyAB_spin_circle` and `freyAB_matter`). -/
theorem frey_switch {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ℤ} (hAB : IsCoprime A B) :
    ((p : ℤ) ∣ A * B * (A + B) →
      (freyAB (A : ZMod p) (B : ZMod p)).Δ = 0 ∧ (freyAB (A : ZMod p) (B : ZMod p)).c₄ ≠ 0 ∧
      (frobSign p A B = 1 ∨ frobSign p A B = -1) ∧
      (Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point : ℤ) = p - frobSign p A B ∧
      (p : ℤ) + 1 - (Nat.card (freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point + 1) = frobSign p A B ∧
      (frobSign p A B = 1 → Nonempty ((freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point ≃+ Additive (ZMod p)ˣ)) ∧
      (frobSign p A B = -1 → ∀ (L : Type) [Field L] [DecidableEq L] (f : ZMod p →+* L) (s : L),
        s ^ 2 = f (freyC (A : ZMod p) (B : ZMod p)) →
        Nonempty ((freyAB (A : ZMod p) (B : ZMod p)).toAffine.Point ≃+ Additive (rootsOfUnity (p + 1) L)))) ∧
    (¬ (p : ℤ) ∣ A * B * (A + B) →
      (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0 ∧
      (freyAB A B).apOfModel p ^ 2 < 4 * (p : ℤ) ∧
      ∃ α : ℂ, ‖α‖ = √(p : ℝ) ∧ α + conj α = ((freyAB A B).apOfModel p : ℂ) ∧ α * conj α = (p : ℂ)) := by
  constructor
  · intro hdvd
    have hab := zmod_not_both_zero (p := p) hAB
    have h := zmod_abc_zero (p := p) hdvd
    have hK := ringChar_zmod_ne_two hp2
    refine ⟨freyAB_Δ_eq_zero hab h, freyAB_c₄_ne_zero hab h hK, frobSign_eq hAB hdvd,
      card_frey_mod_p hp2 hAB hdvd, ap_with_node_eq hp2 hAB hdvd,
      fun h1 => freyAB_split_units hab h hK ((frobSign_eq_one_iff hAB hdvd).mp h1), ?_⟩
    intro hm L _ _ f s hs
    have := freyAB_nonsplit_torus hab h hK hm f hs
    rwa [ZMod.card] at this
  · intro hndvd
    have hΔ : (freyAB (A : ZMod p) (B : ZMod p)).Δ ≠ 0 := by
      rw [freyAB_Δ]
      have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_zmod_ne_two hp2)
      have habc : (A : ZMod p) * B * (A + B) ≠ 0 := by
        intro h0
        apply hndvd
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; exact h0
      refine mul_ne_zero ?_ (pow_ne_zero 2 habc)
      rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]
      exact pow_ne_zero 4 h2
    have : (freyAB (A : ZMod p) (B : ZMod p)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
    obtain ⟨α, h1, h2, h3, -⟩ := freyAB_spin_circle (p := p) A B
    exact ⟨hΔ, (freyAB_matter (p := p) A B).1, α, h1, h2, h3⟩

end Switch

/-! ## The pair on the axis: Lucas, the vacuum, the boost, the horizon -/

section Axis

open Polynomial RH.LucasDiophantine

/-- **The Frobenius pair on the axis** `(ε, εp)`, `ε = ±1`: the Hecke factor `1 − ε(p + 1)T + pT²` is
`(1 − εT)(1 − εpT)`; its first factor is the Frey curve's local polynomial `1 − εT` (`frey_padic`). -/
theorem axis_factor (ε : ℤ) (hε : ε ^ 2 = 1) (p : ℕ) :
    (1 - C ε * X) * (1 - C (ε * p) * X) = 1 - C (ε * (p + 1)) * X + C (p : ℤ) * X ^ 2 := by
  have : C (ε ^ 2 * (p : ℤ)) = C (p : ℤ) := by rw [hε, one_mul]
  rw [← this]
  simp only [map_mul, map_add, map_pow, map_one, map_natCast]
  ring

/-- **The Lucas power sums of the axis pair**: `V_m(ε(p + 1), p) = εᵐ(pᵐ + 1)`; at `ε = 1` this is the record's
vacuum `lucasV_vacuum`, `V_m(p + 1, p) = pᵐ + 1`. -/
theorem lucasV_axis (ε : ℤ) (hε : ε ^ 2 = 1) (p : ℕ) (m : ℕ) :
    lucasV (ε * ((p : ℤ) + 1)) (p : ℤ) m = ε ^ m * ((p : ℤ) ^ m + 1) ∧
      lucasV ((p : ℤ) + 1) (p : ℤ) m = (p : ℤ) ^ m + 1 := by
  refine ⟨?_, lucasV_vacuum _ m⟩
  rw [lucasV_eq_of_roots (α := ε) (β := ε * p) (by ring) (by rw [← mul_assoc, ← sq, hε, one_mul]), mul_pow]
  ring

/-- **Hecke = Frobenius + Verschiebung**, `λ = α + p/α`: for `α ≠ 0`, `α + p/α = λ` exactly when `α` is a root of the
Hecke factor `X² − λX + p` (the Verschiebung is `p/Fr`, an inversion scaled by `p`). -/
theorem frobenius_add_verschiebung {F : Type*} [Field F] {α lam p : F} (hα : α ≠ 0) :
    α + p / α = lam ↔ α ^ 2 - lam * α + p = 0 := by
  constructor
  · intro h; rw [← h]; field_simp; ring
  · intro h; field_simp; linear_combination h

/-- **On the axis the Verschiebung is `εp`**: for `ε = ±1`, `p/ε = εp`, and `Fr + Ver = ε + p/ε = ε(p + 1)`. -/
theorem axis_verschiebung {F : Type*} [Field F] {ε : F} (hε : ε ^ 2 = 1) (p : F) :
    p / ε = ε * p ∧ ε + p / ε = ε * (p + 1) := by
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have h1 : p / ε = ε * p := by rw [div_eq_iff hε0]; linear_combination (-p) * hε
  exact ⟨h1, by rw [h1]; ring⟩

/-- **The split pair `(1, p)` is the vacuum, the photon, the Hawking–Page hole.** For a prime `p`:

* `p + 1 = 2√p cosh η`, `η = ½ log p` (`RH.BoostRotation.vacuum_eq`): on the axis the trace is a boost, where on the
  spin circle it is a rotation `2√p cos θ` (`RH.FreyStitch.freyAB_angle`);
* the Kerr hole of the photon `λ = p + 1` has `2π(T_L, T_R) = (cosh η, sinh η)` (`RH.KerrCFT.photon_temps`);
* in `AdS_{d+1}` with `d = 2p/(p − 1)` (degree `p`), the Hawking–Page radius `ρ = 1` and its exchange `ρ = 1/p` both
  sit at Hecke value `p + 1` (`RH.HorizonHecke.hecke_one`, `hecke_exchange`): the reciprocals of the split pair. -/
theorem split_pair_vacuum {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) + 1 = 2 * √(p : ℝ) * Real.cosh (RH.BoostRotation.rapidity p)) ∧
      (2 * Real.pi * RH.KerrCFT.tL (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) = Real.cosh (RH.BoostRotation.rapidity p) ∧
        2 * Real.pi * RH.KerrCFT.tR (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2) = Real.sinh (RH.BoostRotation.rapidity p)) ∧
      (let d : ℝ := 2 * p / (p - 1)
       2 < d ∧ RH.HorizonHecke.degree d = p ∧ RH.HorizonHecke.hecke d 1 = p + 1 ∧
         RH.HorizonHecke.hecke d (1 / p) = p + 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨RH.BoostRotation.vacuum_eq hp0, RH.KerrCFT.photon_temps hp1, ?_⟩
  intro d
  have hd1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hd : 2 < d := by
    show 2 < 2 * (p : ℝ) / (p - 1)
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hdeg : RH.HorizonHecke.degree d = p := by
    simp only [RH.HorizonHecke.degree, d]
    field_simp
    ring
  refine ⟨hd, hdeg, by rw [RH.HorizonHecke.hecke_one hd, hdeg], ?_⟩
  have hex := RH.HorizonHecke.hecke_exchange hd (ρ := 1) one_ne_zero
  rw [hdeg, mul_one] at hex
  rw [hex, RH.HorizonHecke.hecke_one hd, hdeg]

end Axis

/-! ## The Tate curve: the same inversion, the same node -/

section Tate

/-- `y² + xy = x³ + a`: the family of the twist ladder's Kloosterman sums; `Δ = −a(1 + 432a)`, `c₄ = 1`. -/
def kloostermanCurve {K : Type*} [Field K] (a : K) : WeierstrassCurve K := ⟨1, 0, 0, 0, a⟩

theorem kloostermanCurve_Δ {K : Type*} [Field K] (a : K) : (kloostermanCurve a).Δ = -a * (1 + 432 * a) := by
  simp only [kloostermanCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem kloostermanCurve_c₄ {K : Type*} [Field K] (a : K) : (kloostermanCurve a).c₄ = 1 := by
  simp only [kloostermanCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- **The `a = 0` member is a node**: `y² + xy = x³`, the cubic on which `TateCurve.nodal_xfun_yfun` puts the Tate
curve's `q = 0` points, has `Δ = 0`, `c₄ = 1`, and `y = y' − x'/2` takes it to the standard node
`y'² = x'²(x' + 1/4)`. -/
theorem kloostermanCurve_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (kloostermanCurve (0 : K)).Δ = 0 ∧ (kloostermanCurve (0 : K)).c₄ = 1 ∧
      (⟨1, 0, -(1 / 2), 0⟩ : VariableChange K) • kloostermanCurve (0 : K) = nodal ((1 / 2) ^ 2) := by
  refine ⟨by rw [kloostermanCurve_Δ]; ring, kloostermanCurve_c₄ 0, ?_⟩
  ext <;> simp [variableChange_def, kloostermanCurve, nodal] <;> field_simp <;> ring

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **The Cayley parameter is the Tate parameter at `q = 0`.** With `c = 1/4`, `s = 1/2`: the point of the node
whose Cayley coordinate is `u` (`t = s(1 + u)/(1 − u)`) has `x = TateCurve.xfun u = u/(1 − u)²` and
`y' = TateCurve.yfun u + x/2`, i.e. it is Tate's nodal point `(xfun u, yfun u)` on `y² + xy = x³`
(`TateCurve.nodal_xfun_yfun`) moved by `y' = y + x/2`. -/
theorem cayley_eq_tate (h2 : (2 : K) ≠ 0) {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    ((1 / 2 : K) * (1 + u) / (1 - u)) ^ 2 ≠ (1 / 2 : K) ^ 2 ∧
      cayley (1 / 2 : K) (some ((1 / 2 : K) * (1 + u) / (1 - u))) = u ∧
      ((1 / 2 : K) * (1 + u) / (1 - u)) ^ 2 - (1 / 2 : K) ^ 2 = TateCurve.xfun u ∧
      ((1 / 2 : K) * (1 + u) / (1 - u)) * (((1 / 2 : K) * (1 + u) / (1 - u)) ^ 2 - (1 / 2 : K) ^ 2) =
        TateCurve.yfun u + TateCurve.xfun u / 2 ∧
      TateCurve.yfun u ^ 2 + TateCurve.xfun u * TateCurve.yfun u = TateCurve.xfun u ^ 3 := by
  have h1 : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hs : (1 / 2 : K) ≠ 0 := by simp [h2]
  have htt : ((1 / 2 : K) * (1 + u) / (1 - u)) ^ 2 ≠ (1 / 2 : K) ^ 2 := by
    rw [div_pow, mul_pow, Ne, div_eq_iff (pow_ne_zero 2 h1)]
    intro h
    have : (1 / 2 : K) ^ 2 * (2 * 2) * u = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'')
      · exact h2 (by simpa using mul_self_eq_zero.mp h'')
    · exact hu0 h'
  refine ⟨htt, ?_, ?_, ?_, TateCurve.nodal_xfun_yfun hu1⟩
  · simp only [cayley]
    rw [div_eq_iff (add_ne_of_sq_ne htt)]
    field_simp
    ring
  · simp only [TateCurve.xfun]
    field_simp
    ring
  · simp only [TateCurve.xfun, TateCurve.yfun]
    field_simp
    ring

/-- **The inversion twist on the Tate curve.** At `q = 0` (the node): `x(u⁻¹) = x(u)` and `y(u⁻¹) = −y(u) − x(u)`,
the negation of `y² + xy = x³`. At `0 < |q| < 1` (the Tate curve `𝔾_m/q^ℤ` of the FLT tree): the same two laws,
`TateCurve.pointX_inv` and `TateCurve.pointY_inv`. So `u ↦ u⁻¹` is `P ↦ −P` on the node and on the Tate curve. -/
theorem tate_inversion [CompleteSpace K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) {q : K} (hq0 : q ≠ 0)
    (hq : ‖q‖₊ < 1) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) :
    (TateCurve.xfun u⁻¹ = TateCurve.xfun u ∧ TateCurve.yfun u⁻¹ = -TateCurve.yfun u - TateCurve.xfun u) ∧
      (TateCurve.pointX q u⁻¹ = TateCurve.pointX q u ∧
        TateCurve.pointY q u⁻¹ = -TateCurve.pointY q u - TateCurve.pointX q u) := by
  have h1 : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have h1' : (1 : K) - u⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hu1; rw [← inv_inv u, ← h, inv_one]
  refine ⟨⟨TateCurve.xfun_inv hu0 hu1, ?_⟩, TateCurve.pointX_inv hq0 hu0 hu, TateCurve.pointY_inv hq0 hq hu0 hu⟩
  simp only [TateCurve.yfun, TateCurve.xfun]
  have h3 : (1 - u⁻¹) = -(1 - u) / u := by field_simp; ring
  rw [h3]
  field_simp
  ring

end Tate

/-! ## Torsion of the split node: the roots of unity -/

section Torsion

variable {K : Type*} [Field K] [DecidableEq K] (hK : ringChar K ≠ 2) {s : K} (hs : s ≠ 0)
include hK hs

/-- **The `n`-torsion of the split node is `μ_n`**: `n • P = 0` exactly when `u(P)ⁿ = 1`. On the Tate curve the
`ℓ`-torsion is `ζⁱ tʲ`, `tˡ = q` (`TateCurve.eq_zero_or_eq_tateParam_unconditional` of the FLT tree); at the node
(`q → 0`) only the roots of unity `ζⁱ` survive as smooth points. -/
theorem nsmul_eq_zero_iff (n : ℕ) (P : (nodal (s ^ 2)).toAffine.Point) :
    n • P = 0 ↔ uOf s P ^ n = 1 := by
  rw [← (toUnits hK hs).map_eq_zero_iff, map_nsmul, ← toUnits_apply hK hs]
  constructor
  · intro h
    have := congrArg (fun z => ((Additive.toMul z : Kˣ) : K)) h
    simpa [toMul_nsmul] using this
  · intro h
    apply Additive.toMul.injective
    ext
    simpa [toMul_nsmul] using h

end Torsion


end RH.FreyCollapse
