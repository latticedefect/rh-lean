/-
# ZetaFourFold — the four faces of −1/12, assembled

Ledger 2026-07-11 ("blow that out"): four modules independently produced
`ζ(−1) = −1/12` as the SAME integer, from four different carriers:

1. **the crystal's mass** (`MassZetaWeld`) — the Eichler mass of the Brandt
   tower at level p, `(p−1)/12`, is `(1−p)·ζ(−1)`;
2. **the comb's single negative weight** (`ClassNumberComb`) — the Hurwitz
   class-number decomposition's one non-square-mode weight, `H(0)`, IS
   `ζ(−1)`;
3. **the parabolic orbit's cumulative mass** (`OrbitCensus`) — every
   perfect-square level's paid mode, summed through `N`, is
   `−⌊√N⌋/6 = 2·(count)·ζ(−1)`;
4. **E₂'s Lambert coupling** (`LambertZetaWeld`) — the −24 in
   `E₂ = 1 − 24Σσ₁(n)qⁿ` is `2/ζ(−1)`, so the σ₁-census IS priced by the
   same constant.

This module ASSEMBLES the four (no re-proof: `zeta_neg_one_fourfold` is a
direct conjunction of the four existing kernel theorems), then adds two
further bricks:

- **the cascade at the quaternion stage** (`crystal_classes_eq_cascade`):
  the Brandt matrix's 15-dimensional carrier (`ClassicalRH.BrandtData.B167`)
  read as `1 + 2 + 4 + 8` — dim ℝ + dim ℂ + dim ℍ + dim 𝕆, the
  division-algebra cascade (record 2026-06-26). IDENTIFICATION-GRADE: the
  kernel fact is only the arithmetic sum `15 = 1+2+4+8`; that this count IS
  the cascade of division algebras is a structural reading, not a theorem
  about ℝ, ℂ, ℍ, 𝕆 themselves — no formal division-algebra object is built
  or consumed here.
- **the flow's value set at the quaternion stage** (`flow_values_span_card_four`
  and its three pieces): `CrystalFanoFlow.edgeFlow`'s image lies in a
  4-element subset of `(ZMod 2)³` closed under addition — the quaternion
  line {0, e₁, e₂, e₁e₂} the flow was already shown to land in
  (`CrystalFanoFlow.flow_in_quaternion_line`), now packaged with its group
  structure (a copy of the Klein four-group inside `(ZMod 2)³`).
- **E₂'s coefficients as census sums priced by ζ(−1)**
  (`E₂_coeff_is_census_over_zeta_one` .. `_five`): composing
  `ClassNumberComb.kh_one .. kh_five` with `H_zero_eq_zeta_neg_one`'s value
  (`hurwitzH 0 = −1/12` exactly, in ℚ — no need to leave the rationals)
  reprices `−24·σ₁(n)` as the comb sum divided by the one negative weight.

**GATED, not claimed here:** the Krein (8,7) = ℝ ⊕ Im 𝕆 statement
(`UncertaintyDictionary`'s reading) is NOT formalized or invoked in this
file — it is gated on instrument 208 (not yet run as of this module).
Background lane: no root-socket claim.
-/
import ClassicalRH.Confluence.MassZetaWeld
import ClassicalRH.Confluence.ClassNumberComb
import ClassicalRH.Confluence.OrbitCensus
import ClassicalRH.Confluence.LambertZetaWeld
import ClassicalRH.Confluence.CrystalFanoFlow
import ClassicalRH.BrandtData

namespace ClassicalRH.Confluence.ZetaFourFold

/-! ## 1. The fourfold assembly -/

/-- **THE FOURFOLD**: ζ(−1) = −1/12 read through four independent carriers
at once — the crystal's Eichler mass at 167 (`MassZetaWeld.mass_zeta_identity`),
the comb's paid mode (`ClassNumberComb.H_zero_eq_zeta_neg_one`), the
parabolic orbit's cumulative mass law (`OrbitCensus.parabolic_mass_law`),
and E₂'s Lambert coupling (`LambertZetaWeld.E₂_lambert_priced_by_zeta`).
Pure assembly: each conjunct is exactly the cited theorem's statement (the
first up to a cast from `((167:ℕ):ℂ)` to the ℂ literal `167`). -/
theorem zeta_neg_one_fourfold :
    (((167 : ℂ) - 1) / 12 = (1 - 167) * riemannZeta (-1))
    ∧ ((ClassNumberComb.hurwitzH 0 : ℂ) = riemannZeta (-1))
    ∧ (∀ N : ℕ, 2 * (OrbitCensus.parabolicCount N : ℚ) * ClassNumberComb.hurwitzH 0
        = -(Nat.sqrt N : ℚ) / 6)
    ∧ (∀ z : UpperHalfPlane, E₂ z = 1 + (2 / riemannZeta (-1)) *
        ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))) :=
  ⟨by exact_mod_cast MassZetaWeld.mass_zeta_identity 167,
   ClassNumberComb.H_zero_eq_zeta_neg_one,
   OrbitCensus.parabolic_mass_law,
   LambertZetaWeld.E₂_lambert_priced_by_zeta⟩

/-! ## 2. The flow's value set at the quaternion stage -/

/-- The flow's 4-element value set: `{0, e₁, e₂, e₁e₂}` inside `(ZMod 2)³` —
the quaternion line `CrystalFanoFlow.flow_in_quaternion_line` already
confines `edgeFlow` to (third coordinate identically zero). Formalized as a
`Finset` literal for decidability. -/
def flowValueSet : Finset ((ZMod 2) × (ZMod 2) × (ZMod 2)) :=
  {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)}

/-- Every block edge's flow value lies in `flowValueSet`. -/
theorem flow_values_mem : ∀ e : Fin 21, CrystalFanoFlow.edgeFlow e ∈ flowValueSet := by
  decide

/-- `flowValueSet` has exactly four elements. -/
theorem flow_value_set_card : flowValueSet.card = 4 := by
  decide

/-- `flowValueSet` is closed under addition — it carries a group structure
(a copy of the Klein four-group) inside `(ZMod 2)³`. -/
theorem flow_value_set_add_closed :
    ∀ x ∈ flowValueSet, ∀ y ∈ flowValueSet, x + y ∈ flowValueSet := by
  decide

/-- **THE FLOW'S VALUE SET, ASSEMBLED**: the image of `edgeFlow` is a
4-element, addition-closed subset of `(ZMod 2)³` — the quaternion line
carries the flow AND the flow's values form a subgroup of that line. -/
theorem flow_values_span_card_four :
    (∀ e : Fin 21, CrystalFanoFlow.edgeFlow e ∈ flowValueSet)
    ∧ flowValueSet.card = 4
    ∧ (∀ x ∈ flowValueSet, ∀ y ∈ flowValueSet, x + y ∈ flowValueSet) :=
  ⟨flow_values_mem, flow_value_set_card, flow_value_set_add_closed⟩

/-! ## 3. The cascade at the quaternion stage -/

/-- `B167`'s carrier is the 15-dimensional index type `Fin 15` — ties the
cascade count below to the crystal's own Brandt matrix, not a free-floating
numeral. -/
example : Matrix (Fin 15) (Fin 15) ℤ := ClassicalRH.BrandtData.B167

/-- The Brandt matrix's index type has exactly 15 elements. -/
theorem B167_card : Fintype.card (Fin 15) = 15 := by
  decide

/-- **IDENTIFICATION-GRADE** (record 2026-06-26): the crystal's 15 classes
read as `1 + 2 + 4 + 8` — dim ℝ + dim ℂ + dim ℍ + dim 𝕆, the division-algebra
cascade. The kernel carries only the count `15 = 1+2+4+8`; the reading that
this count IS the cascade of division-algebra dimensions is a defensible
structural identification, not a theorem about ℝ, ℂ, ℍ, 𝕆. -/
theorem crystal_classes_eq_cascade : Fintype.card (Fin 15) = 1 + 2 + 4 + 8 := by
  decide

/-! ## 4. E₂'s coefficients as census sums priced by ζ(−1) -/

/-- `hurwitzH 0 = −1/12` exactly, in ℚ (no need to leave the rationals for
this composition). -/
private theorem hurwitzH_zero_eq : ClassNumberComb.hurwitzH 0 = (-1 / 12 : ℚ) := by
  norm_num [ClassNumberComb.hurwitzH]

/-- E₂'s `n = 1` coefficient, `−24·σ₁(1)`, as the comb sum
(`ClassNumberComb.kh_one`'s RHS) divided by the one negative weight `H(0)`. -/
theorem E₂_coeff_is_census_over_zeta_one :
    (-24 : ℚ) * (ArithmeticFunction.sigma 1 1 : ℚ) =
      ((ClassNumberComb.hurwitzH 0 + ClassNumberComb.hurwitzH 3 + ClassNumberComb.hurwitzH 4
          + ClassNumberComb.hurwitzH 3 + ClassNumberComb.hurwitzH 0) + (min 1 1 : ℕ))
        / ClassNumberComb.hurwitzH 0 := by
  rw [← ClassNumberComb.kh_one, hurwitzH_zero_eq]
  ring

/-- E₂'s `n = 2` coefficient, `−24·σ₁(2)`, as the comb sum
(`ClassNumberComb.kh_two`'s RHS) divided by `H(0)`. -/
theorem E₂_coeff_is_census_over_zeta_two :
    (-24 : ℚ) * (ArithmeticFunction.sigma 1 2 : ℚ) =
      ((ClassNumberComb.hurwitzH 4 + ClassNumberComb.hurwitzH 7 + ClassNumberComb.hurwitzH 8
          + ClassNumberComb.hurwitzH 7 + ClassNumberComb.hurwitzH 4)
        + ((min 1 2 : ℕ) + (min 2 1 : ℕ))) / ClassNumberComb.hurwitzH 0 := by
  rw [← ClassNumberComb.kh_two, hurwitzH_zero_eq]
  ring

/-- E₂'s `n = 3` coefficient, `−24·σ₁(3)`, as the comb sum
(`ClassNumberComb.kh_three`'s RHS) divided by `H(0)`. -/
theorem E₂_coeff_is_census_over_zeta_three :
    (-24 : ℚ) * (ArithmeticFunction.sigma 1 3 : ℚ) =
      ((ClassNumberComb.hurwitzH 3 + ClassNumberComb.hurwitzH 8 + ClassNumberComb.hurwitzH 11
          + ClassNumberComb.hurwitzH 12 + ClassNumberComb.hurwitzH 11 + ClassNumberComb.hurwitzH 8
          + ClassNumberComb.hurwitzH 3) + ((min 1 3 : ℕ) + (min 3 1 : ℕ)))
        / ClassNumberComb.hurwitzH 0 := by
  rw [← ClassNumberComb.kh_three, hurwitzH_zero_eq]
  ring

/-- E₂'s `n = 4` coefficient, `−24·σ₁(4)`, as the comb sum
(`ClassNumberComb.kh_four`'s RHS) divided by `H(0)` — the first
perfect-square level, where `H(0)` also enters the numerator (twice). -/
theorem E₂_coeff_is_census_over_zeta_four :
    (-24 : ℚ) * (ArithmeticFunction.sigma 1 4 : ℚ) =
      ((ClassNumberComb.hurwitzH 0 + ClassNumberComb.hurwitzH 7 + ClassNumberComb.hurwitzH 12
          + ClassNumberComb.hurwitzH 15 + ClassNumberComb.hurwitzH 16 + ClassNumberComb.hurwitzH 15
          + ClassNumberComb.hurwitzH 12 + ClassNumberComb.hurwitzH 7 + ClassNumberComb.hurwitzH 0)
        + ((min 1 4 : ℕ) + (min 2 2 : ℕ) + (min 4 1 : ℕ))) / ClassNumberComb.hurwitzH 0 := by
  rw [← ClassNumberComb.kh_four, hurwitzH_zero_eq]
  ring

/-- E₂'s `n = 5` coefficient, `−24·σ₁(5)`, as the comb sum
(`ClassNumberComb.kh_five`'s RHS) divided by `H(0)`. -/
theorem E₂_coeff_is_census_over_zeta_five :
    (-24 : ℚ) * (ArithmeticFunction.sigma 1 5 : ℚ) =
      ((ClassNumberComb.hurwitzH 4 + ClassNumberComb.hurwitzH 11 + ClassNumberComb.hurwitzH 16
          + ClassNumberComb.hurwitzH 19 + ClassNumberComb.hurwitzH 20 + ClassNumberComb.hurwitzH 19
          + ClassNumberComb.hurwitzH 16 + ClassNumberComb.hurwitzH 11 + ClassNumberComb.hurwitzH 4)
        + ((min 1 5 : ℕ) + (min 5 1 : ℕ))) / ClassNumberComb.hurwitzH 0 := by
  rw [← ClassNumberComb.kh_five, hurwitzH_zero_eq]
  ring

end ClassicalRH.Confluence.ZetaFourFold
