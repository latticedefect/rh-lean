import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaEquality
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ExtremalCoeffTwo
import SpherePacking.ModularForms.EisensteinBase

/-!
# The Leech lattice theta series equals `E₄³ − 720 Δ`

This file records the classical identity

  `Θ_Leech = E₄³ − 720 Δ`

for the Leech lattice `L ⊆ ℝ²⁴`, at the same standard as the E₈ side
`theta_E8_is_E4 : (E₄ : ℍ → ℂ) = thetaE4` in `ClassicalRH.GeometricRH`.

`Θ_Leech` is `thetaSeriesUHP LeechLattice`, `E₄` is the weight-4 level-1 Eisenstein series
(`SpherePacking.ModularForms.E₄`), and `Δ` is the Ramanujan cusp form
(`SpherePacking.ModularForms.Delta`).  The right-hand side `E₄³ − 720 Δ` is the unique weight-12
level-1 modular form with `q`-expansion `1 + 0·q + 196560 q² + …`; matching the `q⁰` and `q¹`
coefficients of the Leech theta series (which are `1` and `0` because the Leech lattice is even,
unimodular and rootless) forces the two to agree, since the space of weight-12 level-1 modular
forms with vanishing `q⁰` and `q¹` coefficients is trivial.

The infrastructure is reused from the sphere-packing corpus:
the modular-form coefficient comparison lemmas of
`SpherePacking.Dim24.…RootlessCase.ThetaEquality` (the same lemmas that drive the Niemeier
rootless classification), the `q`-expansion algebra of
`SpherePacking.ModularForms.QExpansionLemmas`, and the explicit `q`-expansions of `E₄` and `Δ`.

## Main statements
* `ClassicalRH.LeechTheta.thetaLeech_eq_extremalE4Delta` — modular-form / pointwise identity.
* `ClassicalRH.LeechTheta.leech_theta_eq_E4_cubed_sub_720_delta` — the classical identity as a
  statement about complex-valued functions on `ℍ`.
-/

open Complex UpperHalfPlane
open SlashInvariantFormClass ModularFormClass
open scoped RealInnerProductSpace
open scoped CongruenceSubgroup MatrixGroups ModularForm BigOperators
open SpherePacking.Dim24
open SpherePacking.Dim24.Uniqueness.RigidityClassify
open SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless

namespace ClassicalRH.LeechTheta

noncomputable section

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ### The extremal weight-12 modular form `E₄³ − 720 Δ` -/

/-- `E₄³` as a weight-12 level-1 modular form (weight `4 + (4 + 4)` is definitionally `12`). -/
def E4cubedRH : ModularForm Γ(1) 12 :=
  E₄.mul (E₄.mul E₄)

/-- The Ramanujan cusp form `Δ` viewed as a weight-12 modular form. -/
def DeltaMFRH : ModularForm Γ(1) 12 :=
  ModForm_mk Γ(1) 12 Delta

/-- The extremal weight-12 modular form `E₄³ − 720 Δ`. -/
def extremalE4Delta : ModularForm Γ(1) 12 :=
  E4cubedRH - (720 : ℂ) • DeltaMFRH

/-! ### `q`-expansion coefficients of `E₄³` -/

/-- Constant `q`-coefficient of `E₄²` is `1`. -/
lemma E4sq_coeff_zero : (qExpansion 1 (E₄.mul E₄)).coeff 0 = 1 := by
  rw [← Nat.cast_one (R := ℝ), qExpansion_mul_coeff]
  rw [PowerSeries.coeff_mul]
  simp [Finset.antidiagonal_zero, E4_q_exp_zero]

/-- Constant `q`-coefficient of `E₄³` is `1`. -/
lemma E4cubed_coeff_zero : (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 0 = 1 := by
  rw [← Nat.cast_one (R := ℝ), qExpansion_mul_coeff]
  rw [PowerSeries.coeff_mul]
  simp [Finset.antidiagonal_zero, E4_q_exp_zero]
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (E4sq_coeff_zero : (qExpansion 1 (E₄.mul E₄)).coeff 0 = 1)

/-- The `q¹` coefficient of `E₄³` is `720` (`3 · 240` by the binomial expansion of the cube). -/
lemma E4cubed_coeff_one : (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 1 = 720 := by
  rw [← Nat.cast_one (R := ℝ), qExpansion_mul_coeff]
  rw [PowerSeries.coeff_mul, antidiagonal_one]
  have h0 := E4_q_exp_zero
  have h1 := E4_q_exp_one
  have h0' : (qExpansion 1 (E₄.mul E₄)).coeff 0 = (1 : ℂ) := by
    simpa using E4sq_coeff_zero
  have h1' : (qExpansion 1 (E₄.mul E₄)).coeff 1 = 480 := by
    simpa using (E4_sq_q_exp_one : (qExpansion 1 (E₄.mul E₄)).coeff 1 = 480)
  simp [h0, h1, h0', h1']
  ring

/-! ### `q`-expansion coefficients of `Δ` as a modular form -/

/-- The underlying function of `DeltaMFRH` is that of `Δ`, so their `q`-expansions agree. -/
lemma qExpansion_DeltaMFRH : qExpansion 1 DeltaMFRH = qExpansion 1 Delta := by
  apply qExpansion_ext2 DeltaMFRH Delta
  rfl

/-- Constant `q`-coefficient of `Δ` (as a modular form) is `0`: `Δ` is a cusp form. -/
lemma DeltaMFRH_coeff_zero : (qExpansion 1 DeltaMFRH).coeff 0 = 0 := by
  have hh : (0 : ℝ) < (1 : ℝ) := zero_lt_one_real
  have hΓ : (1 : ℝ) ∈ (Γ(1) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_Gamma1
  have h0 : cuspFunction (1 : ℝ) Delta 0 = (0 : ℂ) :=
    CuspFormClass.cuspFunction_apply_zero (f := Delta) (h := (1 : ℝ)) hh hΓ
  have hval : UpperHalfPlane.valueAtInfty (Delta : ℍ → ℂ) = (0 : ℂ) :=
    (ModularFormClass.cuspFunction_apply_zero (f := Delta) (h := (1 : ℝ)) hh hΓ).symm.trans h0
  have hΔ : (qExpansion (1 : ℝ) Delta).coeff 0 = (0 : ℂ) := by
    simp [ModularFormClass.qExpansion_coeff_zero (f := Delta) (h := (1 : ℝ)) hh hΓ, hval]
  simpa [qExpansion_DeltaMFRH] using hΔ

/-- The `q¹` coefficient of `Δ` (as a modular form) is `1`. -/
lemma DeltaMFRH_coeff_one : (qExpansion 1 DeltaMFRH).coeff 1 = 1 := by
  simpa [qExpansion_DeltaMFRH] using (Delta_q_one_term : (qExpansion 1 Delta).coeff 1 = 1)

/-! ### `q`-expansion coefficients of the extremal form `E₄³ − 720 Δ` -/

/-- Constant `q`-coefficient of `E₄³ − 720 Δ` is `1`. -/
lemma extremalE4Delta_coeff_zero : (qExpansion 1 extremalE4Delta).coeff 0 = 1 := by
  have hF0 : (qExpansion 1 E4cubedRH).coeff 0 = 1 := by
    simpa using
      (E4cubed_coeff_zero : (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 0 = 1)
  have hG0 : (qExpansion 1 DeltaMFRH).coeff 0 = 0 := DeltaMFRH_coeff_zero
  have hsub :
      qExpansion 1 extremalE4Delta =
        qExpansion 1 E4cubedRH - qExpansion 1 ((720 : ℂ) • DeltaMFRH) := by
    simpa using (qExpansion_sub1 (f := E4cubedRH) (g := (720 : ℂ) • DeltaMFRH))
  have hsmul0 :
      (qExpansion 1 ((720 : ℂ) • DeltaMFRH)).coeff 0 =
        (720 : ℂ) * (qExpansion 1 DeltaMFRH).coeff 0 := by
    have hqs : qExpansion 1 ((720 : ℂ) • DeltaMFRH) = (720 : ℂ) • qExpansion 1 DeltaMFRH := by
      simpa using
        (qExpansion_smul2 (n := 1) (k := (12 : ℤ)) (a := (720 : ℂ)) (f := DeltaMFRH)).symm
    have := congrArg (fun P : PowerSeries ℂ => P.coeff 0) hqs
    simpa [smul_eq_mul] using this
  have hval : (qExpansion 1 extremalE4Delta).coeff 0 =
      (qExpansion 1 E4cubedRH).coeff 0 - (qExpansion 1 ((720 : ℂ) • DeltaMFRH)).coeff 0 := by
    simp [hsub]
  simp [hval, hF0, hG0, hsmul0]

/-- The `q¹` coefficient of `E₄³ − 720 Δ` is `0` (`720 − 720 · 1`). -/
lemma extremalE4Delta_coeff_one : (qExpansion 1 extremalE4Delta).coeff 1 = 0 := by
  have hG1 : (qExpansion 1 DeltaMFRH).coeff 1 = 1 := DeltaMFRH_coeff_one
  have hF1 : (qExpansion 1 E4cubedRH).coeff 1 = 720 := by
    simpa using
      (E4cubed_coeff_one : (qExpansion 1 (E₄.mul (E₄.mul E₄))).coeff 1 = 720)
  have hsub :
      qExpansion 1 extremalE4Delta =
        qExpansion 1 E4cubedRH - qExpansion 1 ((720 : ℂ) • DeltaMFRH) := by
    simpa using (qExpansion_sub1 (f := E4cubedRH) (g := (720 : ℂ) • DeltaMFRH))
  have hsmul1 :
      (qExpansion 1 ((720 : ℂ) • DeltaMFRH)).coeff 1 =
        (720 : ℂ) * (qExpansion 1 DeltaMFRH).coeff 1 := by
    have hqs : qExpansion 1 ((720 : ℂ) • DeltaMFRH) = (720 : ℂ) • qExpansion 1 DeltaMFRH := by
      simpa using
        (qExpansion_smul2 (n := 1) (k := (12 : ℤ)) (a := (720 : ℂ)) (f := DeltaMFRH)).symm
    have := congrArg (fun P : PowerSeries ℂ => P.coeff 1) hqs
    simpa [smul_eq_mul] using this
  have hval : (qExpansion 1 extremalE4Delta).coeff 1 =
      (qExpansion 1 E4cubedRH).coeff 1 - (qExpansion 1 ((720 : ℂ) • DeltaMFRH)).coeff 1 := by
    simp [hsub]
  simp [hval, hF1, hG1, hsmul1]

/-! ### Pointwise value of the extremal form -/

/-- The extremal form evaluates pointwise to `E₄ z ^ 3 − 720 · Δ z`. -/
lemma extremalE4Delta_apply (z : ℍ) :
    extremalE4Delta z = (E₄ z) ^ 3 - 720 * Delta z := by
  have hmul : E4cubedRH z = E₄ z * (E₄ z * E₄ z) := by
    show (E₄.mul (E₄.mul E₄)) z = E₄ z * (E₄ z * E₄ z)
    rw [ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_mul, Pi.mul_apply]
  have hsmul : ((720 : ℂ) • DeltaMFRH) z = 720 * Delta z := rfl
  rw [show extremalE4Delta = E4cubedRH - (720 : ℂ) • DeltaMFRH from rfl,
    ModularForm.sub_apply, hmul, hsmul]
  ring

/-! ### The Leech theta series equals the extremal form -/

/-- **`Θ_Leech = E₄³ − 720 Δ` at the level of modular forms (pointwise on `ℍ`).**

The Leech lattice is even, unimodular and rootless, so its theta series — a weight-12 level-1
modular form — has `q⁰`-coefficient `1` and `q¹`-coefficient `0`.  The extremal form `E₄³ − 720 Δ`
has the same two coefficients, and a weight-12 level-1 modular form with vanishing `q⁰` and `q¹`
coefficients is identically zero, so the two forms agree. -/
lemma thetaLeech_eq_extremalE4Delta :
    ∀ z : ℍ, thetaSeriesUHP LeechLattice z = extremalE4Delta z := by
  haveI : DiscreteTopology LeechLattice :=
    instDiscreteTopology_of_even_rootless (L := LeechLattice) leech_evenNormSq leech_rootless
  haveI : IsZLattice ℝ LeechLattice :=
    IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := LeechLattice) leech_unimodular
  obtain ⟨fLeech, hfLeech⟩ :=
    thetaSeries_is_modularForm_weight12 (L := LeechLattice) leech_evenNormSq leech_unimodular
  -- The difference `extremalE4Delta − fLeech` has vanishing `q⁰` and `q¹` coefficients.
  have hg0 : (qExpansion 1 (extremalE4Delta - fLeech)).coeff 0 = 0 := by
    have h0L : (qExpansion 1 fLeech).coeff 0 = 1 := by
      simpa using
        qExpansion_coeff_zero_thetaSeries (L := LeechLattice) leech_evenNormSq fLeech hfLeech
    rw [qExpansion_sub1, map_sub, extremalE4Delta_coeff_zero, h0L, sub_self]
  have hg1 : (qExpansion 1 (extremalE4Delta - fLeech)).coeff 1 = 0 := by
    have h1L : (qExpansion 1 fLeech).coeff 1 = 0 := by
      simpa using
        qExpansion_coeff_one_thetaSeries_of_rootless (L := LeechLattice) leech_evenNormSq
          leech_rootless fLeech hfLeech
    rw [qExpansion_sub1, map_sub, extremalE4Delta_coeff_one, h1L, sub_zero]
  -- Hence the difference is the zero modular form, so the two forms coincide.
  have hgzero : extremalE4Delta - fLeech = 0 :=
    modularForm_eq_zero_of_qExpansion_coeff_zero_eq_zero_of_qExpansion_coeff_one_eq_zero
      (g := extremalE4Delta - fLeech) hg0 hg1
  have hEq : extremalE4Delta = fLeech := sub_eq_zero.mp hgzero
  intro z
  rw [hEq, hfLeech z]

/-- **The classical identity `Θ_Leech = E₄³ − 720 Δ`.**

For every `z` in the upper half-plane, the Leech lattice theta series equals `E₄ z ^ 3 − 720 Δ z`.
This is the rank-24 analogue of `ClassicalRH.GeometricRH.theta_E8_is_E4`
(`(E₄ : ℍ → ℂ) = thetaE4`), identifying the Leech theta series with a modular form built from the
weight-4 Eisenstein series and the Ramanujan discriminant. -/
theorem leech_theta_eq_E4_cubed_sub_720_delta (z : ℍ) :
    thetaSeriesUHP LeechLattice z = (E₄ z) ^ 3 - 720 * Delta z := by
  rw [thetaLeech_eq_extremalE4Delta z, extremalE4Delta_apply z]

end

end ClassicalRH.LeechTheta
