/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1).

The Mathlib used by Sphere-Packing-Lean has `Mathlib.NumberTheory.ModularForms.RamanujanFormula`
(`Derivative.normalizedDerivOfComplex_E₂`, `_E₄`, `_E₆`: Ramanujan's identities for `D = (2πi)⁻¹ d/dz`);
this pin does not. This file proves them, following the project's own earlier
`RamanujanIdentities.lean` / `SerreDerivativeSlash.lean` (upstream commit 42bf3dbec3, Apache-2.0),
adapted to this pin's `Derivative.serreDerivative` API.

Strategy: `∂₁ E₂`, `∂₄ E₄`, `∂₆ E₆` are level-one modular forms of weights 4, 6, 8, which are
one-dimensional, so each is a scalar multiple of the generator; the scalar is read off at `i∞`.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SpherePacking.ModularForms.EisensteinAsymptotics
public import SpherePacking.ModularForms.DimensionFormulas
public import SpherePacking.Tactic.TendstoCont

open UpperHalfPlane hiding I
open ModularForm hiding E₄ E₆
open Real Complex CongruenceSubgroup Filter SlashInvariantFormClass ModularFormClass SlashAction
open scoped Manifold MatrixGroups

namespace Derivative

@[expose] public noncomputable section

/-! ## Derivative of the anomaly function `D₂` -/

/-- `D (D₂ γ) = -c² / (c z + d)²`. -/
lemma D_D2 (γ : SL(2, ℤ)) (z : ℍ) :
    D (EisensteinSeries.D2 γ) z = -(γ 1 0 : ℂ) ^ 2 / (denom γ z) ^ 2 := by
  have hz : denom γ z ≠ 0 := denom_ne_zero γ z
  set F : ℍ → ℂ := fun _ => 1 with hF
  have hFm : MDiff F := mdifferentiable_const
  have h1 := congrFun (normalizedDerivOfComplex_SL_slash (k := 1) hFm (γ := γ)) z
  have hDF : D F = 0 := normalizedDerivOfComplex_const 1
  have hslash : ∀ w, (F ∣[(1 : ℤ)] γ) w = (denom γ w)⁻¹ := fun w => by
    simp [hF, ModularForm.SL_slash_apply]
  have hmd : MDiff (F ∣[(1 : ℤ)] γ) := by
    have h := (mdifferentiable_const (c := (1 : ℂ))).div
      ((UpperHalfPlane.contMDiff_denom (n := 1) _).mdifferentiable one_ne_zero)
      (fun w => denom_ne_zero γ w)
    have heq : (F ∣[(1 : ℤ)] γ) = (fun _ : ℍ => (1 : ℂ)) / fun τ : ℍ => denom γ τ := by
      ext w; simp [hslash]
    rw [heq]
    exact h
  have hD2 : EisensteinSeries.D2 γ = (2 * π * I * (γ 1 0 : ℂ)) • (F ∣[(1 : ℤ)] γ) := by
    ext w; simp [EisensteinSeries.D2, hslash, div_eq_mul_inv]
  rw [hD2, normalizedDerivOfComplex_smul _ _ hmd]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1, hDF]
  simp only [Pi.sub_apply, Pi.zero_apply, SlashAction.zero_slash, hslash]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- `D₂ γ` is `MDifferentiable`. -/
lemma mdifferentiable_D2 (γ : SL(2, ℤ)) : MDiff (EisensteinSeries.D2 γ) := by
  have : EisensteinSeries.D2 γ = fun w : ℍ => (2 * π * I * (γ 1 0 : ℂ)) / denom γ w := rfl
  rw [this]
  exact mdifferentiable_const.div ((UpperHalfPlane.contMDiff_denom (n := 1) _).mdifferentiable one_ne_zero)
    (fun w => denom_ne_zero γ w)

/-! ## Slash invariance of `∂₁ E₂` -/

/-- The Serre derivative `∂₁ E₂` is weight-4 slash-invariant under `SL(2, ℤ)`, although `E₂` is
not modular: the anomaly terms cancel. -/
lemma serreDerivative_one_E2_slash_invariant (γ : SL(2, ℤ)) :
    (serreDerivative 1 EisensteinSeries.E2) ∣[(4 : ℤ)] γ = serreDerivative 1 EisensteinSeries.E2 := by
  have hE2 : MDiff EisensteinSeries.E2 := E2_mdifferentiable
  have hserre12 : serreDerivative 1 EisensteinSeries.E2 =
      serreDerivative 2 EisensteinSeries.E2 +
        (1 / 12 : ℂ) • (EisensteinSeries.E2 * EisensteinSeries.E2) := by
    ext z; simp only [serreDerivative, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hequiv := serreDerivative_slash_equivariant (k := 2) hE2 (γ := γ)
  have hE2slash := EisensteinSeries.E2_slash_action γ
  have hprod := ModularForm.mul_slash_SL2 (2 : ℤ) (2 : ℤ) γ EisensteinSeries.E2 EisensteinSeries.E2
  ext z
  rw [hserre12]
  simp only [SlashAction.add_slash, Pi.add_apply, ModularForm.SL_smul_slash, Pi.smul_apply,
    smul_eq_mul]
  rw [show (serreDerivative 2 EisensteinSeries.E2 ∣[(4 : ℤ)] γ) z =
        serreDerivative 2 (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z by
        simpa using congrFun hequiv z,
      show ((EisensteinSeries.E2 * EisensteinSeries.E2) ∣[(4 : ℤ)] γ) z =
        (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z * (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z by
        simpa using congrFun hprod z]
  set α := (1 : ℂ) / (2 * riemannZeta 2) with hα_def
  have hE2slash_fun : (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) =
      EisensteinSeries.E2 - α • EisensteinSeries.D2 γ := by
    ext w; simpa using congrFun hE2slash w
  rw [hE2slash_fun]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hD_lin : D (EisensteinSeries.E2 - α • EisensteinSeries.D2 γ) z =
      D EisensteinSeries.E2 z - α * D (EisensteinSeries.D2 γ) z := by
    have hαD₂ := (mdifferentiable_D2 γ).const_smul α
    simp only [normalizedDerivOfComplex_sub _ _ hE2 hαD₂,
      normalizedDerivOfComplex_smul α _ (mdifferentiable_D2 γ),
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [serreDerivative, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hD_lin, D_D2 γ z]
  have hα_val : α = 3 / π ^ 2 := by simp only [hα_def, riemannZeta_two]; field_simp; ring
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show EisensteinSeries.D2 γ z = (2 * π * I * (γ 1 0 : ℂ)) / denom γ z from rfl, hα_val]
  field_simp [UpperHalfPlane.denom_ne_zero γ z, hpi_ne]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ## Boundedness at `i∞` and the Serre derivative as a modular form -/

/-- The Serre derivative of a holomorphic function bounded at `i∞` is bounded at `i∞`. -/
theorem serreDerivative_isBoundedAtImInfty_of_bounded {f : ℍ → ℂ} (k : ℂ)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) : IsBoundedAtImInfty (serreDerivative k f) := by
  simp only [serreDerivative_eq]
  have hD : IsBoundedAtImInfty (D f) :=
    (isZeroAtImInfty_normalizedDerivOfComplex hf hbdd).isBoundedAtImInfty
  have hE₂f : IsBoundedAtImInfty (fun z => k * 12⁻¹ * EisensteinSeries.E2 z * f z) := by
    have hconst : IsBoundedAtImInfty (fun _ : ℍ => k * 12⁻¹) :=
      Filter.const_boundedAtFilter _ _
    have hmul : IsBoundedAtImInfty (fun z => (k * 12⁻¹) * (EisensteinSeries.E2 z * f z)) :=
      hconst.mul (EisensteinSeries.isBoundedAtImInfty_E2.mul hbdd)
    rw [isBoundedAtImInfty_iff] at hmul ⊢
    obtain ⟨M, A, hMA⟩ := hmul
    refine ⟨M, A, ?_⟩
    intro z hz
    simpa [mul_assoc] using hMA z hz
  exact hD.sub hE₂f

/-- A level-one slash-invariant, holomorphic function bounded at `i∞` is a modular form. -/
def modularFormOfInvariant {k : ℤ} (g : ℍ → ℂ) (hg : MDiff g)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hbdd : IsBoundedAtImInfty g) :
    ModularForm (Gamma 1) k where
  toSlashInvariantForm := {
    toFun := g
    slash_action_eq' := fun _ hγ => by
      obtain ⟨γ', -, rfl⟩ := Subgroup.mem_map.mp hγ
      exact hinv γ'
  }
  holo' := hg
  bdd_at_cusps' := fun hc => bounded_at_cusps_of_bounded_at_infty hc fun _ hA => by
    obtain ⟨A', rfl⟩ := MonoidHom.mem_range.mp hA
    have hslash : g ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ) A' = g := hinv A'
    exact hslash.symm ▸ hbdd

/-- A level-one modular form is invariant under the slash action by any element of `SL(2, ℤ)`. -/
lemma modularForm_slash_eq_self {k : ℤ} (f : ModularForm (Gamma 1) k) (γ : SL(2, ℤ)) :
    (f : ℍ → ℂ) ∣[k] γ = f := by
  change (f : ℍ → ℂ) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ) γ = f
  exact f.slash_action_eq' _ ⟨γ, mem_Gamma_one γ, rfl⟩

/-- The Serre derivative of a weight-`k` level-one modular form is a weight-`(k+2)` modular form. -/
def serreDerivativeModularForm (k : ℤ) (f : ModularForm (Gamma 1) k) :
    ModularForm (Gamma 1) (k + 2) :=
  modularFormOfInvariant (serreDerivative k f)
    (serreDerivative_mdifferentiable k f.holo')
    (fun γ => serreDerivative_slash_invariant f.holo' (modularForm_slash_eq_self f γ))
    (serreDerivative_isBoundedAtImInfty_of_bounded k f.holo' (ModularFormClass.bdd_at_infty f))

/-- `∂₁ E₂` as a weight-4 modular form. -/
def serreDerivativeE2ModularForm : ModularForm (Gamma 1) 4 :=
  modularFormOfInvariant (serreDerivative 1 EisensteinSeries.E2)
    (serreDerivative_mdifferentiable 1 E2_mdifferentiable)
    (fun γ => serreDerivative_one_E2_slash_invariant γ)
    (serreDerivative_isBoundedAtImInfty_of_bounded 1 E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2)

/-! ## Dimension one in weights 4, 6, 8 -/

private lemma rank_modularForm_congr {k : ℤ} {G₁ G₂ : Subgroup (GL (Fin 2) ℝ)}
    [G₁.HasDetOne] [G₂.HasDetOne] (h : G₁ = G₂) :
    Module.rank ℂ (ModularForm G₁ k) = Module.rank ℂ (ModularForm G₂ k) := by
  subst h; rfl

lemma weight_four_one_dimensional : Module.rank ℂ (ModularForm (Gamma 1) 4) = 1 :=
  (rank_modularForm_congr CongruenceSubgroup.Gamma_one_coe_eq_SL).trans
    ModularForm.levelOne_weight_four_rank_one

lemma weight_six_one_dimensional : Module.rank ℂ (ModularForm (Gamma 1) 6) = 1 :=
  (rank_modularForm_congr CongruenceSubgroup.Gamma_one_coe_eq_SL).trans
    ModularForm.levelOne_weight_six_rank_one

lemma weight_eight_one_dimensional : Module.rank ℂ (ModularForm (Gamma 1) 8) = 1 :=
  (rank_modularForm_congr CongruenceSubgroup.Gamma_one_coe_eq_SL).trans
    ((ModularForm.rank_eq_one_add_rank_cuspForm (by norm_num) ⟨4, rfl⟩).trans
      ((congrArg (1 + ·) (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))).trans
        (by norm_cast)))

/-! ## The Ramanujan identities -/

/-- In a rank-one module, every element is a scalar multiple of any nonzero element. -/
private lemma exists_smul_eq_of_rank_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    (hrank : Module.rank ℂ M = 1) {e : M} (he : e ≠ 0) (f : M) : ∃ c : ℂ, f = c • e :=
  ((finrank_eq_one_iff_of_nonzero' e he).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) f).imp fun _ hc => hc.symm

private lemma smul_modularForm_eq_pointwise {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f g : ModularForm Γ k} {c : ℂ} (h : f = c • g) (z : ℍ) :
    (f : ℍ → ℂ) z = c * (g : ℍ → ℂ) z := by simp [h]

/-- Determine the scalar from limits at `i∞`. -/
private lemma scalar_eq_of_tendsto {f g : ℍ → ℂ} {c L : ℂ} (hfun : ∀ z, f z = c * g z)
    (hf_lim : Filter.Tendsto f atImInfty (nhds L)) (hg_lim : Filter.Tendsto g atImInfty (nhds 1)) :
    c = L := by
  simpa using tendsto_nhds_unique
    ((tendsto_const_nhds.mul hg_lim).congr fun z => (hfun z).symm) hf_lim

/-- `∂₁ E₂ = -E₄ / 12`. -/
theorem serreDerivative_E₂ :
    serreDerivative 1 EisensteinSeries.E2 = -12⁻¹ * E₄.toFun := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_rank_one weight_four_one_dimensional E4_ne_zero
    serreDerivativeE2ModularForm
  have hfun : ∀ z, serreDerivative 1 EisensteinSeries.E2 z = c * E₄.toFun z :=
    smul_modularForm_eq_pointwise hc
  have hlim : Filter.Tendsto (serreDerivative 1 EisensteinSeries.E2) atImInfty
      (nhds (-(1 : ℤ) * 1 / 12)) := by
    simpa using serreDerivative_tendsto_of_tendsto 1 EisensteinSeries.E2 1
      E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
      EisensteinSeries.tendsto_E2_atImInfty
  have hc_val : c = -(1 / 12 : ℂ) := by
    have := scalar_eq_of_tendsto hfun (by simpa using hlim) E₄_tendsto_one_atImInfty
    rw [this]; norm_num
  ext z
  simp only [hfun z, hc_val, Pi.mul_apply]
  norm_num

/-- `∂₄ E₄ = -E₆ / 3`. -/
theorem serreDerivative_E₄ : serreDerivative 4 E₄.toFun = -3⁻¹ * E₆.toFun := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_rank_one weight_six_one_dimensional E6_ne_zero
    (serreDerivativeModularForm 4 E₄)
  have hfun : ∀ z, serreDerivative 4 E₄.toFun z = c * E₆.toFun z :=
    smul_modularForm_eq_pointwise hc
  have hlim := serreDerivative_tendsto_of_tendsto 4 E₄.toFun 1 E₄.holo'
    (ModularFormClass.bdd_at_infty E₄) E₄_tendsto_one_atImInfty
  have hc_val : c = -(1 / 3 : ℂ) := by
    have := scalar_eq_of_tendsto hfun (by simpa using hlim) E₆_tendsto_one_atImInfty
    rw [this]; norm_num
  ext z
  simp only [hfun z, hc_val, Pi.mul_apply]
  norm_num

/-- `∂₆ E₆ = -E₄² / 2`. -/
theorem serreDerivative_E₆ : serreDerivative 6 E₆.toFun = -2⁻¹ * E₄.toFun * E₄.toFun := by
  let E₄_sq : ModularForm (Gamma 1) 8 :=
    (by norm_num : (4 : ℤ) + 4 = 8) ▸ E₄.mul E₄
  have hE₄_sq_ne : E₄_sq ≠ 0 := fun h => E4_ne_zero <| by
    ext z
    have := congrFun (congrArg (↑· : ModularForm _ _ → ℍ → ℂ) h) z
    simp at this
    exact mul_self_eq_zero.mp this
  obtain ⟨c, hc⟩ := exists_smul_eq_of_rank_one weight_eight_one_dimensional hE₄_sq_ne
    (serreDerivativeModularForm 6 E₆)
  have hfun : ∀ z, serreDerivative 6 E₆.toFun z = c * (E₄.toFun z * E₄.toFun z) := fun z =>
    smul_modularForm_eq_pointwise hc z
  have hlim := serreDerivative_tendsto_of_tendsto 6 E₆.toFun 1 E₆.holo'
    (ModularFormClass.bdd_at_infty E₆) E₆_tendsto_one_atImInfty
  have hc_val : c = -(1 / 2 : ℂ) := by
    have := scalar_eq_of_tendsto hfun (by simpa using hlim)
      (by tendsto_cont [E₄_tendsto_one_atImInfty])
    rw [this]; norm_num
  ext z
  simp only [hfun z, hc_val, Pi.mul_apply]
  ring_nf
  norm_num

/-! ### `D`-forms -/

/-- `D f = ∂ₖ f + (k/12) E₂ f`. -/
private lemma D_eq_serreDerivative_add (k : ℂ) (f : ℍ → ℂ) (z : ℍ) :
    D f z = serreDerivative k f z + k * 12⁻¹ * EisensteinSeries.E2 z * f z := by
  simp only [serreDerivative_apply]; ring

private theorem ramanujan_E₂_aux :
    D EisensteinSeries.E2 = (12⁻¹ : ℂ) • (EisensteinSeries.E2 * EisensteinSeries.E2 - E₄.toFun) := by
  ext z
  rw [D_eq_serreDerivative_add 1 EisensteinSeries.E2 z]
  simp only [congrFun serreDerivative_E₂ z, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.inv_apply, Pi.ofNat_apply]
  ring

private theorem ramanujan_E₄_aux :
    D E₄.toFun = (3⁻¹ : ℂ) • (EisensteinSeries.E2 * E₄.toFun - E₆.toFun) := by
  ext z
  rw [D_eq_serreDerivative_add 4 E₄.toFun z]
  simp only [congrFun serreDerivative_E₄ z, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.inv_apply, Pi.ofNat_apply]
  ring

private theorem ramanujan_E₆_aux :
    D E₆.toFun = (2⁻¹ : ℂ) • (EisensteinSeries.E2 * E₆.toFun - E₄.toFun * E₄.toFun) := by
  ext z
  rw [D_eq_serreDerivative_add 6 E₆.toFun z]
  simp only [congrFun serreDerivative_E₆ z, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.inv_apply, Pi.ofNat_apply]
  ring

/-- Ramanujan: `D E₂ = (E₂² - E₄) / 12`. (Stated with Mathlib's level-`𝒮ℒ` `ModularForm.E₄`,
as in the Mathlib file this backports.) -/
theorem normalizedDerivOfComplex_E₂ :
    D EisensteinSeries.E2 =
      (12⁻¹ : ℂ) • (EisensteinSeries.E2 * EisensteinSeries.E2 - ⇑ModularForm.E₄) :=
  ramanujan_E₂_aux

/-- Ramanujan: `D E₄ = (E₂ E₄ - E₆) / 3`. -/
theorem normalizedDerivOfComplex_E₄ :
    D ⇑ModularForm.E₄ =
      (3⁻¹ : ℂ) • (EisensteinSeries.E2 * ⇑ModularForm.E₄ - ⇑ModularForm.E₆) :=
  ramanujan_E₄_aux

/-- Ramanujan: `D E₆ = (E₂ E₆ - E₄²) / 2`. -/
theorem normalizedDerivOfComplex_E₆ :
    D ⇑ModularForm.E₆ =
      (2⁻¹ : ℂ) • (EisensteinSeries.E2 * ⇑ModularForm.E₆ - ⇑ModularForm.E₄ * ⇑ModularForm.E₄) :=
  ramanujan_E₆_aux

end

end Derivative
