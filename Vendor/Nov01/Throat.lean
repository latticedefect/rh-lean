-- VENDORED from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section): the module laid out at Gate A as Plans.Nov01.Throat, minus the
-- declarations frozen in ['Def_RH_Thesis_Throat_Dilate'], namespaces {'OAI.Bridge.Throat': 'RH.Thesis.Throat'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit25. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Measure
import Definitions.Def_RH_Thesis_Throat_Dilate

/-!
# The throat_vendored identity `⟨ξ|U_x|ξ⟩ = 1/√cosh x` (2026-10-20)

Intake for rh-lean unit 25 (2026-11-01), Tom: "yeah you need to move that from unit 24", "now make the blackhole myers perry
higher dimensions", "yeah prove that now".

The thesis's archimedean Lemma A (receipt 029, verified in receipt 071b to 26 digits). Its inner
product is the real `L²(ℝ)` pairing `⟨f, g⟩ = ∫ f g`. The pieces:

* the Gaussian state `ξ(u) = 2^{1/4} e^{−πu²}`, normalized (`xi_normalized_vendored`);
* the dilation flow `(U_x f)(u) = e^{x/2} f(e^x u)` (`dilate`). It is a one-parameter group
  (`dilate_add_vendored`, `dilate_zero`) and preserves the pairing (`dilate_pairing_vendored`), so it is unitary;
* **the throat_vendored identity** `⟨ξ, U_x ξ⟩ = 1/√cosh x` (`throat_vendored`). More generally
  `⟨U_a ξ, U_b ξ⟩ = 1/√cosh(a − b)` (`throat_pair_vendored`): the coefficient depends only on the time
  difference;
* **Lemma A**: `x ↦ 1/√cosh x` is positive-definite, `∑ᵢⱼ cᵢcⱼ/√cosh(xᵢ − xⱼ) ≥ 0`
  (`throat_posDef_vendored`). It is `∫ (∑ᵢ cᵢ U_{xᵢ}ξ)² ≥ 0`.

Each proof reduces to `integral_gaussian`. Not done here: the spectral side, that `1/√cosh` is the
Fourier transform of `(2π)^{−3/2}|Γ(¼ + it/2)|²` (via the Mellin transform of `ξ`).
-/

namespace RH.Thesis.Throat

open Real MeasureTheory







theorem dilate_zero (f : ℝ → ℝ) : dilate 0 f = f := by
  funext u; simp [dilate]

/-- `U_x U_y = U_{x+y}`. -/
theorem dilate_add_vendored (x y : ℝ) (f : ℝ → ℝ) : dilate x (dilate y f) = dilate (x + y) f := by
  funext u
  unfold dilate
  rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
  congr 2 <;> ring_nf

/-- `U_x` preserves the `L²` pairing: it is unitary. -/
theorem dilate_pairing_vendored (x : ℝ) (f g : ℝ → ℝ) :
    ∫ u, dilate x f u * dilate x g u = ∫ u, f u * g u := by
  unfold dilate
  have h : ∀ u, exp (x / 2) * f (exp x * u) * (exp (x / 2) * g (exp x * u)) =
      exp x * (f (exp x * u) * g (exp x * u)) := by
    intro u
    rw [show exp x = exp (x / 2) * exp (x / 2) by rw [← exp_add]; ring_nf]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => f y * g y) (exp x), smul_eq_mul,
    abs_of_pos (inv_pos.mpr (exp_pos x)), ← mul_assoc, mul_inv_cancel₀ (exp_pos x).ne', one_mul]

/-- The product of two dilated Gaussians is a Gaussian. -/
theorem dilate_mul_dilate_xi (a b u : ℝ) :
    dilate a xi u * dilate b xi u =
      exp ((a + b) / 2) * √2 * exp (-(π * (exp a ^ 2 + exp b ^ 2)) * u ^ 2) := by
  unfold xi dilate
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ) = √2 := by
    rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have he : exp (-π * (exp a * u) ^ 2) * exp (-π * (exp b * u) ^ 2) =
      exp (-(π * (exp a ^ 2 + exp b ^ 2)) * u ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have hab : exp (a / 2) * exp (b / 2) = exp ((a + b) / 2) := by rw [← exp_add]; ring_nf
  calc _ = (exp (a / 2) * exp (b / 2)) * (2 ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ)) *
        (exp (-π * (exp a * u) ^ 2) * exp (-π * (exp b * u) ^ 2)) := by ring
    _ = _ := by rw [h2, he, hab]

theorem integrable_dilate_mul_dilate_xi (a b : ℝ) :
    Integrable (fun u => dilate a xi u * dilate b xi u) := by
  simp_rw [dilate_mul_dilate_xi]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

/-- **`⟨U_a ξ, U_b ξ⟩ = 1/√cosh(a − b)`.** -/
theorem throat_pair_vendored (a b : ℝ) : ∫ u, dilate a xi u * dilate b xi u = 1 / √(cosh (a - b)) := by
  simp_rw [dilate_mul_dilate_xi]
  rw [integral_const_mul, integral_gaussian]
  have hex : exp ((a + b) / 2) = √(exp (a + b)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
  rw [hex, ← Real.sqrt_mul (exp_pos _).le, ← Real.sqrt_mul (by positivity), one_div,
    ← Real.sqrt_inv]
  congr 1
  rw [cosh_eq, exp_neg, exp_sub, exp_add]
  have ha := exp_pos a
  have hb := exp_pos b
  field_simp

/-- **The throat_vendored identity** `⟨ξ|U_x|ξ⟩ = 1/√cosh x`. -/
theorem throat_vendored (x : ℝ) : ∫ u, xi u * dilate x xi u = 1 / √(cosh x) := by
  have h := throat_pair_vendored 0 x
  rw [dilate_zero, zero_sub, cosh_neg] at h
  exact h

/-- `ξ` is a unit vector. -/
theorem xi_normalized_vendored : ∫ u, xi u * xi u = 1 := by
  have h := throat_vendored 0
  rw [dilate_zero, cosh_zero, Real.sqrt_one, div_one] at h
  exact h

/-- **Lemma A**: the archimedean autocorrelation `1/√cosh` is positive-definite. -/
theorem throat_posDef_vendored (n : ℕ) (c x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (1 / √(cosh (x i - x j))) := by
  have hint : ∀ i j, Integrable (fun u => c i * dilate (x i) xi u * (c j * dilate (x j) xi u)) :=
    fun i j => ((integrable_dilate_mul_dilate_xi (x i) (x j)).const_mul (c i * c j)).congr
      (Filter.Eventually.of_forall (fun u => by ring))
  have h : ∑ i, ∑ j, c i * c j * (1 / √(cosh (x i - x j))) =
      ∫ u, (∑ i, c i * dilate (x i) xi u) ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← throat_pair_vendored, ← integral_const_mul]
    congr 1; funext u; ring
  rw [h]
  exact integral_nonneg (fun u => sq_nonneg _)



/-! ## The `n`-dimensional throat_vendored (Myers–Perry: higher-dimensional rotating throats)
Tom: "now make the blackhole myers perry higher dimensions". The `n`-dimensional Gaussian state is the product state
`ξₙ(u) = ∏ᵢ ξ(uᵢ)` and the dilation acts on every coordinate, `(Uₓ f)(u) = e^{nx/2} f(eˣ u)`; on product states that is
the product of the one-dimensional flows. -/




/-- `Uₓ ξₙ (u) = e^{nx/2} ξₙ(eˣ u)`: the product state is the `n`-dimensional dilation of the `n`-dimensional Gaussian. -/
theorem dilateN_eq_vendored (n : ℕ) (x : ℝ) (u : Fin n → ℝ) :
    dilateN n x u = exp (n * x / 2) * ∏ i, xi (exp x * u i) := by
  unfold dilateN dilate
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
  ring_nf

theorem integrable_dilateN_mul (n : ℕ) (a b : ℝ) :
    Integrable (fun u : Fin n → ℝ => dilateN n a u * dilateN n b u) := by
  unfold dilateN
  simp_rw [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun _ u => dilate a xi u * dilate b xi u)
    (fun _ => integrable_dilate_mul_dilate_xi a b)

/-- **The `n`-dimensional throat_vendored**: `⟨U_a ξₙ, U_b ξₙ⟩ = (1/√cosh(a − b))ⁿ = sech(a − b)^{n/2}`. -/
theorem throatN_pair_vendored (n : ℕ) (a b : ℝ) :
    ∫ u : Fin n → ℝ, dilateN n a u * dilateN n b u = (1 / √(cosh (a - b))) ^ n := by
  unfold dilateN
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_pow (fun u => dilate a xi u * dilate b xi u), throat_pair_vendored,
    Fintype.card_fin]

/-- `⟨ξₙ | Uₓ | ξₙ⟩ = sech(x)^{n/2}`. -/
theorem throatN_vendored (n : ℕ) (x : ℝ) :
    ∫ u : Fin n → ℝ, dilateN n 0 u * dilateN n x u = (1 / √(cosh x)) ^ n := by
  rw [throatN_pair_vendored, zero_sub, cosh_neg]

/-- **Lemma A in dimension `n`**: `x ↦ sech(x)^{n/2}` is positive-definite. -/
theorem throatN_posDef_vendored (n m : ℕ) (c x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (1 / √(cosh (x i - x j))) ^ n := by
  have hint : ∀ i j, Integrable (fun u : Fin n → ℝ => c i * dilateN n (x i) u * (c j * dilateN n (x j) u)) :=
    fun i j => ((integrable_dilateN_mul n (x i) (x j)).const_mul (c i * c j)).congr
      (Filter.Eventually.of_forall (fun u => by ring))
  have h : ∑ i, ∑ j, c i * c j * (1 / √(cosh (x i - x j))) ^ n =
      ∫ u : Fin n → ℝ, (∑ i, c i * dilateN n (x i) u) ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← throatN_pair_vendored, ← integral_const_mul]
    congr 1; funext u; ring
  rw [h]
  exact integral_nonneg (fun u => sq_nonneg _)

end RH.Thesis.Throat
