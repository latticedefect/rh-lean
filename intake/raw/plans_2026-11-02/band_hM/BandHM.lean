import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# BandHM — the band base's last open hypothesis `hM`, stated exactly, and the reductions that are proved

Tom: "deploy the sonnets" / "in the proof the digamma should have been used there".

**What `hM` is.** `BandKernel.stability_band_299` (intake `thesis_rh/lean_rh_final/RiemannHypothesis/BandKernel.lean`)
has three hypotheses; `hδ`, `hS` are proved (`dag/plans/2026-10-30_band_base.md` §2). The third is

    hM : ∀ c : Fin 45 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x₀) 45 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x₀ T₀ (halfWidth x₀) 45 j k          (x₀ = 299/100, T₀ = 45, lam = 2437/10¹¹)

with, by `MatrixBlock.gram_eq_integral` and `MatrixBlock.blockMat_eq` (thesis `MatrixBlock.lean`, lines 156-171),

    gram_{jk}     = ∫_{[-a,a]} w^{2j} w^{2k},                                  a = log x₀ / 2
    blockMat_{jk} = 2·M₀_j·M₀_k + μ·gram_{jk} + (1/π) ∫_{(0,T]} ĉ_j(τ) ĉ_k(τ) (m(τ) − μ) dτ,
    M₀_j = ∫_{[-a,a]} w^{2j} cosh(w/2),   ĉ_j(τ) = ∫_{[-a,a]} w^{2j} cos(τw),
    μ = farFloor x₀ T₀ = k(T₀) − 2·combMass x₀,   m = collapsedMultiplier x₀ = k − 2·dirichletKernel x₀,
    k = archKernel τ = Re ψ(¼ + iτ/2) − log π   (`RH.Thesis.archKernel`, from Mathlib's `Complex.digamma`).

`HM` below is this statement with the thesis's `L²(I)` inner products unfolded to those integrals (the
thesis modules `MatrixBlock`, `Collapse`, `StabilityBand` are intake, not built here, so the unfolding is by
the two cited lemmas, not re-proved; `dirichletKernel`, `combMass` are restated verbatim).

**What is proved here (pure trio; each theorem `lean_verify`-checked: axioms propext, Classical.choice, Quot.sound).**
* `combMass_x0`, `dirichletKernel_x0`: at `x₀ = 2.99` the comb is the single prime 2:
  `combMass x₀ = log 2 / √2`, `dirichletKernel x₀ τ = (log 2 / √2) cos(τ log 2)`.
* `sum_blockF_eq`: for every `c`, `∑ⱼ∑ₖ cⱼcₖ blockF μ f T a j k = 2(∫ p·cosh(·/2))² + μ ∫ p² + (1/π)∫_{(0,T]} p̂(τ)² f(τ) dτ`,
  `p = ∑ cⱼ w^{2j}` (the pencil is the quadratic form `Q` on even polynomials), for `f` continuous on `[0,T]`.
* `sum_blockF_mono`: the pencil's quadratic form is monotone in the multiplier `f` (pointwise `ℓ ≤ f` on `(0,T]`).
* `hM_of_minorant`: **any continuous pointwise minorant `ℓ ≤ m − μ` on `(0,T₀]` suffices**: if the pencil built
  with `ℓ` in place of `m − μ` satisfies the matrix inequality, so does `HM` (given continuity of `archKernel`).
  So the digamma enters `hM` only through one-sided, pointwise (function-level) bounds on `k`, never through
  its integrals.
* `ldl_psd`: the rational-witness step: `∑ᵢⱼ cᵢcⱼ (∑ₖ Dₖ Lᵢₖ Lⱼₖ) ≥ 0` for `Dₖ ≥ 0`.

**What is NOT proved: `HM` itself.** See the closing section at the end of the file (numbers from
`hM_margin.py`, output `hM_margin.out`; monomial conditioning `monomial_gram.py`).
-/

open MeasureTheory

namespace RH.BandHM

open RH.Thesis

/-! ## The statement -/

/-- the level `x₀ = 2.99` -/
noncomputable def x₀ : ℝ := 299 / 100
/-- the half-width `a = log x₀ / 2` (thesis `halfWidth`) -/
noncomputable def a₀ : ℝ := Real.log x₀ / 2
/-- the cutoff `T₀ = 45` -/
noncomputable def T₀ : ℝ := 45
/-- the certified floor `λ = 2437/10¹¹` (`2.437×10⁻⁸`) -/
noncomputable def lam : ℝ := 2437 / 10 ^ 11

/-- thesis `Collapse.dirichletKernel`, verbatim. -/
noncomputable def dirichletKernel (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.cos (τ * Real.log n)
      else 0)

/-- thesis `Collapse.collapsedMultiplier`: `m_x = k − 2·D_x`. -/
noncomputable def collapsedMultiplier (x τ : ℝ) : ℝ := archKernel τ - 2 * dirichletKernel x τ

/-- thesis `StabilityBand.combMass`, verbatim. -/
noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) else 0)

/-- thesis `StabilityBand.farFloor`: `μ = k(T) − 2·combMass x`. -/
noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x

/-- `G_{jk}`-integrand family: `∫_{[-a,a]} w^{2j} w^{2k}` (thesis `gram_eq_integral`). -/
noncomputable def gramE (a : ℝ) (j k : ℕ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * w ^ (2 * k)

/-- thesis `monoCosh`: `M₀(w^{2j}) = ∫_{[-a,a]} w^{2j} cosh(w/2)`. -/
noncomputable def monoCosh (a : ℝ) (j : ℕ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * Real.cosh (w / 2)

/-- thesis `monoCos`: `ĉ_j(τ) = ∫_{[-a,a]} w^{2j} cos(τw)`. -/
noncomputable def monoCos (a : ℝ) (j : ℕ) (τ : ℝ) : ℝ := ∫ w in Set.Icc (-a) a, w ^ (2 * j) * Real.cos (τ * w)

/-- The pencil entry with an arbitrary multiplier `f` in place of `m − μ` (thesis `blockMat_eq`). -/
noncomputable def blockF (μ : ℝ) (f : ℝ → ℝ) (T a : ℝ) (j k : ℕ) : ℝ :=
  2 * monoCosh a j * monoCosh a k + μ * gramE a j k
    + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T, monoCos a j τ * monoCos a k τ * f τ

/-- The thesis's `blockMat x T a J j k` (`MatrixBlock.blockMat_eq`). -/
noncomputable def blockE (x T a : ℝ) (j k : ℕ) : ℝ :=
  blockF (farFloor x T) (fun τ => collapsedMultiplier x τ - farFloor x T) T a j k

/-- **`hM`**: the 45×45 pencil `lam · G ≤ M` at `(x₀, T₀, a₀) = (2.99, 45, log 2.99 / 2)`. -/
def HM : Prop :=
  ∀ c : Fin 45 → ℝ,
    lam * (∑ j, ∑ k, c j * c k * gramE a₀ j k) ≤ ∑ j, ∑ k, c j * c k * blockE x₀ T₀ a₀ j k

/-! ## The comb at `x₀`: the single prime 2 -/

theorem floor_x0 : ⌊x₀⌋₊ = 2 := by
  unfold x₀
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- the comb mass is `Λ(2)·2^{-1/2} = log 2 / √2`. -/
theorem combMass_x0 : combMass x₀ = Real.log 2 / Real.sqrt 2 := by
  unfold combMass
  rw [floor_x0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  ring

/-- the Dirichlet kernel is `(log 2 / √2) cos(τ log 2)`. -/
theorem dirichletKernel_x0 (τ : ℝ) :
    dirichletKernel x₀ τ = Real.log 2 / Real.sqrt 2 * Real.cos (τ * Real.log 2) := by
  unfold dirichletKernel
  rw [floor_x0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  left; ring

/-! ## The pencil is a quadratic form on even polynomials -/

section Forms

variable {n : ℕ}

/-- `p(w) = ∑ⱼ cⱼ w^{2j}`, the even polynomial with coefficient vector `c`. -/
noncomputable def pol (c : Fin n → ℝ) (w : ℝ) : ℝ := ∑ j, c j * w ^ (2 * (j : ℕ))

theorem continuous_pol (c : Fin n → ℝ) : Continuous (pol c) := by
  unfold pol; fun_prop

theorem lin_sum_integral {s : Set ℝ} (F : Fin n → ℝ → ℝ) (c : Fin n → ℝ)
    (hint : ∀ j, IntegrableOn (F j) s) :
    ∑ j, c j * ∫ w in s, F j w = ∫ w in s, ∑ j, c j * F j w := by
  rw [integral_finsetSum _ (fun j _ => (hint j).const_mul (c j))]
  exact Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)

theorem quad_sum_integral {s : Set ℝ} (F : Fin n → ℝ → ℝ) (h : ℝ → ℝ) (c : Fin n → ℝ)
    (hint : ∀ j k, IntegrableOn (fun w => F j w * F k w * h w) s) :
    ∑ j, ∑ k, c j * c k * ∫ w in s, F j w * F k w * h w
      = ∫ w in s, (∑ j, c j * F j w) ^ 2 * h w := by
  have e1 : ∀ j k, c j * c k * ∫ w in s, F j w * F k w * h w
      = ∫ w in s, c j * c k * (F j w * F k w * h w) := fun j k => by rw [integral_const_mul]
  have e2 : ∀ j, ∑ k, ∫ w in s, c j * c k * (F j w * F k w * h w)
      = ∫ w in s, ∑ k, c j * c k * (F j w * F k w * h w) := fun j =>
    (integral_finsetSum _ (fun k _ => (hint j k).const_mul _)).symm
  simp_rw [e1, e2]
  rw [← integral_finsetSum _
    (fun j _ => integrable_finsetSum _ (fun k _ => (hint j k).const_mul _))]
  congr 1
  ext w
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem continuous_monoCos (a : ℝ) (j : ℕ) : Continuous (monoCos a j) := by
  unfold monoCos
  exact continuous_parametric_integral_of_continuous
    (f := fun τ w => w ^ (2 * j) * Real.cos (τ * w)) (by fun_prop) isCompact_Icc

/-- `ĉ`-combination: `∑ cⱼ ĉⱼ(τ) = ∫ p(w) cos(τw)`. -/
theorem sum_monoCos (a : ℝ) (c : Fin n → ℝ) (τ : ℝ) :
    ∑ j, c j * monoCos a j τ = ∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w) := by
  have h := lin_sum_integral (s := Set.Icc (-a) a)
    (fun (j : Fin n) w => w ^ (2 * (j : ℕ)) * Real.cos (τ * w)) c
    (fun j => (by fun_prop : Continuous fun w : ℝ => w ^ (2 * (j : ℕ)) * Real.cos (τ * w)).integrableOn_Icc)
  unfold monoCos
  rw [h]
  congr 1; ext w
  unfold pol
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_monoCosh (a : ℝ) (c : Fin n → ℝ) :
    ∑ j, c j * monoCosh a j = ∫ w in Set.Icc (-a) a, pol c w * Real.cosh (w / 2) := by
  have h := lin_sum_integral (s := Set.Icc (-a) a)
    (fun (j : Fin n) w => w ^ (2 * (j : ℕ)) * Real.cosh (w / 2)) c
    (fun j => (by fun_prop : Continuous fun w : ℝ => w ^ (2 * (j : ℕ)) * Real.cosh (w / 2)).integrableOn_Icc)
  unfold monoCosh
  rw [h]
  congr 1; ext w
  unfold pol
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_gramE (a : ℝ) (c : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, c j * c k * gramE a j k = ∫ w in Set.Icc (-a) a, pol c w ^ 2 := by
  have h := quad_sum_integral (s := Set.Icc (-a) a)
    (fun (j : Fin n) w => w ^ (2 * (j : ℕ))) (fun _ => 1) c
    (fun j k => (by fun_prop : Continuous fun w : ℝ =>
      w ^ (2 * (j : ℕ)) * w ^ (2 * (k : ℕ)) * 1).integrableOn_Icc)
  simp only [mul_one] at h
  unfold gramE
  rw [h]
  rfl

/-- **The pencil is the quadratic form `Q` on even polynomials.** For every `c`,
`∑ⱼ∑ₖ cⱼcₖ blockF μ f T a j k = 2 (∫ p cosh(·/2))² + μ ∫ p² + (1/π) ∫_{(0,T]} p̂(τ)² f(τ) dτ`,
`p = ∑ cⱼ w^{2j}`, `p̂(τ) = ∫ p cos(τ·)`, given `f` continuous on `[0,T]`. -/
theorem sum_blockF_eq (μ : ℝ) {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) (a : ℝ)
    (c : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ f T a j k
      = 2 * (∫ w in Set.Icc (-a) a, pol c w * Real.cosh (w / 2)) ^ 2
        + μ * (∫ w in Set.Icc (-a) a, pol c w ^ 2)
        + (1 / Real.pi) * (∫ τ in Set.Ioc (0 : ℝ) T,
            (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 * f τ) := by
  have hint : ∀ j k : Fin n, IntegrableOn
      (fun τ => monoCos a j τ * monoCos a k τ * f τ) (Set.Ioc (0 : ℝ) T) := fun j k =>
    (((continuous_monoCos a j).mul (continuous_monoCos a k)).continuousOn.mul hf
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hq := quad_sum_integral (s := Set.Ioc (0 : ℝ) T)
    (fun (j : Fin n) τ => monoCos a j τ) f c hint
  simp_rw [sum_monoCos] at hq
  have hM : ∑ j : Fin n, ∑ k : Fin n, c j * c k * (2 * monoCosh a j * monoCosh a k)
      = 2 * (∑ j, c j * monoCosh a j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hG : ∑ j : Fin n, ∑ k : Fin n, c j * c k * (μ * gramE a j k)
      = μ * ∑ j : Fin n, ∑ k : Fin n, c j * c k * gramE a j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hB : ∑ j : Fin n, ∑ k : Fin n, c j * c k * ((1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T,
        monoCos a j τ * monoCos a k τ * f τ)
      = (1 / Real.pi) * ∑ j : Fin n, ∑ k : Fin n, c j * c k * ∫ τ in Set.Ioc (0 : ℝ) T,
        monoCos a j τ * monoCos a k τ * f τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsplit : ∀ j k : Fin n, c j * c k * blockF μ f T a j k
      = c j * c k * (2 * monoCosh a j * monoCosh a k)
        + c j * c k * (μ * gramE a j k)
        + c j * c k * ((1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T,
            monoCos a j τ * monoCos a k τ * f τ) := fun j k => by
    unfold blockF; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hM, hG, hB, hq, sum_monoCosh, sum_gramE]

/-- **Minorant monotonicity.** If `ℓ ≤ f` on `(0,T]`, both continuous on `[0,T]`, then the quadratic
form of the pencil with `f` dominates that with `ℓ`. -/
theorem sum_blockF_mono (μ : ℝ) {f ℓ : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hℓ : ContinuousOn ℓ (Set.Icc 0 T)) (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ℓ τ ≤ f τ) (a : ℝ)
    (c : Fin n → ℝ) :
    ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ ℓ T a j k
      ≤ ∑ j : Fin n, ∑ k : Fin n, c j * c k * blockF μ f T a j k := by
  rw [sum_blockF_eq μ hf a c, sum_blockF_eq μ hℓ a c]
  have hP : Continuous fun τ => (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 := by
    have : Continuous fun τ : ℝ => ∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w) :=
      continuous_parametric_integral_of_continuous
        (f := fun τ w => pol c w * Real.cos (τ * w))
        (((continuous_pol c).comp continuous_snd).mul (by fun_prop)) isCompact_Icc
    exact this.pow 2
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) → IntegrableOn
      (fun τ => (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 * g τ) (Set.Ioc (0 : ℝ) T) :=
    fun g hg => (hP.continuousOn.mul hg).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ τ in Set.Ioc (0 : ℝ) T,
        (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 * ℓ τ
      ≤ ∫ τ in Set.Ioc (0 : ℝ) T,
        (∫ w in Set.Icc (-a) a, pol c w * Real.cos (τ * w)) ^ 2 * f τ :=
    setIntegral_mono_on (hint ℓ hℓ) (hint f hf) measurableSet_Ioc fun τ hτ =>
      mul_le_mul_of_nonneg_left (hle τ hτ) (sq_nonneg _)
  have hpi : 0 ≤ 1 / Real.pi := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono hpi]

end Forms

/-! ## `hM` from a pointwise minorant of `m − μ` -/

/-- **`hM` needs only a one-sided, pointwise bound on the digamma.** If `ℓ` is any continuous
minorant of `m − μ` on `(0,T₀]` (`ℓ ≤ collapsedMultiplier x₀ − farFloor x₀ T₀`) and the pencil built
with `ℓ` in place of `m − μ` satisfies the matrix inequality, then `HM`. The digamma enters only through
`ℓ ≤ m − μ` (pointwise, from `k(τ) ≥ …`), never through an integral of `k`. `hk` is the continuity of
`archKernel` (thesis `ArchKernel.archKernel_continuous`; intake, not built here). -/
theorem hM_of_minorant (hk : Continuous archKernel) {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Set.Icc 0 T₀))
    (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) T₀, ℓ τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀)
    (hpsd : ∀ c : Fin 45 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gramE a₀ j k)
        ≤ ∑ j : Fin 45, ∑ k : Fin 45, c j * c k * blockF (farFloor x₀ T₀) ℓ T₀ a₀ j k) :
    HM := by
  intro c
  have hcont : Continuous fun τ => collapsedMultiplier x₀ τ - farFloor x₀ T₀ := by
    have : (fun τ => collapsedMultiplier x₀ τ - farFloor x₀ T₀)
        = fun τ => archKernel τ - 2 * (Real.log 2 / Real.sqrt 2 * Real.cos (τ * Real.log 2))
            - farFloor x₀ T₀ := by
      ext τ; unfold collapsedMultiplier; rw [dirichletKernel_x0]
    rw [this]
    exact (hk.sub (by fun_prop)).sub continuous_const
  exact (hpsd c).trans (sum_blockF_mono (farFloor x₀ T₀) hcont.continuousOn hℓ hle a₀ c)

/-! ## The rational witness step -/

/-- **`LDLᵀ` is positive semidefinite.** With `Dₖ ≥ 0`, `∑ᵢⱼ cᵢcⱼ(∑ₖ Dₖ Lᵢₖ Lⱼₖ) = ∑ₖ Dₖ(∑ᵢ cᵢLᵢₖ)² ≥ 0`. -/
theorem ldl_psd {n : ℕ} (L : Fin n → Fin n → ℝ) (D : Fin n → ℝ) (hD : ∀ k, 0 ≤ D k)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * ∑ k, D k * L i k * L j k := by
  have h : ∑ i, ∑ j, c i * c j * ∑ k, D k * L i k * L j k
      = ∑ k, D k * (∑ i, c i * L i k) ^ 2 := by
    have e1 : ∀ i j, c i * c j * ∑ k, D k * L i k * L j k
        = ∑ k, c i * c j * (D k * L i k * L j k) := fun i j => by rw [Finset.mul_sum]
    simp_rw [e1]
    have e2 : ∀ i, ∑ j, ∑ k, c i * c j * (D k * L i k * L j k)
        = ∑ k, ∑ j, c i * c j * (D k * L i k * L j k) := fun i => Finset.sum_comm
    simp_rw [e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)


/-! ## What remains, with numbers

`hM_margin.py` (standard library only; reproduces the 2026-10-30 `band_sweep` receipt independently) gives, at
`a = log 2.99 / 2 = 0.5476366937`, `T = 45`, `μ = k(45) − 2S = 0.9885067020` (`k(45) = 1.9687648455`,
`S = log 2/√2 = 0.4901290717`), `J = 45`, in the Legendre-normalised basis (the same space `K_J`):

* `λ_min = 2.486863×10⁻⁸` (the receipt: `2.487×10⁻⁸`; quadrature self-check differs by `5×10⁻¹⁵`); the asserted
  `lam = 2.437×10⁻⁸` leaves a slack of **`4.99×10⁻¹⁰` = 2.0 % of `λ_min`**.
* `λ_min` of the leading `J × J` section (span of `1, w², …, w^{2(J−1)}`) is already essentially final at `J = 12`:
  `J = 1: 9.5×10⁻²`, `2: 5.8×10⁻⁴`, `3: 2.9×10⁻⁴`, `4: 2.4×10⁻⁵`, `5: 5.8×10⁻⁷`, `6: 2.9×10⁻⁷`, `7: 5.7×10⁻⁸`,
  `8: 3.1×10⁻⁸`, `9: 2.8×10⁻⁸`, `10: 2.63×10⁻⁸`, `11: 2.52×10⁻⁸`, `12: 2.4907×10⁻⁸`, `15..45: 2.486863×10⁻⁸`.
  So `hM` holds for `c` supported on the first `J'` monomials with slack `≥ 3×10⁻⁸` (more than `lam`) for `J' ≤ 7`
  and `≥ 2×10⁻⁵` for `J' ≤ 4`: a leading block is cheap in tolerance, but still needs the integral of `k`.
* Required accuracy (all in the normalised basis): entries to `≤ slack/J = 1.1×10⁻¹¹` (Weyl, worst case); as a
  function-level statement, a minorant `ℓ ≤ m − μ` with `sup (m − μ − ℓ) ≤ η` costs `≤ η · (1/π)∫₀^T p̂²`,
  which is `≤ η‖p‖²` by Plancherel, so `η ≤ 5.0×10⁻¹⁰` suffices, and `η ≤ 3.2×10⁻¹¹` without Plancherel
  (`p̂² ≤ 2a‖p‖²`, loss `T·2a/π = 15.7`). The half-width `a` is needed to relative `~10⁻⁵`
  (`δa/a = 10⁻⁵` moves `λ_min` by `−5×10⁻¹²`; `10⁻³` by `−4.4×10⁻¹⁰`, i.e. 88 % of the slack).
* Exact `LDLᵀ` of `(M̃ − lam·I)` rounded to `10⁻⁹` (and finer) has all 45 pivots positive, smallest `3.4×10⁻³`; at
  `10⁻⁸` it fails at pivot 10. So a rational Cholesky witness exists in the Legendre basis with 12-digit entries.
  In the monomial basis (the basis of `HM`) the Gram pivots alone span `10⁻⁹⁹` (`monomial_gram.out`): the witness
  must be built in the orthogonal basis and transported by the exact (rational, `a`-scaled) Legendre coefficients.

Not done, in order of cost:
1. a certified pointwise minorant `ℓ` of `m − μ = (k(τ) − k(45)) + 2S(1 − cos(τ log 2))` on `(0,45]` to `3×10⁻¹¹`:
   a function-level enclosure of `k(τ) = Re ψ(¼ + iτ/2) − log π` (not just `k(45)`); a piecewise-Taylor design
   needs about 10-12 pieces of degree about 30 (estimate, not run), each coefficient a Hurwitz-zeta enclosure
   (`digamma_enclosure_design.md`, 6-9 days for the point enclosure alone);
2. the `45·46/2` exact entries `∫_{piece} τʳ ĉⱼĉₖ` (entire integrands; exact rational Taylor series with factorial
   tails; `a`-enclosure from `log 2.99`);
3. the exact Legendre transport from the monomial basis, and the 45 × 45 rational `LDLᵀ` identity (kernel
   `decide`, 12-digit entries), then `ldl_psd` plus the remainder term, then `hM_of_minorant`.
-/

end RH.BandHM
