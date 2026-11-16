-- VENDORED from intake/raw/plans_2026-11-01/bostconnes/BCSpec.lean@19e73a2e (whole file, sealed as it is; source sha256 266a76626f896f0eb4f4ad33affd813915d8cd84d0ad5bdd07196bb43ae4b02e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Spec test: does Bost–Connes give `weilForm = ‖U g‖²`?  (2026-11-01)

Bost–Connes data: `ℓ²(ℕ^×)`, `H e_n = log n · e_n`, the isometries `μ_n e_m = e_{nm}` (`μ_n` shifts the log-coordinate by `log n`),
time evolution `σ_t(μ_n) = n^{it} μ_n`.  In the log coordinate `w` of the Weil form, `μ_n` acts on windows as the translation
`τ_{log n} g = g(· + log n)`.  What this file proves, with nothing but the sealed `weilForm` definition and Mathlib:

1. `primeComb_eq_diag`  : the prime comb is `Σ_n λ_n A_g(log n)` with `λ_n = Λ(n)/√n ≥ 0`, i.e. the trace of the DIAGONAL operator
   `diag(λ_n) · A_g(H)` on `ℓ²(ℕ)`.  `diag(λ)` is positive; `A_g(H) = diag(A_g(log n))` is NOT (`A_g` is positive-DEFINITE, not positive).
2. `autocorr_posDef`    : `A_g` is positive definite — the Gram matrix `(A_g(log m − log n))` of BC translation vectors is PSD.
   This is the positivity Bost–Connes really supplies.
3. `primeComb_eq_dirichlet` / `weilForm_eq_dirichlet` : the prime comb is `S_x ‖g‖² − ½ D_x(g)` with
   `D_x(g) = Σ_n λ_n ‖g − τ_{log n} g‖² ≥ 0` the Dirichlet form of the BC translation semigroup (positive by construction).
   Hence `weilForm = D_x(g) + [2M₀² + arch − 2 S_x ‖g‖²]`.
4. `weilForm_nonneg_iff_dominance` : `0 ≤ weilForm ⟺ 2 S_x ‖g‖² ≤ 2M₀² + arch + D_x`.  This is the exact residual inequality:
   the archimedean term plus the BC Dirichlet form must dominate the constant `2 S_x ‖g‖²` (`S_x = Σ_{n≤x} Λ(n)/√n ~ 2√x`).
   Bost–Connes supplies `D_x ≥ 0`; nothing in it supplies the inequality.
-/

open MeasureTheory Real ArithmeticFunction
open scoped ArithmeticFunction

namespace RH.BostConnes

open RH.Thesis

noncomputable section

/-- The BC prime weight `λ_n = Λ(n) / √n` (the weight of the Weil prime comb; the Boltzmann weight at `β = 1/2` times `Λ`). -/
def lam (n : ℕ) : ℝ := Λ n / Real.sqrt (n : ℝ)

lemma lam_nonneg (n : ℕ) : 0 ≤ lam n :=
  div_nonneg (by exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg) (Real.sqrt_nonneg _)

/-- `S_x = Σ_{n ≤ x} λ_n`. -/
def lamSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lam n

lemma lamSum_nonneg (x : ℝ) : 0 ≤ lamSum x := Finset.sum_nonneg fun n _ => lam_nonneg n

/-- (1) The prime comb as the trace of a diagonal operator `diag(λ_n) · A_g(H)`: `Σ_n λ_n · A_g(log n)`. -/
theorem primeComb_eq_diag (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lam n * autocorr g (Real.log (n : ℝ)) := rfl

section WindowFacts

variable {x : ℝ} {g : ℝ → ℝ}

lemma window_continuous (hg : IsWindow x g) : Continuous g := hg.smooth.continuous

lemma window_compact (hg : IsWindow x g) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

end WindowFacts

section Translation

variable {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
include hg hc

lemma int_shift (a b : ℝ) : Integrable (fun w => g (w + a) * g (w + b)) := by
  have h1 : HasCompactSupport (fun w => g (w + a)) :=
    hc.comp_homeomorph (Homeomorph.addRight a)
  have h2 : HasCompactSupport (fun w => g (w + a) * g (w + b)) :=
    h1.mul_right (f' := fun w => g (w + b))
  exact ((hg.comp (continuous_id.add continuous_const)).mul
    (hg.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport h2

/-- `‖g − τ_t g‖² = 2 A_g(0) − 2 A_g(t)`. -/
theorem sqDist_eq (t : ℝ) :
    ∫ w, (g w - g (w + t)) ^ 2 = 2 * autocorr g 0 - 2 * autocorr g t := by
  have i1 : Integrable (fun w => g (w + 0) * g (w + 0)) := int_shift hg hc 0 0
  have i2 : Integrable (fun w => g (w + 0) * g (w + t)) := int_shift hg hc 0 t
  have i3 : Integrable (fun w => g (w + t) * g (w + t)) := int_shift hg hc t t
  have e3 : ∫ w, g (w + t) * g (w + t) = ∫ w, g (w + 0) * g (w + 0) := by
    have := integral_add_right_eq_self (μ := volume) (fun w => g (w + 0) * g (w + 0)) t
    simpa using this
  unfold autocorr
  have : ∀ w, (g w - g (w + t)) ^ 2 =
      g (w + 0) * g (w + 0) - 2 * (g (w + 0) * g (w + t)) + g (w + t) * g (w + t) := by
    intro w; simp only [add_zero]; ring
  simp_rw [this]
  have hsub : Integrable (fun w => g (w + 0) * g (w + 0) - 2 * (g (w + 0) * g (w + t))) :=
    i1.sub (i2.const_mul 2)
  rw [integral_add hsub i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, e3]
  simp only [add_zero]
  ring

/-- (2) **Positive definiteness**: the Gram matrix `(A_g(t_i − t_j))` of translation vectors is PSD.  For the BC vectors
`t_n = log n` this is the positivity Bost–Connes supplies. -/
theorem autocorr_posDef {ι : Type*} (s : Finset ι) (t c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * autocorr g (t i - t j) := by
  have hshift : ∀ i j, autocorr g (t i - t j) = ∫ w, g (w + t j) * g (w + t i) := by
    intro i j
    unfold autocorr
    have := integral_add_right_eq_self (μ := volume) (fun w => g w * g (w + (t i - t j))) (t j)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    congr 2; ring
  have hint : ∀ i j, Integrable (fun w => c i * c j * (g (w + t j) * g (w + t i))) :=
    fun i j => (int_shift hg hc (t j) (t i)).const_mul _
  have key : ∑ i ∈ s, ∑ j ∈ s, c i * c j * autocorr g (t i - t j)
      = ∫ w, (∑ i ∈ s, c i * g (w + t i)) ^ 2 := by
    have : ∀ w, (∑ i ∈ s, c i * g (w + t i)) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * (g (w + t j) * g (w + t i)) := by
      intro w; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hshift]
  rw [key]
  exact integral_nonneg fun w => sq_nonneg _

end Translation

/-- The Dirichlet form of the BC translation semigroup: `D_x(g) = Σ_{n ≤ x} λ_n ‖g − τ_{log n} g‖²`. -/
def dirichlet (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lam n * ∫ w, (g w - g (w + Real.log (n : ℝ))) ^ 2

lemma dirichlet_nonneg (x : ℝ) (g : ℝ → ℝ) : 0 ≤ dirichlet x g :=
  Finset.sum_nonneg fun n _ =>
    mul_nonneg (lam_nonneg n) (integral_nonneg fun w => sq_nonneg _)

/-- The archimedean term of the Weil form. -/
def arch (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)

/-- (3) The prime comb is `S_x ‖g‖² − ½ D_x(g)`. -/
theorem primeComb_eq_dirichlet {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb x g = lamSum x * autocorr g 0 - dirichlet x g / 2 := by
  have hc := window_compact hg
  have hcont := window_continuous hg
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, lam n * ∫ w, (g w - g (w + Real.log (n : ℝ))) ^ 2 =
      2 * autocorr g 0 * lam n - 2 * (lam n * autocorr g (Real.log (n : ℝ))) := by
    intro n _
    rw [sqDist_eq hcont hc]; ring
  have hD : dirichlet x g = 2 * autocorr g 0 * lamSum x
      - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lam n * autocorr g (Real.log (n : ℝ)) := by
    unfold dirichlet lamSum
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [primeComb_eq_diag, hD]
  ring

/-- **The Weil form with the Bost–Connes Dirichlet form split off.** -/
theorem weilForm_eq_dirichlet {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = (2 * poleMoment g ^ 2 + arch g - 2 * lamSum x * autocorr g 0) + dirichlet x g := by
  unfold weilForm arch
  rw [primeComb_eq_dirichlet hg]
  ring

/-- (4) **The exact residual inequality**: Weil positivity at `(x, g)` is the domination of the constant `2 S_x ‖g‖²` by
`2 M₀² + arch + D_x` (the BC Dirichlet form is positive; the inequality is the whole content). -/
theorem weilForm_nonneg_iff_dominance {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    0 ≤ weilForm x g ↔
      2 * lamSum x * autocorr g 0 ≤ 2 * poleMoment g ^ 2 + arch g + dirichlet x g := by
  rw [weilForm_eq_dirichlet hg]
  constructor <;> intro h <;> linarith

/-- Since the pole term is nonnegative and the Dirichlet form is nonneg, the BC-positive pieces enter on the SAME side as the
archimedean term; the prime comb is what is subtracted.  In particular a "square" `‖U g‖²` made only from BC data
(`ℓ²`-norms of `√λ_n (g − τ_{log n} g)`) gives `D_x`, not `weilForm`: the term `arch − 2 S_x ‖g‖²` is the missing piece. -/
theorem weilForm_ge_remainder {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g ≥ (2 * poleMoment g ^ 2 + arch g - 2 * lamSum x * autocorr g 0) := by
  rw [weilForm_eq_dirichlet hg]
  linarith [dirichlet_nonneg x g]

end

end RH.BostConnes
