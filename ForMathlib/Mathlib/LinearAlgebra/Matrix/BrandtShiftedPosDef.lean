/-
Copied verbatim from the YMClosure fix (new-physics @ b7c5a593f,
thesis_final/15_self_energy_synthesis/lean/YMClosure/YangMillsMeasure.lean, as patched by
ymclosure_fix.patch, 2026-10-29): `deligne_eichler_shifted_posDef` and `resolvent_posDef`.
Imports are the source file's own plus `Mathlib.LinearAlgebra.Matrix.PosDef` (at our pin it is no longer
imported by `Mathlib.Analysis.Matrix.Spectrum`); the proofs are unchanged. Not part of the RH DAG; not built by `lake build`.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-- **The Brandt shifted form is positive definite** (PROVEN — replaces
    a false axiom).

    The earlier `axiom` of this name asserted `(β • 1 - B).PosDef` for an
    ARBITRARY real matrix B. That is false (n = 1, B = 100, q = 2, β = 4
    gives β - B = -96) and made every importing module inconsistent.

    What the Brandt matrix B = B_q(p), q ≠ p, does satisfy (Gross 1987):
    1. entries ≥ 0
    2. every row sums to q+1
    3. w_j B_ij = w_i B_ji, i.e. G·B is symmetric for the Brandt metric
       G = diag(dᵢ), dᵢ = 1/wᵢ (any positive multiple also works)

    From 1–3, for β > q+1 the form G(β*I - B) is positive definite:
      xᵀG(βI - B)x = (β - (q+1)) Σ dᵢxᵢ² + ½ Σᵢⱼ dᵢBᵢⱼ(xᵢ - xⱼ)².
    β*I - B itself is not symmetric when the wᵢ differ (at p = 167,
    w = 2 at index 0 and w = 3 at index 11, Ch15 §15.10.9), so it is
    not `PosDef` as a matrix.

    Deligne is not used: positivity at β > q+1 needs only ρ(B) ≤ q+1,
    which 1–3 give. Deligne's |λ_cusp| ≤ 2√q is what gives the spectral
    gap (q+1) - 2√q = (√q-1)².

    Citations:
    - Eichler 1955, "Quaternäre quadratische Formen..."
    - Gross 1987, "Heights and the special values of L-series" -/
theorem deligne_eichler_shifted_posDef (n : ℕ) [Fintype (Fin n)] [DecidableEq (Fin n)]
    (B : Matrix (Fin n) (Fin n) ℝ)
    (q : ℕ) (_hq : q.Prime) (β : ℝ) (hβ : β > (q : ℝ) + 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (h_nonneg : ∀ i j, 0 ≤ B i j)
    (h_row_sum : ∀ i, ∑ j, B i j = (q : ℝ) + 1)
    (h_rev : ∀ i j, d i * B i j = d j * B j i) :
    (Matrix.diagonal d * (β • (1 : Matrix (Fin n) (Fin n) ℝ) - B)).PosDef := by
  set c : ℝ := (q : ℝ) + 1 with hc
  set L := Matrix.diagonal d * (c • (1 : Matrix (Fin n) (Fin n) ℝ) - B) with hL
  have hLij : ∀ i j, L i j = d i * (c * (1 : Matrix (Fin n) (Fin n) ℝ) i j - B i j) := by
    intro i j
    simp only [hL, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  -- G·B symmetric ⇒ L = G((q+1)I − B) symmetric
  have hL_herm : L.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, hLij, hLij]
    by_cases h : i = j
    · subst h; rfl
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
      linear_combination (h_rev i j)
  -- column sums of G·B: ∑ᵢ dᵢ Bᵢⱼ = (q+1) dⱼ
  have h_col : ∀ j, ∑ i, d i * B i j = c * d j := by
    intro j
    calc ∑ i, d i * B i j = ∑ i, d j * B j i := Finset.sum_congr rfl fun i _ => h_rev i j
      _ = d j * ∑ i, B j i := by rw [Finset.mul_sum]
      _ = c * d j := by rw [h_row_sum j, mul_comm]
  -- xᵀ L x = ½ ∑ᵢⱼ dᵢ Bᵢⱼ (xᵢ − xⱼ)² ≥ 0
  have hL_psd : L.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hL_herm fun x => ?_
    have hLx : ∀ i, L.mulVec x i = c * d i * x i - ∑ j, d i * B i j * x j := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hLij, Matrix.one_apply, mul_sub, sub_mul,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have hA1 : ∑ i, ∑ j, d i * B i j * x i ^ 2 = c * ∑ i, d i * x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (∑ j, d i * B i j * x i ^ 2) = d i * x i ^ 2 * ∑ j, B i j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, h_row_sum i]
      ring
    have hA3 : ∑ i, ∑ j, d i * B i j * x j ^ 2 = c * ∑ j, d j * x j ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, h_col j]; ring
    have hQ : dotProduct (star x) (L.mulVec x)
        = c * ∑ i, d i * x i ^ 2 - ∑ i, ∑ j, d i * B i j * x i * x j := by
      unfold dotProduct
      calc ∑ i, star x i * L.mulVec x i
          = ∑ i, (c * (d i * x i ^ 2) - ∑ j, d i * B i j * x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.star_apply, star_trivial, hLx, mul_sub, Finset.mul_sum]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ => by ring
        _ = c * ∑ i, d i * x i ^ 2 - ∑ i, ∑ j, d i * B i j * x i * x j := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hexp : ∑ i, ∑ j, d i * B i j * (x i - x j) ^ 2
        = ∑ i, ∑ j, d i * B i j * x i ^ 2 - 2 * ∑ i, ∑ j, d i * B i j * x i * x j
          + ∑ i, ∑ j, d i * B i j * x j ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have key : dotProduct (star x) (L.mulVec x)
        = (1 / 2) * ∑ i, ∑ j, d i * B i j * (x i - x j) ^ 2 := by
      rw [hQ, hexp, hA1, hA3]; ring
    rw [key]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (mul_nonneg (hd i).le (h_nonneg i j)) (sq_nonneg _)
  -- G(βI − B) = (β − (q+1))·G + L
  have h_split : Matrix.diagonal d * (β • (1 : Matrix (Fin n) (Fin n) ℝ) - B)
      = (β - c) • Matrix.diagonal d + L := by
    rw [hL, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      sub_smul]
    abel
  rw [h_split]
  exact ((Matrix.PosDef.diagonal hd).smul (sub_pos.mpr hβ)).add_posSemidef hL_psd

/-- **The Brandt covariance K = [G(β*I - B)]⁻¹ is positive definite.**

    Full chain:
    1. G(β*I - B) is PD (`deligne_eichler_shifted_posDef`, proven above
       from the Brandt properties)
    2. PD → inverse PD (Mathlib: `Matrix.PosDef.inv`)

    K is K_coord = (β*I - B)⁻¹G⁻¹ of Ch15 §15.10.8. The raw resolvent
    (β*I - B)⁻¹ is PD only when B itself is symmetric. -/
theorem resolvent_posDef (n : ℕ) [Fintype (Fin n)] [DecidableEq (Fin n)]
    (B : Matrix (Fin n) (Fin n) ℝ)
    (q : ℕ) (hq : q.Prime) (β : ℝ) (hβ : β > (q : ℝ) + 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (h_nonneg : ∀ i j, 0 ≤ B i j)
    (h_row_sum : ∀ i, ∑ j, B i j = (q : ℝ) + 1)
    (h_rev : ∀ i j, d i * B i j = d j * B j i) :
    (Matrix.diagonal d * (β • (1 : Matrix (Fin n) (Fin n) ℝ) - B))⁻¹.PosDef :=
  Matrix.PosDef.inv
    (deligne_eichler_shifted_posDef n B q hq β hβ d hd h_nonneg h_row_sum h_rev)

#print axioms deligne_eichler_shifted_posDef
#print axioms resolvent_posDef
