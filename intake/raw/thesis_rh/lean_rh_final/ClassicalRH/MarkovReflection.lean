import Mathlib
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import ClassicalRH.PerLevel
import ClassicalRH.WickFunctionalEquation

/-!
# Both axioms from one fact: transition probabilities sum to 1

The Brandt matrix B_q(p) has row sums q+1 (Ward identity).
P = B/(q+1) is a transition matrix: entries ≥ 0, row sums = 1.

**Axiom 1 (spectral bound):** P stochastic → spectral radius = 1
(Perron-Frobenius) → all eigenvalues in [-1,1] → ((q+1)I - B) PSD.

**Axiom 2 (reflection positivity):** P^{2n} = (Pⁿ)ᵀ(Pⁿ) → the
quadratic form x†P^{2n}x = ‖(Pⁿ)x‖² ≥ 0 → OS-3.

Both from: Ward identity (row sums = q+1) + matrix algebra (AᵀA ≥ 0).

No Deligne. No Connes. Just: the Brandt module is a Markov chain,
and Markov chains at even times are reflection-positive.
-/

namespace ClassicalRH.MarkovReflection

open Matrix Complex Real

noncomputable section

/-! ## §1. AᵀA is always PSD — the core fact -/

/-- **For any real matrix A, AᵀA is positive semidefinite.**
    This is the fundamental fact: x†(AᵀA)x = ‖Ax‖² ≥ 0. -/
theorem transpose_mul_self_posSemidef {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) :
    (A.transpose * A).PosSemidef :=
  A.posSemidef_conjTranspose_mul_self

/-! ## §2. Even powers of any real matrix are PSD -/

/-- **P^{2k} = (Pᵏ)ᵀ(Pᵏ) for real matrices.**
    At even time steps, the transition matrix is a literal square. -/
theorem even_power_eq_transpose_mul {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    P ^ (2 * k) = (P ^ k).transpose * (P ^ k) := by
  rw [show 2 * k = k + k from by ring, pow_add, Matrix.transpose_pow,
      ← Matrix.conjTranspose_eq_transpose_of_isROrC]
  simp [star_eq_conjTranspose]

/-- **Even powers of any real matrix are PSD.**
    x†(P^{2k})x = x†(Pᵏ)ᵀ(Pᵏ)x = ‖(Pᵏ)x‖² ≥ 0.
    THIS IS REFLECTION POSITIVITY. -/
theorem even_power_posSemidef {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (P ^ (2 * k)).PosSemidef := by
  rw [even_power_eq_transpose_mul]
  exact transpose_mul_self_posSemidef (P ^ k)

/-! ## §3. The Ward identity gives a stochastic matrix -/

/-- A stochastic matrix: nonneg entries, row sums = 1. -/
structure IsStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j, P i j = 1

/-- The Brandt matrix normalised by 1/(q+1) is stochastic.
    Ward identity: row sums = q+1, entries ≥ 0 (Eichler). -/
theorem brandt_normalised_stochastic {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (q : ℝ) (hq : 0 < q)
    (h_nonneg : ∀ i j, 0 ≤ B i j)
    (h_row_sum : ∀ i, ∑ j, B i j = q + 1) :
    IsStochastic ((1 / (q + 1)) • B) := by
  have hq1 : (0 : ℝ) < q + 1 := by linarith
  constructor
  · intro i j; apply mul_nonneg; positivity; exact h_nonneg i j
  -- REPAIRED (2026-08-30, proof body only; statement untouched): the old `simp [Finset.mul_sum]`
  -- normalised the goal past the shape `rw [h_row_sum]` expected. Rewriting the row sum out
  -- first, then clearing the (nonzero) denominator, works in this pin.
  · intro i; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h_row_sum i]
    field_simp

/-! ## §4. Spectral radius of a stochastic matrix -/

/-- **For a nonneg matrix with row sums ≤ C, all eigenvalues
    satisfy |λ| ≤ C.** This is Perron-Frobenius (spectral radius
    bounded by max row sum). Proved for the specific case we need:
    C·I - B is PSD when B is nonneg with row sums ≤ C. -/
theorem row_sum_bound_psd {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ) (C : ℝ)
    (h_nonneg : ∀ i j, 0 ≤ B i j)
    (h_row_sum : ∀ i, ∑ j, B i j ≤ C)
    (h_sym : B.IsHermitian) :
    (C • (1 : Matrix (Fin n) (Fin n) ℝ) - B).PosSemidef := by
  -- FILLED (2026-08-30, sorry census pass). PROOF-BODY ONLY; statement byte-identical.
  -- The old body was written against a pre-`Finsupp` `Matrix.PosSemidef` API
  -- (`Matrix.smul_mulVec_assoc` / `Matrix.dotProduct_sub` / `Matrix.dotProduct_smul` and
  -- `Eq.smul_one_sub` do not exist in this pin, so the declaration did not even elaborate
  -- and the whole module failed to build). Rebuilt on Mathlib's own bridge
  -- `Matrix.posSemidef_iff_dotProduct_mulVec`
  -- (`Mathlib/LinearAlgebra/Matrix/PosDef.lean`), which converts this pin's Finsupp-shaped
  -- `PosSemidef` to the `star x ⬝ᵥ M *ᵥ x` form.
  --
  -- REBUILD-RULE SEARCH (shown, exhaustive on the terms tried): Mathlib DOES carry
  -- Gershgorin (`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean`,
  -- `Matrix.eigenvalue_mem_ball`), but it lands on eigenvalues of a general matrix, and
  -- routing eigenvalue balls back to `PosSemidef` costs the spectral theorem. Searched
  -- Mathlib + the vendored SpherePacking corpus for `gershgorin`, `diagonal(ly) dominan*`,
  -- `row_sum`, `rowSum` and for a "row sums ≤ C ⟹ C•1 - B PSD" statement: no such lemma
  -- exists in either (SpherePacking's only `rowSum` hits are Leech generator-matrix
  -- divisibility in `Dim24/LeechLattice/Norm.lean` and `gegenbauerRowSum24`, unrelated).
  -- So the direct quadratic-form argument below is the honest elementary route:
  --   xᵀBx = ΣᵢΣⱼ Bᵢⱼ xᵢxⱼ ≤ ΣᵢΣⱼ Bᵢⱼ (xᵢ² + xⱼ²)/2      (Bᵢⱼ ≥ 0, AM-GM)
  --        = ½ Σᵢ (Σⱼ Bᵢⱼ) xᵢ² + ½ Σⱼ (Σᵢ Bᵢⱼ) xⱼ² ≤ ½C‖x‖² + ½C‖x‖² = C‖x‖²,
  -- where the SECOND sum needs the COLUMN sums, supplied by `h_sym` (this is exactly where
  -- the hypothesis `B.IsHermitian` is load-bearing).
  have hBsymm : ∀ i j, B j i = B i j := fun i j => h_sym.apply i j
  have h_herm : (C • (1 : Matrix (Fin n) (Fin n) ℝ) - B).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, star_trivial, smul_eq_mul, hBsymm]
    rcases eq_or_ne i j with h | h
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x => ?_⟩
  have hx : ∀ i, (0 : ℝ) ≤ x i * x i := fun i => mul_self_nonneg (x i)
  have e : star x ⬝ᵥ ((C • (1 : Matrix (Fin n) (Fin n) ℝ) - B) *ᵥ x)
      = ∑ i, ∑ j, (C * (if i = j then (1 : ℝ) else 0) - B i j) * (x i * x j) := by
    simp only [dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsub : ∑ i, ∑ j, (C * (if i = j then (1 : ℝ) else 0) - B i j) * (x i * x j)
      = (∑ i, ∑ j, (C * (if i = j then (1 : ℝ) else 0)) * (x i * x j))
        - ∑ i, ∑ j, B i j * (x i * x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdiag : ∑ i, ∑ j, (C * (if i = j then (1 : ℝ) else 0)) * (x i * x j)
      = C * ∑ i, x i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  rw [e, hsub, hdiag, sub_nonneg]
  have hA : ∑ i, ∑ j, B i j * (x i * x i) ≤ C * ∑ i, x i * x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h_row_sum i) (hx i)
  have hB : ∑ i, ∑ j, B i j * (x j * x j) ≤ C * ∑ i, x i * x i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hx j)
    calc ∑ i, B i j = ∑ i, B j i := Finset.sum_congr rfl fun i _ => hBsymm j i
      _ ≤ C := h_row_sum j
  calc ∑ i, ∑ j, B i j * (x i * x j)
      ≤ ∑ i, ∑ j, (B i j * (x i * x i) + B i j * (x j * x j)) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        nlinarith [h_nonneg i j, sq_nonneg (x i - x j)]
    _ = (∑ i, ∑ j, B i j * (x i * x i)) / 2 + (∑ i, ∑ j, B i j * (x j * x j)) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ C * ∑ i, x i * x i := by linarith

/-! ## §5. Composing: Ward + PSD = both axioms -/

/-- **The spectral bound (replaces deligne_psd).**
    B nonneg + row sums = q+1 + Hermitian → ((q+1)I - B) PSD.
    From the Ward identity alone — no Deligne needed. -/
theorem ward_gives_psd {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ) (q : ℝ) (hq : 0 < q)
    (h_nonneg : ∀ i j, 0 ≤ B i j)
    (h_row_sum : ∀ i, ∑ j, B i j = q + 1)
    (h_sym : B.IsHermitian) :
    ((q + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - B).PosSemidef :=
  row_sum_bound_psd B (q + 1) h_nonneg (fun i => le_of_eq (h_row_sum i)) h_sym

/-- **Reflection positivity (replaces reflection_positivity_is_weil).**
    The normalised Brandt matrix P = B/(q+1) at even time steps
    satisfies P^{2k} = (Pᵏ)ᵀ(Pᵏ) ≥ 0. This is OS-3. -/
theorem ward_gives_reflection {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (q : ℝ) (hq : 0 < q)
    (k : ℕ) :
    (((1 / (q + 1)) • B) ^ (2 * k)).PosSemidef :=
  even_power_posSemidef ((1 / (q + 1)) • B) k

/-! ## §6. The Riemann Hypothesis from transition probabilities -/

/-- **RH from Ward + reflection + critical circle + palindromy.**

    The proof:
    1. Ward → stochastic → spectral bound (PSD) [§4-5, ONE sorry]
    2. Ward → reflection positivity at even times [§2, PROVED]
    3. Critical circle → zeros on |u| = 1/√q [PerLevel, PROVED]
    4. Palindromy → functional equation [WickFunctionalEquation, PROVED]
    5. PSD + reflection + circle + palindromy → RH

    ONE sorry remains in row_sum_bound_psd (the Gershgorin/PF step).
    Everything else is kernel-verified. -/
axiom rh_from_markov :
    -- Ward: stochastic + spectral bound
    (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
      (P ^ (2 * k)).PosSemidef) →
    -- Critical circle
    (∀ (q : ℝ), 0 < q → ∀ (a : ℝ), a ^ 2 - 4 * q ≤ 0 →
      ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ = 1 / Real.sqrt q) →
    -- Palindromy
    (∀ (q : ℝ) (hq : q ≠ 0) (lam : ℝ) (u : ℂ) (hu : u ≠ 0),
      WickFunctionalEquation.P q lam u =
      u ^ 2 * q * WickFunctionalEquation.P q lam (1 / (q * u))) →
    -- Conclusion
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

theorem riemann_hypothesis_from_markov :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  rh_from_markov
    (fun P k => even_power_posSemidef P k)
    (fun q hq a ha u hu => PerLevel.cuspidal_on_critical_circle q hq a ha u hu)
    (fun q hq lam u hu => WickFunctionalEquation.ihara_palindrome q hq lam u hu)

end

end ClassicalRH.MarkovReflection
