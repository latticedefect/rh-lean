import RiemannHypothesis.SpectralBridge
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# `SpectralCalculus` — the spectral functional calculus of a finite-dimensional symmetric operator

Dispatch (2026-08-31): the physics route's sign operator `sgn(S₂)` is defined as a convergent
series of Chebyshev polynomials in the Hecke operator (`proof.md` 2026-08-31z/bb, the "crux
bridge"). Before that series can be glued, three general facts are needed about ANY symmetric
finite-dimensional operator: (1) a scalar function `φ : ℝ → ℝ` extends to an operator `specOp T φ`
acting diagonally on `T`'s spectrum, (2) `specOp T φ` is itself symmetric with quadratic form
`⟨x, specOp T φ x⟩ = Σᵢ φ(eᵢ)·(coordᵢ x)²`, so `φ ≥ 0` on the spectrum makes it positive — THE
GLUED POSITIVITY the dispatch asks for, general — and (3) when `φ` is (the real-eval of) a
polynomial, `specOp T φ` IS LITERALLY the polynomial applied to `T` in the endomorphism algebra —
so "Tr of a polynomial in the Hecke operator" (the arithmetic Brandt-walk-count object, receipts
`sage/_out/240_cells.jsonl`) and "the spectral functional calculus evaluated on a Chebyshev
polynomial" are the SAME operator, not merely analogous.

## The rebuild rule, discharged (terms shown)

Stood on directly, not reproved: `RiemannHypothesis/SpectralBridge.lean` (READ WHOLE per the
dispatch) — `Vec n`, `LinearMap.IsSymmetric.eigenvalues`/`eigenvectorBasis` (Mathlib's spectral
theorem, `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`), and three of its Part-F/G lemmas
reused verbatim: `SpectralBridge.coordDiag` (the diagonal coordinate action), `inner_eq_sum_repr`
(inner product as coordinate dot product), `inner_apply_eq_sum_sq` (the diagonal quadratic form —
`specOp`'s positivity is a one-line instance of this, not a new argument). SpectralBridge's own
audit already confirmed the corpus (`SpherePacking/`, 829 files) and Mathlib carry no Courant–
Fischer / eigenvalue-minimax content; this file needs none of that — only the diagonal action,
already searched there. NEW searches for this file's content, terms shown: `Chebyshev` in
`SpherePacking/` — 0 hits outside `Dim24/Uniqueness/BS81/Thm14/...` (the unrelated *Fischer inner
product*, per SpectralBridge's own prior audit); Mathlib carries the genuine reduction instead —
`Mathlib/RingTheory/Polynomial/Chebyshev.lean` (`Polynomial.Chebyshev.T`, the polynomial itself)
and `Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Basic.lean`
(`Polynomial.Chebyshev.T_real_cos : (T ℝ n).eval (cos θ) = cos (n * θ)`, the multiple-angle
identity the mandate's Chebyshev-series formula stands on). The polynomial-functional-calculus
bridge (`specOp_eq_aeval` below) stands on `Module.End.aeval_apply_of_hasEigenvector`
(`Mathlib/LinearAlgebra/Eigenspace/Minpoly.lean:50`) — searched for and found before writing (no
project file names or reproves this fact; `RiemannHypothesis`/`ClassicalRH` grepped for `aeval` —
0 hits).

## What is proved (pure trio, no sorry, no axiom, no native_decide)

* `specOp hT hn φ` — the functional calculus itself, built via `Basis.constr` on `T`'s Mathlib
  eigenbasis (`.toBasis`), diagonal with eigenvalue list `φ ∘ eigenvalues`.
* `specOp_apply_eigenvectorBasis`, `specOp_apply` — the diagonal action, and its expansion against
  a general vector through the eigenbasis coordinates (mirrors `SpectralBridge`'s own `coordDiag`
  derivation for `T` itself, one level up the calculus).
* `specOp_isSymmetric` — `specOp hT hn φ` is symmetric for EVERY `φ` (no positivity or boundedness
  needed — pure diagonal-operator algebra).
* `inner_specOp_eq_sum` — the quadratic form, `⟨x, specOp T φ x⟩ = Σᵢ φ(eᵢ)·(bᵢ-coord x)²`, by
  direct instantiation of `SpectralBridge.inner_apply_eq_sum_sq`.
* `specOp_nonneg_of_forall_nonneg` — **THE GLUED POSITIVITY, GENERAL**: `φ ≥ 0` on `T`'s spectrum
  ⟹ `∀ x, 0 ≤ ⟨x, specOp T φ x⟩`. `absOp`/`absOp_nonneg` specialize this to `φ = |·|`, literally
  `⟨x, |T| x⟩ ≥ 0` — item 3 of the dispatch, in general, standing on nothing but linearity and
  `sq_nonneg`.
* `specOp_eq_aeval` — **the polynomial bridge**: for `φ = fun t => p.eval t` (`p : ℝ[X]`),
  `specOp T φ = Polynomial.aeval T p` — the SAME endomorphism the ring-theoretic "polynomial in
  `T`" construction produces. This is what makes "Tr of a Chebyshev-polynomial-in-`S₂`" (the
  arithmetic, Brandt-walk-count object of the dispatch's item 2) and "the spectral calculus applied
  to a Chebyshev polynomial" (this file's `specOp`) literally the same trace, not an analogy.

## Tier

Theorem-grade throughout: every declaration below is checked (`#print axioms`) to the pure trio
(`propext, Classical.choice, Quot.sound`) — verified per-declaration after the build below. No
sorry, no new axiom, no native_decide. Additive only: `SpectralBridge.lean` is not touched.
-/

namespace RiemannHypothesis.SpectralCalculus

open RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## Part A — the functional calculus itself -/

/-- **The spectral functional calculus.** `specOp hT hn φ` is the operator acting diagonally on
`T`'s Mathlib eigenbasis with eigenvalue list `φ ∘ eigenvalues` — the general shape both the
Chebyshev-polynomial operator and the sign operator `sgn(T)` instantiate. -/
noncomputable def specOp {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) : Vec n →ₗ[ℝ] Vec n :=
  (hT.eigenvectorBasis hn).toBasis.constr ℝ
    (fun i => φ (hT.eigenvalues hn i) • hT.eigenvectorBasis hn i)

theorem toBasis_apply_eq {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (i : Fin n) :
    (hT.eigenvectorBasis hn).toBasis i = hT.eigenvectorBasis hn i :=
  congrFun (OrthonormalBasis.coe_toBasis (hT.eigenvectorBasis hn)) i

/-- **The diagonal action.** `specOp hT hn φ` sends the `i`-th eigenvector to `φ(eᵢ)` times
itself. -/
theorem specOp_apply_eigenvectorBasis {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) (i : Fin n) :
    specOp hT hn φ (hT.eigenvectorBasis hn i) =
      φ (hT.eigenvalues hn i) • hT.eigenvectorBasis hn i := by
  unfold specOp
  rw [← toBasis_apply_eq hT hn i]
  exact (hT.eigenvectorBasis hn).toBasis.constr_basis ℝ _ i

/-- **The coordinate expansion.** `specOp hT hn φ` applied to a general vector, expanded through
`T`'s own eigenbasis coordinates — the standard functional-calculus formula, derived the same way
`SpectralBridge.coordDiag` derives it for `T` itself one level down. -/
theorem specOp_apply {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) (x : Vec n) :
    specOp hT hn φ x =
      ∑ i, (φ (hT.eigenvalues hn i) * (hT.eigenvectorBasis hn).repr x i) •
        hT.eigenvectorBasis hn i := by
  set b := hT.eigenvectorBasis hn with hbdef
  conv_lhs => rw [← b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, specOp_apply_eigenvectorBasis hT hn φ i, smul_smul, mul_comm]

/-! ## Part B — `specOp` is symmetric, for every `φ` -/

/-- **`specOp hT hn φ` is symmetric**, for EVERY `φ` — no sign or boundedness hypothesis needed:
a diagonal operator on an orthonormal basis with real coefficients is automatically self-adjoint. -/
theorem specOp_isSymmetric {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) :
    (specOp hT hn φ).IsSymmetric := by
  intro x y
  set b := hT.eigenvectorBasis hn with hbdef
  set g : Fin n → ℝ := fun i => φ (hT.eigenvalues hn i) with hgdef
  have hg : ∀ i, specOp hT hn φ (b i) = g i • b i := specOp_apply_eigenvectorBasis hT hn φ
  rw [inner_eq_sum_repr b x (specOp hT hn φ y), inner_eq_sum_repr b (specOp hT hn φ x) y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDiag b g hg y i, coordDiag b g hg x i]
  ring

/-! ## Part C — the diagonal quadratic form and the glued positivity -/

/-- **The quadratic form of `specOp`.** A direct instance of `SpectralBridge.inner_apply_eq_sum_sq`
one level up the calculus. -/
theorem inner_specOp_eq_sum {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) (x : Vec n) :
    ⟪x, specOp hT hn φ x⟫_ℝ =
      ∑ i, φ (hT.eigenvalues hn i) * ((hT.eigenvectorBasis hn).repr x i) ^ 2 :=
  inner_apply_eq_sum_sq (hT.eigenvectorBasis hn) (fun i => φ (hT.eigenvalues hn i))
    (specOp_apply_eigenvectorBasis hT hn φ) x

/-- **THE GLUED POSITIVITY, GENERAL.** If `φ` is nonnegative on every eigenvalue of `T`, then
`specOp hT hn φ` is a positive-semidefinite quadratic form. No boundedness on `φ` or on `T`'s
spectrum is needed — this is `Finset.sum_nonneg` against `inner_specOp_eq_sum`. -/
theorem specOp_nonneg_of_forall_nonneg {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) {φ : ℝ → ℝ}
    (hφ : ∀ i, 0 ≤ φ (hT.eigenvalues hn i)) (x : Vec n) :
    0 ≤ ⟪x, specOp hT hn φ x⟫_ℝ := by
  rw [inner_specOp_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hφ i) (sq_nonneg _)

/-- **`|T|`, the spectral absolute value.** -/
noncomputable def absOp {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) : Vec n →ₗ[ℝ] Vec n :=
  specOp hT hn abs

/-- **`⟨x, |T| x⟩ ≥ 0`** — the general glued-positivity statement named explicitly in the
dispatch (item 3), for an arbitrary symmetric finite-dimensional `T`. -/
theorem absOp_nonneg {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (x : Vec n) : 0 ≤ ⟪x, absOp hT hn x⟫_ℝ :=
  specOp_nonneg_of_forall_nonneg hT hn (fun _ => abs_nonneg _) x

theorem absOp_isSymmetric {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) : (absOp hT hn).IsSymmetric :=
  specOp_isSymmetric hT hn abs

/-! ## Part D — the polynomial bridge: `specOp` on a polynomial IS the polynomial in `T` -/

/-- **`specOp` evaluated at (the real-eval of) a polynomial is literally `Polynomial.aeval T p`** —
the same endomorphism the ring-theoretic functional calculus produces, not merely an analogous
one. This is what identifies "the spectral Chebyshev calculus" with "the polynomial-in-the-Hecke-
operator" object the arithmetic side (Brandt walk counts) computes. -/
theorem specOp_eq_aeval {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (p : Polynomial ℝ) :
    specOp hT hn (fun t => p.eval t) = Polynomial.aeval T p := by
  set b := hT.eigenvectorBasis hn with hbdef
  set e := hT.eigenvalues hn with hedef
  apply b.toBasis.ext
  intro i
  have hlhs : specOp hT hn (fun t => p.eval t) (b.toBasis i) = p.eval (e i) • b i := by
    rw [toBasis_apply_eq hT hn i]
    exact specOp_apply_eigenvectorBasis hT hn (fun t => p.eval t) i
  have heig : Module.End.HasEigenvector T (e i) (b i) := by
    refine ⟨?_, b.orthonormal.ne_zero i⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hT.apply_eigenvectorBasis hn i
  have haev : (Polynomial.aeval T p) (b i) = p.eval (e i) • b i :=
    Module.End.aeval_apply_of_hasEigenvector heig
  rw [hlhs, toBasis_apply_eq hT hn i, haev]

/-! ## Part E — the Chebyshev instantiation -/

/-- **The Chebyshev functional calculus, at radius `r`.** `chebyOp hT hn r k` applies the degree-`k`
Chebyshev polynomial of the first kind, rescaled to radius `r`, spectrally: at an eigenvalue
`e = r·cos θ`, its value is `T_k(cos θ) = cos(k θ)` (`chebyOp_eigenvalue_of_cos` below). -/
noncomputable def chebyOp {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (r : ℝ) (k : ℕ) : Vec n →ₗ[ℝ] Vec n :=
  specOp hT hn (fun t => (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (t / r))

/-- **The Chebyshev multiple-angle identity, spectrally.** At an eigenvalue written in polar form
`e = r·cos θ` (`r > 0`), `chebyOp hT hn r k` acts on that eigenvector by `cos(k θ)` — the identity
the mandate's Leibniz–Chebyshev series is built from term by term. -/
theorem chebyOp_apply_eigenvectorBasis_of_cos {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) {r : ℝ} (hr : 0 < r) (k : ℕ) {θ : ℝ} {i : Fin n}
    (he : hT.eigenvalues hn i = r * Real.cos θ) :
    chebyOp hT hn r k (hT.eigenvectorBasis hn i) = Real.cos (k * θ) • hT.eigenvectorBasis hn i := by
  unfold chebyOp
  rw [specOp_apply_eigenvectorBasis, he]
  have hdiv : r * Real.cos θ / r = Real.cos θ := by field_simp
  rw [hdiv, Polynomial.Chebyshev.T_real_cos θ (k : ℤ)]
  norm_cast

end RiemannHypothesis.SpectralCalculus
