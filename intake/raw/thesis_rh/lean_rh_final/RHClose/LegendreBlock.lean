/-
# LegendreBlock — the even-Legendre companion of `MatrixBlock.block_of_matrix`

2026-09-04. `RiemannHypothesis/BandKernel.lean:212` (`stability_band_299`) still carries
one hypothesis whose analytic content is not discharged, `hM`:

    ∀ c : Fin 45 → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x₀) 45 j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x₀ 45 (halfWidth x₀) 45 j k

at `x₀ = 299/100`, `T₀ = J₀ = 45`, `lam = 2437/10¹¹`.  `MatrixBlock.block_of_matrix` states
it in the MONOMIAL basis `monoLp a j = w^{2j}`, where the Gram matrix
`G_{jk} = 2a^{2j+2k+1}/(2j+2k+1)` is a scaled Hilbert matrix: at `J = 45`,
`λ_min(G) = 8.898e−104`, `cond(G) = 1.244e+103`, and the pencil `M − lam·G` has
`λ_min = 8.796e−104`, so an entrywise Gershgorin perturbation must satisfy
`ε ≤ λ_min/J = 1.955e−105` — 104 significant digits.

This file is the same reduction through the EVEN-LEGENDRE family `L_i(w) = P_{2i}(w/a)`,
where the Gram is DIAGONAL, `Ĝ_i = 2a/(4i+1)`, `cond(Ĝ) = 177` exactly, and the same pencil
has `λ_min(M̂ − lam·Ĝ) = 1.892e−10`, i.e. `ε ≤ 4.204e−12` — 11 digits.  The arb certificate
that already produces the block (`sage/259_ball_certificate_multi.sage`, run through
`sage/265_lean_hypotheses_certificate.sage`) works in exactly this basis and achieves entry
radius `8.208e−20`, so it clears the Legendre tolerance by a factor `5.1e+7`.  93.3 of the
104 monomial digits are a basis artifact.  Receipt: `sage/_out/299_legendre_block_margin.json`.

## The route

`crossForm` is symmetric and bilinear and `polySpace a J` is the span of `monoLp`; but
nothing in `MatrixBlock`'s argument uses the monomials.  §1 restates it for an ARBITRARY
family `e : Fin K → L²(I)` whose span contains `polySpace a J`, and §2 converts the
resulting kernel hypothesis `hK` back into the monomial `hM` that `BandKernel` consumes.
§3–§5 build the even-Legendre family as an explicit combination of monomials, so that the
Gram entry is a finite RATIONAL double sum times `a` (the only analysis needed is
`∫_{-a}^{a} w^{2n} = 2a^{2n+1}/(2n+1)`, §4).  §6 is the one open statement: the rational
orthogonality identity.  §7–§10 close the chain: diagonal Gram ⟹ linear independence ⟹
span equality (by dimension) ⟹ the Legendre `hM` implies the monomial `hM` ⟹ Stability.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean
corpus (and Mathlib under it) almost always already contains or has REDUCED what you are
about to build.  Before any build, derivation, or agent dispatch: (1) search the corpus
under MATHEMATICAL names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be named, the search has
not happened — stop and search.  Absence claims require an exhaustive SHOWN search (terms
listed).  THE THIRD CORPUS: `ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`
under `lean_rh_final` are corpora under the SAME rule.

## The search run (terms shown) — Legendre polynomials and their orthogonality

**Mathlib.** Terms grepped over the whole of `Mathlib/`: `legendre`, `Legendre`,
`orthogonal polynomial`, `OrthogonalPolynomial`, `Gegenbauer`, `Chebyshev`, `Hermite`,
`Laguerre`, `Jacobi`, `Rodrigues`.  Every `Legendre` hit is the LEGENDRE SYMBOL
(`Mathlib/NumberTheory/LegendreSymbol/*`, `Mathlib/Tactic/NormNum/LegendreSymbol.lean`) or
Legendre's factorial/duplication formulas (`Gamma/Beta.lean`, `Data/Nat/Multiplicity.lean`)
— number theory, not the polynomials.  The ONLY orthogonal-polynomial family in Mathlib
under the name Legendre is `Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean`
(`Polynomial.shiftedLegendre : ℕ → ℤ[X]`, the `[0,1]`-shifted family, five declarations:
`shiftedLegendre`, `factorial_mul_shiftedLegendre_eq` (a Rodrigues formula),
`coeff_shiftedLegendre`, `neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq`,
`shiftedLegendre_eval_symm`) — read in full: it proves NO orthogonality relation and NO
integral of a product, and it is an `ℤ[X]` object with no `MeasureTheory` interface.
`Mathlib/RingTheory/Polynomial/Chebyshev.lean` and `Mathlib/RingTheory/Polynomial/Hermite/`
likewise carry no orthogonality integral.  There is no `OrthogonalPolynomial` namespace and
no `Gegenbauer` anywhere in Mathlib.  **Confirmed absence: Mathlib has no Legendre
orthogonality relation.**

**SpherePacking corpus.** `gegenbauer (lam : ℝ) : ℕ → Polynomial ℝ` does exist —
`SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/Defs.lean:36`, by the classical
three-term recurrence, general in `λ`, so `λ = 1/2` IS the Legendre family.  Read in full,
together with the 30 files that grep for `gegenbauer` in that tree
(`Gegenbauer24/NormalizedRecurrence.lean`, `KernelPSD.lean`, `ZonalKernelPSD.lean`,
`F24Coefficients.lean`, `PSD/*`, `Thm14/AdditionTheorem/*`, `Delsarte.lean`,
`Thm13Certificate.lean`): what is proved there is normalisation at `t = 1`
(`Gegenbauer24_eval_one`), the recurrence, the ADDITION theorem on `S²³` and zonal-kernel
positive semidefiniteness via harmonic projections (`Submodule.orthogonalProjection` on
`Harm k`).  The word `orthogonal` occurs there only as `orthogonalProjection`.  There is no
`∫_{-1}^{1} C_m C_n (1−t²)^{λ−1/2} dt` — no weighted-orthogonality integral at all.
**Confirmed absence: the SpherePacking corpus has the family but not the orthogonality
integral.**  (`gegenbauer` is also unusable here directly: it is fixed at
`gegenbauer24Param = 11` everywhere downstream, and it is a `Polynomial ℝ`, whereas the
Gram entries here must land in `L²(I)` inner products.)

**Third corpus.** `ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`, `RHClose/`
grepped for `legendre`, `Legendre`, `gegenbauer`, `Rodrigues`, `orthogonal`, `Orthonormal`:
every `Legendre` hit is `legendreSym 167` (`ClassicalRH/Confluence/LevelTraceIdentity167*.lean`,
`FrickeDressing.lean`), every `gegenbauer` hit is a docstring pointer to the SpherePacking
files above, `Rodrigues` has zero hits, and the `orthogonal` hits are
`Submodule.orthogonal`/`orthogonalProjection` on `polySpace` (`FiniteCertificate.lean`) and
on Hilbert subspaces elsewhere.  **Confirmed absence: no Legendre polynomial, no orthogonal
polynomial family, and no orthogonality integral in our own trees.**

In-house inputs actually used: `RiemannHypothesis/MatrixBlock.lean` (`gram`, `blockMat`,
`quadForm_sum`, `norm_sq_sum`, `block_of_matrix`), `RiemannHypothesis/FiniteCertificate.lean`
(`monoLp`, `polySpace`, `monoLp_mem`, `polySpace_finiteDimensional`),
`RiemannHypothesis/WindowL2.lean` (`box`, `L2Box`, `inner_toLp`, `crossForm`, `quadForm`).
Mathlib used: `integral_pow` (`Analysis/SpecialFunctions/Integrals/Basic.lean:172`, root
namespace), `integral_Icc_eq_integral_Ioc`, `intervalIntegral.integral_of_le`,
`Odd.neg_pow`, `odd_two_mul_add_one`, `Submodule.mem_span_range_iff_exists_fun`,
`linearIndependent_iff'`, `finrank_span_eq_card`, `finrank_range_le_card`,
`Submodule.eq_of_le_of_finrank_le`, `sum_inner`, `inner_sum`, `real_inner_smul_left/right`.

## Status

**2026-09-14: `legEvenCoeff_orthogonality` (§6) PROVED — the file is now sorry-free.** §5b
adds the Rodrigues + integration-by-parts machinery (`legK`, `legW`, `legE`, `legA`, and the
`legR_*`/`legK_legW_*` lemmas) that closes it; see §5b's own docstring for the route and the
corpus files stood on. `#print axioms` after `lake build RHClose.LegendreBlock`
(2026-09-14) — pure trio (`propext`, `Classical.choice`, `Quot.sound`), nothing else, on
every one of: `legEvenCoeff_orthogonality`, `inner_legLp_diag`, `legLp_linearIndependent`,
`polySpace_le_span_legLp`, `hM_of_legendre`, `stability_band_of_legendre` (and transitively
`inner_legLp_self_pos`, `legendre_gram_sum`). No `axiom`, no `native_decide`, no `decide`.

Below is the original (2026-09-04) status note, kept for the record of what the gap was
before it closed. It was a statement about rational numbers with no analysis in it, verified
exactly in ℚ for all `1035` pairs `(i,k)` with `i, k < 45` by
`sage/299_legendre_block_margin.sage`
(`rational_orthogonality_max_abs_dev = 0`, `legendre_coeff_vs_recurrence_max_abs_dev = 0`),
and gated against rigorous arb box integrals for eight `(i,k)` pairs
(`box_integral_gate`, all consistent).

`#print axioms`, checked in this build (2026-09-04):

* pure trio (`propext`, `Classical.choice`, `Quot.sound`) — `block_of_matrix_family`,
  `hM_mono_of_block`, `integral_box_pow`, `inner_monoLp`, `inner_legLp`,
  `legEvenCoeff_self_pos`, `legLp_mem_polySpace`;
* trio + `sorryAx` — `inner_legLp_diag`, `inner_legLp_self_pos`, `legLp_linearIndependent`,
  `polySpace_le_span_legLp`, `legendre_gram_sum`, `hM_of_legendre`,
  `stability_band_of_legendre`, i.e. everything downstream of §6 and nothing else.

No `axiom`, no `native_decide`, no `decide`.
-/
import RiemannHypothesis.MatrixBlock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RHClose.LegendreBlock

open MeasureTheory Finset
open scoped RealInnerProductSpace
open RiemannHypothesis
open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RiemannHypothesis.MatrixBlock

variable {a x T : ℝ}

/-! ## §1 The block hypothesis from an ARBITRARY spanning family

`MatrixBlock.block_of_matrix` is the case `e = monoLp`.  Nothing in its proof uses the
monomials: only that the family spans `polySpace a J`. -/

/-- **`hK` from the matrix pencil in an arbitrary basis.** If the span of `e` contains the
even polynomials of degree `< 2J`, a `K × K` matrix inequality in the family `e` gives the
kernel hypothesis of `FiniteCertificate.headCertificate_of_finite`. -/
theorem block_of_matrix_family {J K : ℕ} {lam : ℝ} (e : Fin K → L2Box a)
    (hspan : polySpace a J ≤ Submodule.span ℝ (Set.range e))
    (hM : ∀ d : Fin K → ℝ,
      lam * (∑ i, ∑ l, d i * d l * ⟪e i, e l⟫)
        ≤ ∑ i, ∑ l, d i * d l * crossForm x T a (e i) (e l)) :
    ∀ p ∈ polySpace a J, lam * ‖p‖ ^ 2 ≤ quadForm x T a p := by
  intro p hp
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan hp)
  rw [← hd, norm_sq_sum, quadForm_sum]
  exact hM d

/-! ## §2 Back to the monomial `hM` that `BandKernel.stability_band_299` consumes -/

/-- **The monomial matrix inequality from the kernel hypothesis.** The converse direction of
`MatrixBlock.block_of_matrix`: `Σ c_j c_k G_{jk} = ‖Σ c_k w^{2k}‖²` and
`Σ c_j c_k M_{jk} = Q(Σ c_k w^{2k})`, and that vector lies in `polySpace a J`. -/
theorem hM_mono_of_block {J : ℕ} {lam : ℝ}
    (hK : ∀ p ∈ polySpace a J, lam * ‖p‖ ^ 2 ≤ quadForm x T a p) :
    ∀ c : Fin J → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram a J j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x T a J j k := by
  intro c
  have hmem : (∑ k : Fin J, c k • monoLp a (k : ℕ)) ∈ polySpace a J :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (monoLp_mem a k.isLt)
  have h := hK _ hmem
  rw [norm_sq_sum, quadForm_sum] at h
  simpa only [gram, blockMat] using h

/-! ## §3 The even Legendre family, as an explicit combination of monomials

`P_{2i}(s) = Σ_{j ≤ i} c_{i,j} s^{2j}` with
`c_{i,j} = (−1)^{i−j} 2^{−2i} C(2i, i−j) C(2i+2j, 2i)`
(the standard closed form `P_n(s) = 2^{−n} Σ_m (−1)^m C(n,m) C(2n−2m, n) s^{n−2m}` at
`n = 2i`, `m = i − j`).  Verified against the three-term recurrence exactly in ℚ for
`i < 45` by `sage/299_legendre_block_margin.sage`. -/

/-- The coefficient of `s^{2j}` in `P_{2i}(s)`. -/
noncomputable def legEvenCoeff (i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i - j) * ((2 : ℝ) ^ (2 * i))⁻¹ * (Nat.choose (2 * i) (i - j) : ℝ)
    * (Nat.choose (2 * i + 2 * j) (2 * i) : ℝ)

/-- `L_i(w) = P_{2i}(w/a)` as an element of `L²(I)`. -/
noncomputable def legLp (a : ℝ) (i : ℕ) : L2Box a :=
  ∑ j ∈ range (i + 1), (legEvenCoeff i j / a ^ (2 * j)) • monoLp a j

/-- The leading coefficient `c_{i,i} = C(4i, 2i)/4^i` is positive. -/
theorem legEvenCoeff_self_pos (i : ℕ) : 0 < legEvenCoeff i i := by
  unfold legEvenCoeff
  have h1 : (0 : ℝ) < (Nat.choose (2 * i) 0 : ℝ) := by
    simp
  have h2 : (0 : ℝ) < (Nat.choose (2 * i + 2 * i) (2 * i) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  simp only [Nat.sub_self, pow_zero, one_mul]
  positivity

/-! ## §4 The one integral: `∫_{-a}^{a} w^{2n} = 2a^{2n+1}/(2n+1)` -/

theorem integral_box_pow (ha : 0 ≤ a) (n : ℕ) :
    (∫ w in box a, w ^ (2 * n)) = 2 * a ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), integral_pow]
  rw [(odd_two_mul_add_one n).neg_pow a]
  push_cast
  ring

/-- The monomial Gram entry, in closed form. -/
theorem inner_monoLp (ha : 0 ≤ a) (j k : ℕ) :
    ⟪monoLp a j, monoLp a k⟫ = 2 * a ^ (2 * (j + k) + 1) / (2 * ((j : ℝ) + k) + 1) := by
  unfold monoLp
  rw [inner_toLp]
  have hpt : ∀ w : ℝ, w ^ (2 * j) * w ^ (2 * k) = w ^ (2 * (j + k)) := by
    intro w; rw [← pow_add]; congr 1; ring
  simp_rw [hpt]
  rw [integral_box_pow ha (j + k)]
  push_cast
  ring

/-! ## §5 The Legendre Gram entry is `2a` times a RATIONAL double sum

This is the point of the basis change: the `a`-powers cancel completely, so the Gram is
`2a · (a rational number depending only on `i` and `k`)`. -/

theorem inner_legLp (ha : 0 < a) (i k : ℕ) :
    ⟪legLp a i, legLp a k⟫
      = 2 * a * ∑ j ∈ range (i + 1), ∑ l ∈ range (k + 1),
          legEvenCoeff i j * legEvenCoeff k l / (2 * ((j : ℝ) + l) + 1) := by
  have hane : a ≠ 0 := ne_of_gt ha
  unfold legLp
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_right, inner_monoLp ha.le]
  have hpow : a ^ (2 * (j + l) + 1) = a ^ (2 * j) * a ^ (2 * l) * a := by
    rw [show 2 * (j + l) + 1 = 2 * j + 2 * l + 1 by ring, pow_add, pow_add, pow_one]
  have hj : a ^ (2 * j) ≠ 0 := pow_ne_zero _ hane
  have hl : a ^ (2 * l) ≠ 0 := pow_ne_zero _ hane
  have hden : (2 * ((j : ℝ) + l) + 1) ≠ 0 := by positivity
  rw [hpow]
  field_simp

/-! ## §5b Rodrigues + integration by parts, purely algebraically (2026-09-14)

Proves `legEvenCoeff_orthogonality` (§6) via the Rodrigues route named in the header's
`## The map`, standing on the corpus files cited there:
`Mathlib/RingTheory/Polynomial/ShiftedLegendre.lean` (template for the binomial-expansion +
`iterate_derivative` computation — its `factorial_mul_shiftedLegendre_eq` is for the
`[0,1]`-shifted family and is not reused directly; the SAME technique is redone here for the
unshifted `(X²-1)^n` so the coefficients land exactly on `legEvenCoeff`, avoiding a further
change-of-variables), `Mathlib/Algebra/Polynomial/Derivative.lean`
(`coeff_iterate_derivative`, `iterate_derivative_mul`, `iterate_derivative_X_sub_pow`,
`iterate_derivative_X_add_pow`, `derivative_pow`, `derivative_X_pow`), and
`Mathlib/Data/Nat/Choose/{Basic,Sum}.lean` (`descFactorial_eq_factorial_mul_choose`,
`choose_symm`, `choose_mul_factorial_mul_factorial`, `sub_pow`). The "no analysis" reading in
§6's docstring is realised literally: `legK` below is built from real `intervalIntegral` (so
the Fundamental Theorem of Calculus for polynomials —
`Polynomial.hasDerivAt` + `intervalIntegral.integral_eq_sub_of_hasDerivAt`, both in
`Mathlib/Analysis/Calculus/Deriv/Polynomial.lean` and
`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean` — supplies the
integration-by-parts step for free) but every one of its VALUES on the polynomials that
occur here is a ratio of factorials, matching `sage/299_legendre_block_margin.sage`'s
rational check.

**Route.** `legW n = (X²-1)^n`. Rodrigues (`legW_rodrigues`): the `2i`-th derivative of
`legW (2*i)` is `2^(2i)(2i)! • legE i`, where `legE i` has the same coefficients as `legLp`
(binomial expansion of `legW`, `coeff_iterate_derivative`, `Nat.choose_symm`). Boundary
vanishing (`legW_eval_vanish`): `derivative^[m] (legW n)` vanishes at `±1` for `m < n`, via
`legW n = (X - 1)^n * (X + 1)^n` and Leibniz. Integration by parts (`legK_ibp`, from the real
FTC applied to `derivative (p * q)`) plus boundary vanishing gives the recursion
`legR_recursion`: `legK (X^m * derivative^[t] (legW n)) = -m • legK (X^(m-1) *
derivative^[t-1] (legW n))` for `1 ≤ t ≤ n` (no hypothesis on `m` needed — it also covers the
`m = 0` base case). Induction on `m` gives `legR_vanish` (`m < t ≤ n ⇒ legK (X^m *
derivative^[t] (legW n)) = 0`) and, diagonally, `legR_diag_step` (`s ≤ n ⇒ legK (X^s *
derivative^[s] (legW n)) = (-1)^s s! * legK (legW n)`). A second, independent IBP recursion
(`legK_legW_recursion`, from `derivative (legW n) = 2n • (X * legW (n-1))` and `X² * legW
(n-1) = legW n + legW (n-1)`) gives the classical Wallis-type reduction `legK (legW n) =
-(2n)/(2n+1) * legK (legW (n-1))`, closed in `legK_legW_closed` to `(-1)^n 2^(2n+1) (n!)²
/(2n+1)!`. Combining Rodrigues with `legR_vanish`/`legR_diag_step`/`legK_legW_closed` gives
`legA i l := legK (X^(2l) * legE i)` in closed form: `0` for `l < i` (`legA_vanish`) and
`2^(2i+1)((2i)!)²/(4i+1)!` at `l = i` (`legA_diag`). `legS_eq` rewrites the double sum in
`legEvenCoeff_orthogonality`'s statement as `Σ_l legEvenCoeff k l * (legA i l)/2` (swap the
sum order, `legA_eq_sum` unwinds `legA` back to the same rational form); `legS_symm` gives
the `i ↔ k` swap needed when `i < k`. The rest is `Finset.sum_eq_single` plus one factorial
identity (`Nat.choose_mul_factorial_mul_factorial`) for the diagonal value. -/

open Polynomial Nat intervalIntegral

/-- `legK p := ∫_{-1}^{1} p`, as a genuine real `intervalIntegral`. Used only inside this
file's proof of `legEvenCoeff_orthogonality`; every VALUE it takes on the polynomials built
here is rational (matched against `sage/299_legendre_block_margin.sage`'s
`box_integral_gate`). -/
noncomputable def legK (p : Polynomial ℝ) : ℝ := ∫ w in (-1:ℝ)..1, p.eval w

theorem legK_add (p q : Polynomial ℝ) : legK (p + q) = legK p + legK q := by
  unfold legK
  simp_rw [Polynomial.eval_add]
  exact intervalIntegral.integral_add ((Polynomial.continuous p).intervalIntegrable _ _)
    ((Polynomial.continuous q).intervalIntegrable _ _)

theorem legK_smul (c : ℝ) (p : Polynomial ℝ) : legK (c • p) = c * legK p := by
  unfold legK
  simp_rw [Polynomial.eval_smul, smul_eq_mul]
  exact intervalIntegral.integral_const_mul c _

theorem legK_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    legK (∑ i ∈ s, f i) = ∑ i ∈ s, legK (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [legK]
  | cons x s hx ih => rw [Finset.sum_cons, legK_add, ih, Finset.sum_cons]

/-- The Fundamental Theorem of Calculus for `legK`, via `Polynomial.hasDerivAt`. -/
theorem legK_deriv (q : Polynomial ℝ) : legK (derivative q) = q.eval 1 - q.eval (-1) := by
  unfold legK
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => Polynomial.hasDerivAt q w) ((Polynomial.continuous _).intervalIntegrable _ _)

/-- Integration by parts for `legK`, from `legK_deriv` applied to `derivative (p * q)`. -/
theorem legK_ibp (p q : Polynomial ℝ) :
    legK (derivative p * q) = (p * q).eval 1 - (p * q).eval (-1) - legK (p * derivative q) := by
  have h := legK_deriv (p * q)
  rw [derivative_mul, legK_add, Polynomial.eval_mul, Polynomial.eval_mul] at h
  rw [Polynomial.eval_mul, Polynomial.eval_mul]
  linarith

/-- `legK (X^n) = ∫_{-1}^{1} w^n`, in closed form. -/
theorem legK_pow (n : ℕ) : legK ((X:Polynomial ℝ)^n) = if Even n then 2/((n:ℝ)+1) else 0 := by
  unfold legK
  simp_rw [Polynomial.eval_pow, Polynomial.eval_X]
  rw [integral_pow]
  split
  · rename_i he
    have hodd : Odd (n+1) := by rcases he with ⟨r, hr⟩; exact ⟨r, by omega⟩
    rw [hodd.neg_one_pow, one_pow]; ring
  · rename_i ho
    rw [Nat.not_even_iff_odd] at ho
    have heven : Even (n+1) := by rcases ho with ⟨r, hr⟩; exact ⟨r+1, by omega⟩
    rw [heven.neg_one_pow, one_pow]; simp

/-- `legW n = (X² - 1)^n`, the Rodrigues polynomial. -/
noncomputable def legW (n : ℕ) : Polynomial ℝ := (X ^ 2 - 1) ^ n

theorem legW_eval_zero (n : ℕ) (hn : 1 ≤ n) : (legW n).eval 1 = 0 ∧ (legW n).eval (-1) = 0 := by
  unfold legW
  constructor <;> simp [zero_pow (show n ≠ 0 by omega)]

/-- Boundary vanishing: every derivative of order `< n` of `legW n` vanishes at `±1`, via
`legW n = (X - 1)^n * (X + 1)^n` and the Leibniz rule `iterate_derivative_mul`. -/
theorem legW_eval_vanish (n m : ℕ) (hm : m < n) :
    (derivative^[m] (legW n)).eval 1 = 0 ∧ (derivative^[m] (legW n)).eval (-1) = 0 := by
  unfold legW
  have hfact : (X^2 - 1 : Polynomial ℝ)^n = (X - C 1)^n * (X + C 1)^n := by
    rw [← mul_pow, C_1]; ring_nf
  rw [hfact, iterate_derivative_mul]
  constructor
  · rw [Polynomial.eval_finset_sum]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Polynomial.eval_smul, iterate_derivative_X_sub_pow, Polynomial.eval_mul,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have : n - (m - t) ≠ 0 := by omega
    rw [show (1:ℝ) - 1 = 0 by ring, zero_pow this]; simp
  · rw [Polynomial.eval_finset_sum]
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Polynomial.eval_smul, iterate_derivative_X_add_pow, Polynomial.eval_mul,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    have : n - t ≠ 0 := by omega
    rw [show (-1:ℝ) + 1 = 0 by ring, zero_pow this]; simp

theorem legW_deriv (n : ℕ) (hn : 1 ≤ n) :
    derivative (legW n) = (C (2 * (n:ℝ))) * ((X:Polynomial ℝ) * legW (n-1)) := by
  unfold legW
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [derivative_pow]
  have hd : derivative ((X:Polynomial ℝ)^2 - 1) = C 2 * X := by
    rw [derivative_sub, derivative_X_pow, derivative_one]; norm_num
  rw [hd, show (2 * ((n'.succ:ℕ):ℝ)) = ((n'.succ:ℕ):ℝ) * 2 by ring, C_mul]
  simp only [Nat.succ_sub_one]
  ring

theorem legW_sq_mul (n : ℕ) (hn : 1 ≤ n) :
    (X:Polynomial ℝ)^2 * legW (n-1) = legW n + legW (n-1) := by
  unfold legW
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]; ring

/-- The classical Wallis-type reduction `∫(1-x²)^n = 2n/(2n+1) · ∫(1-x²)^(n-1)`, derived from
`legK_ibp` applied to `(legW n, X)` rather than from the alternating-binomial identity. -/
theorem legK_legW_recursion (n : ℕ) (hn : 1 ≤ n) :
    legK (legW n) = -(2*(n:ℝ))/(2*(n:ℝ)+1) * legK (legW (n-1)) := by
  have key := legK_ibp (legW n) (X:Polynomial ℝ)
  rw [derivative_X, mul_one] at key
  have hbd := legW_eval_zero n hn
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hbd.1, hbd.2] at key
  simp only [Polynomial.eval_X] at key
  rw [mul_comm (derivative (legW n)) ((X:Polynomial ℝ))] at key
  rw [legW_deriv n hn] at key
  rw [show (X:Polynomial ℝ) * (C (2*(n:ℝ)) * (X * legW (n-1))) =
      C (2*(n:ℝ)) * (X^2 * legW (n-1)) by ring] at key
  rw [legW_sq_mul n hn] at key
  rw [show (C (2*(n:ℝ)) : Polynomial ℝ) * (legW n + legW (n-1)) =
      (2*(n:ℝ)) • (legW n + legW (n-1)) by rw [smul_eq_C_mul]] at key
  rw [legK_smul, legK_add] at key
  have hden : (2*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp
  linarith

theorem legK_legW_closed (n : ℕ) :
    legK (legW n) = (-1:ℝ)^n * 2^(2*n+1) * ((n)! : ℝ)^2 / ((2*n+1)! : ℝ) := by
  induction n with
  | zero =>
    have : legW 0 = (X:Polynomial ℝ)^0 := by unfold legW; ring
    rw [this, legK_pow]; norm_num
  | succ n ih =>
    rw [legK_legW_recursion (n+1) (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [ih]
    have h1 : ((n+1)! : ℝ) = (n+1) * (n)! := by rw [Nat.factorial_succ]; push_cast; ring
    have h2 : ((2*(n+1)+1)! : ℝ) = (2*(n+1)+1) * (2*(n+1)) * (2*n+1)! := by
      have e1 : 2*(n+1)+1 = (2*n+1) + 1 + 1 := by ring
      rw [e1, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [h1, h2]
    have hd1 : ((2*(n:ℝ)+1)+1) ≠ 0 := by positivity
    have hd2 : ((2*n+1)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The integration-by-parts recursion that will vanish `legA` off the diagonal: bringing one
power of `X` in from an `X^m` factor costs a derivative order on `legW n` and a factor `-m`. -/
theorem legR_recursion (n t m : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    legK ((X:Polynomial ℝ)^m * derivative^[t] (legW n)) =
      -(m:ℝ) * legK ((X:Polynomial ℝ)^(m-1) * derivative^[t-1] (legW n)) := by
  have hderiv : derivative (derivative^[t-1] (legW n)) = derivative^[t] (legW n) := by
    have ht' : t = (t-1)+1 := by omega
    rw [ht', Function.iterate_succ_apply']; simp
  have key := legK_ibp (derivative^[t-1] (legW n)) (X^m)
  rw [hderiv, derivative_X_pow] at key
  have hvanish := legW_eval_vanish n (t-1) (by omega)
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hvanish.1, hvanish.2] at key
  rw [mul_comm ((X:Polynomial ℝ)^m) (derivative^[t] (legW n)), key]
  simp only [zero_mul, zero_sub]
  rw [show (derivative^[t-1] (legW n)) * (C (m:ℝ) * X^(m-1)) =
      C (m:ℝ) * (X^(m-1) * derivative^[t-1] (legW n)) by ring]
  rw [show (C (m:ℝ) : Polynomial ℝ) * (X^(m-1) * derivative^[t-1] (legW n)) =
      (m:ℝ) • (X^(m-1) * derivative^[t-1] (legW n)) by rw [smul_eq_C_mul]]
  rw [legK_smul]
  ring

theorem legR_vanish (n : ℕ) :
    ∀ m t, m < t → t ≤ n → legK ((X:Polynomial ℝ)^m * derivative^[t] (legW n)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro t ht htn
    rw [legR_recursion n t 0 (by omega) htn]; ring
  | succ m ih =>
    intro t ht htn
    rw [legR_recursion n t (m+1) (by omega) htn]
    simp only [Nat.add_sub_cancel]
    rw [ih (t-1) (by omega) (by omega)]; ring

theorem legR_diag_step (n : ℕ) : ∀ s, s ≤ n →
    legK ((X:Polynomial ℝ)^s * derivative^[s] (legW n)) = (-1:ℝ)^s * (s)! * legK (legW n) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [legR_recursion n (s+1) (s+1) (by omega) hs]
    simp only [Nat.add_sub_cancel]
    rw [ih (by omega), Nat.factorial_succ]
    push_cast; ring

/-- `legW n`, expanded as a sum of even monomials by the binomial theorem — the same
computation as `ShiftedLegendre.lean`'s `factorial_mul_shiftedLegendre_eq`, redone for
`(X²-1)^n` (unshifted) so its coefficients land on `legEvenCoeff` with no further change of
variables. -/
theorem legW_eq (n : ℕ) :
    legW n = ∑ m ∈ range (n + 1),
      ((-1:ℝ) ^ (m + n) * (n.choose m : ℝ)) • (X:Polynomial ℝ) ^ (2 * m) := by
  unfold legW
  rw [sub_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← pow_mul, smul_eq_C_mul, one_pow, mul_one, C_mul, C_pow, C_neg, C_1, ← C_eq_natCast]
  ring

theorem legW_coeff_odd (n N : ℕ) (hN : ¬ Even N) : (legW n).coeff N = 0 := by
  rw [legW_eq, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro m' _
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
  · simp
  · intro he; apply hN; rw [he]; exact ⟨m', by ring⟩

theorem legW_coeff_even_big (n j : ℕ) (hj : n < j) : (legW n).coeff (2*j) = 0 := by
  rw [legW_eq, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro m' hm'
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
  · simp
  · intro he; rw [Finset.mem_range] at hm'; omega

theorem legW_coeff_even_small (n j : ℕ) (hj : j ≤ n) :
    (legW n).coeff (2*j) = (-1:ℝ)^(j+n) * (n.choose j : ℝ) := by
  rw [legW_eq, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_pos rfl]; simp
  · intro m' hm' hne
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
    · simp
    · intro he; apply hne; omega
  · intro hnotmem; exfalso; apply hnotmem; rw [Finset.mem_range]; omega

/-- `legE i`, the polynomial with `legEvenCoeff` as its even coefficients — the Rodrigues
target of `legW_rodrigues` below. Coefficient-equal to `legLp 1 i`. -/
noncomputable def legE (i : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (i + 1), legEvenCoeff i j • (X:Polynomial ℝ) ^ (2*j)

theorem legE_coeff_odd (i N : ℕ) (hN : ¬ Even N) : (legE i).coeff N = 0 := by
  rw [legE, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
  · simp
  · intro he; apply hN; rw [he]; exact ⟨j, by ring⟩

theorem legE_coeff_even_big (i j : ℕ) (hj : i < j) : (legE i).coeff (2*j) = 0 := by
  rw [legE, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j' hj'
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
  · simp
  · intro he; rw [Finset.mem_range] at hj'; omega

theorem legE_coeff_even_small (i j : ℕ) (hj : j ≤ i) :
    (legE i).coeff (2*j) = legEvenCoeff i j := by
  rw [legE, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_pos rfl]; simp
  · intro j' hj' hne
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg]
    · simp
    · intro he; apply hne; omega
  · intro hnotmem; exfalso; apply hnotmem; rw [Finset.mem_range]; omega

/-- **Rodrigues' formula** for the even-Legendre family: the `2i`-th derivative of `(X²-1)^2i`
is `2^(2i)(2i)! • legE i`. Proved by matching coefficients on both sides (`Polynomial.ext`),
via `coeff_iterate_derivative` on the left and the binomial expansion `legW_eq` on the right;
`Nat.choose_symm` supplies the reflection `C(2i, i+j) = C(2i, i-j)`. -/
theorem legW_rodrigues (i : ℕ) :
    derivative^[2*i] (legW (2*i)) = ((2:ℝ)^(2*i) * (2*i)!) • legE i := by
  apply Polynomial.ext
  intro m
  rw [coeff_iterate_derivative, Polynomial.coeff_smul]
  by_cases hm : Even m
  · obtain ⟨r, hr⟩ := hm
    have hr2 : m = 2 * r := by omega
    subst hr2
    by_cases hri : r ≤ i
    · rw [legE_coeff_even_small i r hri, show 2*r + 2*i = 2*(r+i) by ring,
        legW_coeff_even_small (2*i) (r+i) (by omega), Nat.descFactorial_eq_factorial_mul_choose]
      unfold legEvenCoeff
      have hch1 : (2*(r+i)).choose (2*i) = (2*i+2*r).choose (2*i) := by congr 1; ring
      have hch2 : ((2*i).choose (r+i) : ℝ) = ((2*i).choose (i-r) : ℝ) := by
        norm_cast
        rw [show (i - r) = (2*i) - (r+i) by omega]
        exact (Nat.choose_symm (by omega)).symm
      have hsign : ((-1:ℝ)) ^ (r + i + 2 * i) = (-1:ℝ) ^ (i - r) := by
        have heq : r + i + 2*i = (i - r) + 2*(r+i) := by omega
        rw [heq, pow_add, pow_mul]; norm_num
      rw [hch1, hch2, nsmul_eq_mul, smul_eq_mul, hsign]
      have h2 : (2:ℝ)^(2*i) ≠ 0 := by positivity
      push_cast
      field_simp
    · push_neg at hri
      rw [legE_coeff_even_big i r hri, show 2*r + 2*i = 2*(r+i) by ring,
        legW_coeff_even_big (2*i) (r+i) (by omega)]
      simp
  · rw [legE_coeff_odd i m hm]
    rw [legW_coeff_odd (2*i) (m+2*i) (by
      intro he; apply hm
      obtain ⟨s, hs⟩ := he
      exact ⟨s - i, by omega⟩)]
    simp

/-- `A(i,l)` from the header's `## The map` §4–§5: `legK` of `X^{2l}` against `legE i`. -/
noncomputable def legA (i l : ℕ) : ℝ := legK ((X:Polynomial ℝ)^(2*l) * legE i)

theorem legA_eq_sum (i l : ℕ) :
    legA i l = ∑ j ∈ range (i+1), legEvenCoeff i j * (2/(2*((j:ℝ)+l)+1)) := by
  unfold legA legE
  rw [Finset.mul_sum, legK_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (X:Polynomial ℝ)^(2*l) * (legEvenCoeff i j • X^(2*j)) =
      legEvenCoeff i j • (X^(2*l) * X^(2*j)) by rw [smul_eq_C_mul, smul_eq_C_mul]; ring]
  rw [legK_smul, ← pow_add, show 2*l + 2*j = 2*(j+l) by ring, legK_pow, if_pos ⟨j+l, by ring⟩]
  push_cast
  ring

theorem legE_scalar (i : ℕ) :
    legE i = ((2:ℝ)^(2*i) * (2*i)!)⁻¹ • derivative^[2*i] (legW (2*i)) := by
  rw [legW_rodrigues, smul_smul, inv_mul_cancel₀ (by positivity)]
  simp

/-- The `l < i` vanishing of `legA`, via Rodrigues + `legR_vanish`. -/
theorem legA_vanish (i l : ℕ) (hl : l < i) : legA i l = 0 := by
  unfold legA
  rw [legE_scalar,
    show (X:Polynomial ℝ)^(2*l) * (((2:ℝ)^(2*i) * (2*i)!)⁻¹ • derivative^[2*i] (legW (2*i))) =
      ((2:ℝ)^(2*i) * (2*i)!)⁻¹ • ((X:Polynomial ℝ)^(2*l) * derivative^[2*i] (legW (2*i))) by
        rw [smul_eq_C_mul, smul_eq_C_mul]; ring,
    legK_smul, legR_vanish (2*i) (2*l) (2*i) (by omega) le_rfl]
  ring

/-- The diagonal closed form of `legA`, via Rodrigues + `legR_diag_step` +
`legK_legW_closed`. -/
theorem legA_diag (i : ℕ) : legA i i = ((2:ℝ)^(2*i+1) * ((2*i)!:ℝ)^2) / ((4*i+1)! : ℝ) := by
  unfold legA
  rw [legE_scalar,
    show (X:Polynomial ℝ)^(2*i) * (((2:ℝ)^(2*i) * (2*i)!)⁻¹ • derivative^[2*i] (legW (2*i))) =
      ((2:ℝ)^(2*i) * (2*i)!)⁻¹ • ((X:Polynomial ℝ)^(2*i) * derivative^[2*i] (legW (2*i))) by
        rw [smul_eq_C_mul, smul_eq_C_mul]; ring,
    legK_smul, legR_diag_step (2*i) (2*i) le_rfl, legK_legW_closed (2*i)]
  have hsign : ((-1:ℝ))^(2*i) = 1 := Even.neg_one_pow ⟨i, by ring⟩
  rw [hsign, show (2*(2*i)+1) = 4*i+1 by ring]
  have hne1 : ((2:ℝ)^(2*i) * (2*i)!) ≠ 0 := by positivity
  have hne2 : ((4*i+1)! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The double sum of `legEvenCoeff_orthogonality`, rewritten via `legA`: swap the order of
summation (`Finset.sum_comm`), unwind `legA` back through `legA_eq_sum`. -/
theorem legS_eq (i k : ℕ) :
    (∑ j ∈ range (i+1), ∑ l ∈ range (k+1),
      legEvenCoeff i j * legEvenCoeff k l / (2*((j:ℝ)+l)+1))
    = ∑ l ∈ range (k+1), legEvenCoeff k l * (legA i l / 2) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [legA_eq_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The `i ↔ k` symmetry of the double sum, needed when `i < k` (`legS_eq`/`legA_vanish` are
built from `legE i`, so they only directly vanish the sum for `k < i`). -/
theorem legS_symm (i k : ℕ) :
    (∑ j ∈ range (i+1), ∑ l ∈ range (k+1), legEvenCoeff i j*legEvenCoeff k l/(2*((j:ℝ)+l)+1))
    = ∑ j ∈ range (k+1), ∑ l ∈ range (i+1), legEvenCoeff k j*legEvenCoeff i l/(2*((j:ℝ)+l)+1) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (legEvenCoeff i j) (legEvenCoeff k l), add_comm (j:ℝ) (l:ℝ)]

/-! ## §6 The rational orthogonality identity — THE ONLY GAP

    Σ_{j ≤ i} Σ_{l ≤ k} c_{i,j} c_{k,l} / (2(j+l)+1) = [i = k] / (4i+1).

Equivalently `∫_{-1}^{1} P_{2i}(s) P_{2k}(s) ds = δ_{ik} · 2/(4i+1)` after the term-by-term
integration `∫_{-1}^{1} s^{2j+2l} ds = 2/(2(j+l)+1)` has already been done — i.e. this is
Legendre orthogonality with all the analysis stripped out.  No Legendre orthogonality
statement exists in Mathlib, in the SpherePacking corpus, or in our own trees (see the
shown search in the header), so it has to be proved here.

Verified exactly in ℚ for all `1035` pairs `i, k < 45` (the range `BandKernel` needs) by
`sage/299_legendre_block_margin.sage`: `rational_orthogonality_max_abs_dev = 0`.

**Stuck goal, verbatim** — `trace_state` after `unfold legEvenCoeff`, copied from the
compiler output:

    i k : ℕ
    ⊢ ∑ j ∈ range (i + 1),
          ∑ l ∈ range (k + 1),
            (-1) ^ (i - j) * (2 ^ (2 * i))⁻¹ * ↑((2 * i).choose (i - j)) * ↑((2 * i + 2 * j).choose (2 * i)) *
                ((-1) ^ (k - l) * (2 ^ (2 * k))⁻¹ * ↑((2 * k).choose (k - l)) * ↑((2 * k + 2 * l).choose (2 * k))) /
              (2 * (↑j + ↑l) + 1) =
        if i = k then 1 / (4 * ↑i + 1) else 0

The standard proof is Rodrigues' formula plus `2i` (or `2k`) integrations by parts, which
in this stripped form becomes a hypergeometric summation: for `i < k`, the inner `j`-sum
`Σ_j c_{i,j}/(2(j+l)+1)` is `(1/2)∫_{-1}^{1} s^{2l} P_{2i}(s) ds = 0` whenever `2l < 2i`,
and the surviving terms cancel against the `c_{k,l}` weights.  A Lean proof would most
economically go through a `Polynomial ℝ`-level Rodrigues identity
(cf. `Polynomial.factorial_mul_shiftedLegendre_eq`, the one Mathlib fact of this shape,
which is stated for the `[0,1]`-shifted family and would need transporting to `[-1,1]`).

**PROVED 2026-09-14** — not via the transported Mathlib fact (the change of variables from
`[0,1]` to `[-1,1]` would still need re-matching binomial coefficients against
`legEvenCoeff`), but via a same-shape Rodrigues identity redone directly for `(X²-1)^n`
(§5b's `legW_rodrigues`), composed with the integration-by-parts recursion `legR_vanish` /
`legR_diag_step` and the Wallis-type reduction `legK_legW_closed`. Pure trio; no `sorry`, no
`axiom`, no `decide`. -/
theorem legEvenCoeff_orthogonality (i k : ℕ) :
    (∑ j ∈ range (i + 1), ∑ l ∈ range (k + 1),
      legEvenCoeff i j * legEvenCoeff k l / (2 * ((j : ℝ) + l) + 1))
      = if i = k then 1 / (4 * (i : ℝ) + 1) else 0 := by
  rcases lt_trichotomy i k with hik | hik | hik
  · rw [legS_symm, legS_eq, if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_range] at hl
    rw [legA_vanish k l (by omega)]
    ring
  · subst hik
    rw [legS_eq, if_pos rfl]
    rw [Finset.sum_eq_single i]
    · rw [legA_diag]
      unfold legEvenCoeff
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [show 2*i+2*i = 4*i by ring]
      have key : (Nat.choose (4*i) (2*i) : ℝ) * ((2*i)! : ℝ) * ((2*i)! : ℝ) = ((4*i)! : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show 2*i ≤ 4*i by omega)
        have heq : 4*i - 2*i = 2*i := by omega
        rw [heq] at h
        exact_mod_cast h
      have hfact : ((4*i+1)! : ℝ) = (4*(i:ℝ)+1) * (4*i)! := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfact]
      have hne1 : ((2:ℝ)^(2*i)) ≠ 0 := by positivity
      have hne2 : ((2*i)! : ℝ) ≠ 0 := by positivity
      have hne3 : ((4*i)! : ℝ) ≠ 0 := by positivity
      have hne4 : (4*(i:ℝ)+1) ≠ 0 := by positivity
      field_simp
      linear_combination (2:ℝ)^(2*i)*2*key
    · intro l hl hne
      rw [legA_vanish i l (by rw [Finset.mem_range] at hl; omega)]
      ring
    · intro hnotmem
      exfalso; apply hnotmem; rw [Finset.mem_range]; omega
  · rw [legS_eq, if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_range] at hl
    rw [legA_vanish i l (by omega)]
    ring

/-! ## §7 The diagonal Gram — `cond(Ĝ) = 4J − 3 = 177` at `J = 45`, against `1.24e+103` -/

/-- **`⟪L_i, L_k⟫ = δ_{ik} · 2a/(4i+1)`.** -/
theorem inner_legLp_diag (ha : 0 < a) (i k : ℕ) :
    ⟪legLp a i, legLp a k⟫ = if i = k then 2 * a / (4 * (i : ℝ) + 1) else 0 := by
  rw [inner_legLp ha, legEvenCoeff_orthogonality]
  split
  · ring
  · ring

theorem inner_legLp_self_pos (ha : 0 < a) (i : ℕ) : 0 < ⟪legLp a i, legLp a i⟫ := by
  rw [inner_legLp_diag ha, if_pos rfl]
  have hd : (0 : ℝ) < 4 * (i : ℝ) + 1 := by positivity
  exact div_pos (by linarith) hd

/-! ## §8 The Legendre family spans `polySpace a J` -/

theorem legLp_mem_polySpace {J : ℕ} (i : ℕ) (hi : i < J) : legLp a i ∈ polySpace a J :=
  Submodule.sum_mem _ fun _j hj =>
    Submodule.smul_mem _ _
      (monoLp_mem a (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hi))

/-- Orthogonality with positive diagonal gives linear independence. -/
theorem legLp_linearIndependent (ha : 0 < a) (J : ℕ) :
    LinearIndependent ℝ (fun i : Fin J => legLp a (i : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg k hk
  have h0 : (∑ i ∈ s, g i * ⟪legLp a (i : ℕ), legLp a (k : ℕ)⟫) = 0 := by
    have hz : ⟪∑ i ∈ s, g i • legLp a (i : ℕ), legLp a (k : ℕ)⟫ = (0 : ℝ) := by
      rw [hg, inner_zero_left]
    rw [sum_inner] at hz
    simpa only [real_inner_smul_left] using hz
  rw [Finset.sum_eq_single k] at h0
  · rw [inner_legLp_diag ha, if_pos rfl] at h0
    have hd : (0 : ℝ) < 4 * ((k : ℕ) : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) < 2 * a / (4 * ((k : ℕ) : ℝ) + 1) := div_pos (by linarith) hd
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  · intro i _ hik
    rw [inner_legLp_diag ha, if_neg (fun h => hik (Fin.val_injective h)), mul_zero]
  · intro hns
    exact absurd hk hns

/-- **The two families span the same space.** `span(L) ≤ polySpace` is immediate; equality
is by dimension: `L` is linearly independent so its span has rank exactly `J`, while
`polySpace a J` is spanned by `J` monomials so its rank is at most `J`. -/
theorem polySpace_le_span_legLp (ha : 0 < a) (J : ℕ) :
    polySpace a J ≤ Submodule.span ℝ (Set.range fun i : Fin J => legLp a (i : ℕ)) := by
  have hle : Submodule.span ℝ (Set.range fun i : Fin J => legLp a (i : ℕ)) ≤ polySpace a J := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact legLp_mem_polySpace (i : ℕ) i.isLt
  have h1 : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i : Fin J => legLp a (i : ℕ))) = J := by
    rw [finrank_span_eq_card (legLp_linearIndependent ha J), Fintype.card_fin]
  have h2 : Module.finrank ℝ (polySpace a J) ≤ J := by
    have h := finrank_range_le_card (R := ℝ) (fun k : Fin J => monoLp a (k : ℕ))
    rw [Set.finrank, Fintype.card_fin] at h
    exact h
  exact le_of_eq (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-! ## §9 The Legendre-basis `hM`, and that it implies the monomial `hM` -/

/-- The Legendre Gram contracts to a single sum — this is the whole point of the basis. -/
theorem legendre_gram_sum (ha : 0 < a) {J : ℕ} (d : Fin J → ℝ) :
    (∑ i : Fin J, ∑ l : Fin J, d i * d l * ⟪legLp a (i : ℕ), legLp a (l : ℕ)⟫)
      = ∑ i : Fin J, d i ^ 2 * (2 * a / (4 * ((i : ℕ) : ℝ) + 1)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [inner_legLp_diag ha, if_pos rfl]; ring
  · intro l _ hli
    rw [inner_legLp_diag ha, if_neg (fun h => hli (Fin.val_injective h).symm), mul_zero]
  · intro hns
    exact absurd (Finset.mem_univ i) hns

/-- **THE STATEMENT.** The even-Legendre companion of `MatrixBlock.block_of_matrix`: the
`J × J` matrix inequality in the Legendre family — with the Gram side collapsed to the
DIAGONAL `Σ_i d_i² · 2a/(4i+1)` — implies the monomial `hM` that
`BandKernel.stability_band_299` takes as a hypothesis.

At `(x, T, J) = (299/100, 45, 45)` and `lam = 2437/10¹¹` the hypothesis `hML` is the
matrix `M̂ − lam·Ĝ ⪰ 0` whose smallest eigenvalue is `1.892e−10`; the monomial conclusion
is the same pencil with smallest eigenvalue `8.796e−104`. -/
theorem hM_of_legendre {J : ℕ} {lam : ℝ} (ha : 0 < a)
    (hML : ∀ d : Fin J → ℝ,
      lam * (∑ i : Fin J, d i ^ 2 * (2 * a / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J, ∑ l : Fin J,
            d i * d l * crossForm x T a (legLp a (i : ℕ)) (legLp a (l : ℕ))) :
    ∀ c : Fin J → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram a J j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x T a J j k := by
  refine hM_mono_of_block (block_of_matrix_family _ (polySpace_le_span_legLp ha J) ?_)
  intro d
  calc lam * (∑ i : Fin J, ∑ l : Fin J,
        d i * d l * ⟪legLp a (i : ℕ), legLp a (l : ℕ)⟫)
      = lam * (∑ i : Fin J, d i ^ 2 * (2 * a / (4 * ((i : ℕ) : ℝ) + 1))) := by
        rw [legendre_gram_sum ha]
    _ ≤ _ := hML d

/-! ## §10 Composition: stability on `(1, x]` from the Legendre pencil -/

/-- **Stability on `(1, x]` from the even-Legendre matrix pencil.** Same shape as
`MatrixBlock.stability_band_of_matrix`, with `hM` replaced by the Legendre-basis
inequality (diagonal Gram, condition number `4J − 3`). -/
theorem stability_band_of_legendre {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hML : ∀ d : Fin J → ℝ,
      lam * (∑ i : Fin J, d i ^ 2 * (2 * halfWidth x / (4 * ((i : ℕ) : ℝ) + 1)))
        ≤ ∑ i : Fin J, ∑ l : Fin J, d i * d l * crossForm x T (halfWidth x)
            (legLp (halfWidth x) (i : ℕ)) (legLp (halfWidth x) (l : ℕ)))
    (hδ : tailLoss (halfWidth x) x T J ≤ StabilityBand.farFloor x T)
    (hS : crossConst (halfWidth x) x T J ^ 2
      ≤ lam * (StabilityBand.farFloor x T - tailLoss (halfWidth x) x T J)) :
    ∀ y : ℝ, 1 < y → y ≤ x → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g := by
  have ha : 0 < halfWidth x := by
    unfold halfWidth
    exact div_pos (Real.log_pos hx) (by norm_num)
  exact stability_band_of_matrix hx hT J hlam hJ hJh (hM_of_legendre ha hML) hδ hS

end RHClose.LegendreBlock
