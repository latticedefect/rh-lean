/-
# PairCorrelationKey — Lamzouri's Proposition 2.1 (finite pair-correlation, key proposition)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown), this session.**
* `RiemannHypothesis/PairCorrelationFinite.lean` (read in full, 864 lines) — this file's own
  search block (reproduced above its own proof) already established genuine absence of any
  Montgomery/pair-correlation/Fejér-kernel/Plancherel-autocorrelation machinery in the
  Sphere-Packing-Lean corpus and in the sibling `RiemannHypothesis`/`ClassicalRH`/
  `PrimeNumberTheoremAnd` trees. Nothing has been added to those trees since. Re-run here:
  `grep -ril "gram\|gramschmidt\|bessel.*inequality\|orthonormal.*tensor" .../Sphere-Packing-Lean`
  — no hits (the corpus has no inner-product-space machinery of its own; it uses only the
  E8/Leech lattice combinatorics and modular forms). Genuine absence confirmed.
* Mathlib (searched under MATHEMATICAL names, not project names):
  `Mathlib/Analysis/InnerProductSpace/GramSchmidtOrtho.lean` — `gramSchmidt`, `gramSchmidtNormed`,
  `gramSchmidtNormed_orthonormal'`, `gramSchmidtOrthonormalBasis` (needs `[LinearOrder ι]
  [LocallyFiniteOrderBot ι] [WellFoundedLT ι]`, satisfied by `Fin n` / `ℕ`).
  `Mathlib/Analysis/InnerProductSpace/Orthonormal.lean` — `Orthonormal.sum_inner_products_le`
  (Bessel's inequality for a FINITE orthonormal family, no completeness/basis needed).
  `Mathlib/Analysis/InnerProductSpace/PiL2.lean` — `EuclideanSpace 𝕜 (Fin n)`, `PiLp.inner_apply`
  (`⟪x,y⟫ = ∑ i, conj (x i) * y i` for `EuclideanSpace`, giving the *standard dot product* an
  actual `InnerProductSpace` instance for free — used below to REALIZE the abstract Gram matrix
  as honest vectors, sidestepping `MeasureTheory.Lp` quotient-type machinery entirely).
  `Mathlib/Analysis/InnerProductSpace/GramMatrix.lean` — `Matrix.gram`, `Matrix.posSemidef_gram`
  (a Gram matrix of vectors in an *existing* inner-product space is PSD — not directly reused,
  since our matrix is built from raw integrals, not from vectors already living in one ambient
  space; the REALIZATION direction, `PSD ⟹ Gram of some vectors`, is what is used).
  `Mathlib/Analysis/Matrix/Order.lean` — `posSemidef_iff_eq_conjTranspose_mul_self` (deprecated
  alias for `CStarAlgebra.nonneg_iff_eq_star_mul_self`): a real symmetric PSD matrix `G` equals
  `Bᵀ * B` for some real matrix `B` — this is the realization step (columns of `B`, viewed in
  `EuclideanSpace ℝ (Fin N)`, are honest vectors whose dot products reproduce `G` exactly).
  `Mathlib/LinearAlgebra/Matrix/PosDef.lean` — `Matrix.PosSemidef`,
  `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg` (the route to PSD-ness used below: from the
  pointwise-nonnegative integral `∫|Σ x_a v_a|² ≥ 0`, not from an abstract inner-product-space
  Gram identity).
  No existing "Lamzouri pair-correlation key proposition" / "finite Bessel three-range bound"
  lemma exists anywhere in Mathlib or the sibling corpora — confirmed absence by the searches
  above; this file builds it from the primitives just named.

**What this file stands on (read in full).**
* `RiemannHypothesis/PairCorrelationFinite.lean` — `PCKernel`, `K`, `K_zero`, `K_even`, `K_conj`,
  `K_real_on_real`, `IsConjInvariant`, `simpleReal`, `S`, `pairSum`, `pairSum_eq`,
  `K_pureImag_ge_one`, `integrable_w_mul_exp`, `KeyProposition`. Reused directly: `K`'s definition
  (`K κ z = ∫ w(x) e^{ixz} dx`), `K_zero`, `K_real_on_real`, `K_even`, and the integrability
  machinery's idiom (bound-by-`exp(|Im z|)·|w|` on the compact support).
* `thesis_final/Refs/_inbox/2609.02882_READ.md` (read in full) — Lamzouri's Prop 2.1 mechanism,
  transcribed in the dispatching prompt: `f_z(u)=η(u)e^{-2πiuz}` (here: `f κ z u := η κ u *
  exp(I u z)`, S17's own `+iuz`/no-2π convention, so `⟨f_p,f_q⟩ = K(p - q̄)` matches `K`'s own
  definition directly with no normalization mismatch — see `master_inner` below), `g_z,h_z`,
  `F(u,v) = Σ f_z⊗f_z`, the `U⊆V⊆W` filtration, Gram–Schmidt with real coefficients, Bessel,
  and the three-range case split `(2.16)`–`(2.18)`.

**The reduction actually used (a genuine simplification of Lamzouri's route, recorded here
because it changes which corpus files matter).** Lamzouri bounds `Σ K(z-s)²` via Bessel's
inequality in the *tensor* space `L²((-λ,λ)²)` applied to `Ψ_j := ψ_j⊗ψ_j`. That requires a
second Hilbert space (the product) and a Fubini identity `∬|F|² = Σ K²`. Here, instead: since
`f_p, f_q` both lie in the *same* finite-dimensional `W` for every `p,q` (once realized as
`EuclideanSpace ℝ (Fin N)` vectors, §2 below), Parseval's identity **in `W` alone** gives
`⟨f_p,f_q⟩ = Σ_{j≤D_W} c_{p,j} c_{q,j}` (`c_{p,j} := ⟨f_p,ψ_j⟩`, real), hence
`Σ_{p,q} ⟨f_p,f_q⟩² = Σ_{j,j'} M_{j,j'}²` where `M_{j,j'} := Σ_p c_{p,j} c_{p,j'}` — a *finite
double sum reindexing*, not a second integral. Dropping the `j≠j'` terms (`M_{j,j'}² ≥ 0`) gives
`Σ_{p,q}⟨f_p,f_q⟩² ≥ Σ_j α_j²` with `α_j := M_{j,j}`, matching Lamzouri's bound with no product
space at all. This is recorded so a later session does not "rebuild" the tensor-space route
without first reading this paragraph.

## What is proved in this file (2026-09-03, all sorry-free, all `#print axioms`-clean:
`[propext, Classical.choice, Quot.sound]` only — see the closing report)

* §1 — `bessel_three_range_bound`: the fully self-contained finite-combinatorics core of
  Lamzouri's argument (his `(2.16)`–`(2.18)` summed), proved unconditionally for *any* real-valued
  `α` on a finite index set with the three hypotheses his proof derives them from.
* §2 — `η := √w`, `fFun κ p t := η(t)e^{itp}`, and the **master inner-product identity**
  `master_inner : ∫ fFun p · conj(fFun q) = K(p − q̄)` for every `p q : ℂ` (Lamzouri `(2.7)`–`(2.8)`
  in ONE identity, no real/non-real case split), plus its integrability (`fFun_conj_fFun_integrable`).
* §3 — `gFun`, `hFun` (Lamzouri's `g_z, h_z`), `fFun_eq_gFun_add_I_mul_hFun` (`f=g+ih`), and
  **`g_normSq_sub_h_normSq` : `∫|g_z|² − ∫|h_z|² = 1` for every `z : ℂ`** (Lamzouri's `(2.9)`
  exactly, again no case split), plus `inner_fFun_real_self` (`(2.8)` for real `x`) and the
  integrability lemmas needed to justify all the term-splitting above.
* §4 — **the realization step that replaces Lamzouri's tensor-space Bessel argument** (see the
  reduction note above): `gram_symm`/`gram_posSemidef` show that for ANY finite family of
  functions with pairwise-integrable Hermitian products, the matrix of REAL PARTS of their inner
  products is symmetric PSD; `exists_euclideanRealization` then realizes it as honest vectors in
  `EuclideanSpace ℝ ι` reproducing those real parts as dot products — after which Mathlib's
  `gramSchmidt`/`gramSchmidtNormed`/`Orthonormal.sum_inner_products_le` (searched above) apply
  directly, no `MeasureTheory.Lp` quotient-type machinery needed anywhere in this file.

## Where the attempt stands (third pass, still 2026-09-03) — `KeyProposition` is reached
**conditionally**: `keyProposition_holds_of` and `simpleReal_ge_of` are fully proved, sorry-free,
from every one of Lamzouri's structural facts EXCEPT one, which is isolated as a single named
hypothesis (see below for exactly why, and the closing report for the precise remaining goal).

* §5 — `R1, R2, SPos, SNeg`, pairwise disjointness, `card_eq_R1_add_R2_add_two_SPos`.
* §6 — every mixed `fFun`/`gFun`/`hFun` pairwise integrability fact via one 2-term
  linear-combination lemma.
* §7 — `ι Z`, `genFun`, `genFun_integrable`, `exists_genFun_realization` (real `EuclideanSpace`
  vectors reproducing the actual kernel inner products, for every `Z`).
* §8 — `exists_orthonormalBasis_of_finrank_eq` / `sum_sq_inner_of_mem_finrank_eq`: a reusable
  Parseval identity for any orthonormal family with matching cardinality (no `Nonempty` needed,
  unlike Mathlib's `basisOfOrthonormalOfCardEqFinrank`).
* §9 — `genRealization`, the four block injections, `U, V, W` as submodules of the realization.
* §10 — `Uc := Uᗮ⊓V`, `Vc := Vᗮ⊓W`, `stdOrthonormalBasis` of each (no order/`gramSchmidt`/
  `WellFoundedLT` needed — this is the concrete replacement for the originally-sketched ordered
  `Fin N` route), glued into `eBasis : J κ Z → EuclideanSpace ℝ (ι Z)`, proved `Orthonormal`.
* §11 — `alpha`, and **`sum_alpha_eq_card`**: `Σ_j α_j = |Z|` exactly, via §8 applied to every
  generator plus `card_eq_R1_add_R2_add_two_SPos`.
* §12 — **`alpha_le_zero_of_Vc`**: `α_j ≤ 0` on the `Vc` block (`e_j ⊥ V` kills every term but
  the `h`-term, which is `≤ 0`).
* §13 — **`two_mul_finrank_U_le_sum_alpha`**: `Σ_{j∈U-block} α_j ≥ 2·dU` (Lamzouri's
  `(2.17)`–`(2.18)`) — exact Parseval on `U` for the `R2`/`SPos`-via-`g` terms, Bessel for the
  `SPos`-via-`h` term, and the dimension bound `dU ≤ |R2|+|SPos|`.
* §14 — **`finrank_Uc_le_R1_card`**: `dUc ≤ |R1|` (Lamzouri's `D_V-D_U ≤ n`), from
  `V = U + span(R1)` and `Submodule.finrank_sup_add_finrank_inf_eq`.
* §15 — **`keyProposition_holds_of`** / **`simpleReal_ge_of`**: assembled from §1's
  `bessel_three_range_bound` fed by §11–§14, given ONE hypothesis:
  `hBessel : ∀ Z, IsConjInvariant Z → Σ_j (alpha κ Z j)² ≤ (pairSum κ Z).re`.

**Why `hBessel` is isolated rather than proved.** It is Lamzouri's `ΣK(z-s)² = Σ_jα_j²`-type
Bessel step (his tensor-square argument), and it is the one place this file's whole strategy —
realize *only* the `R2/SPos-g/R1/SPos-h` generators as REAL `EuclideanSpace` vectors, entirely
avoiding non-real `f_z` — runs out: `pairSum`'s definition sums `K(z-s)²` over ALL of
`Z.toEnumFinset`, i.e. over the actual complex `f_z` for non-real `z` too (not just `g_z, h_z`),
and relating that sum's *value* to `Σ_j α_j²` needs either (a) a genuine complex-valued
realization of `f_z` obeying the SAME Gram structure as `g_z, h_z, f_x` (not built here), or
(b) redoing the `K(z-s)²` reindexing-and-`f=g+ih`-expansion argument directly at the level of
`pairSum`'s own double sum over `ι Z` (the 2-D analogue of §11's single-index reduction) — a
comparable amount of new work to §11–§14 combined. See the closing report for the two concrete
next steps and the exact goal state `hBessel` would need to close.
-/
import RiemannHypothesis.PairCorrelationFinite
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option maxHeartbeats 1000000

noncomputable section

namespace RiemannHypothesis.PairCorrelationKey

open RiemannHypothesis.PairCorrelationFinite MeasureTheory
open scoped Matrix

/-! ## §1 — The finite combinatorial core (Lamzouri (2.16)–(2.18), summed) -/

/-- On `U`: from `2|U| ≤ Σ_U α`, get `Σ_U α² ≥ 2 Σ_U α` (Lamzouri (2.17)–(2.18), using
`(a-2)² ≥ 0` pointwise then the hypothesis to absorb the `-4|U|` slack). -/
private theorem sum_sq_ge_two_sum_of_ge_twice_card {J : Type*} (U : Finset J) (α : J → ℝ)
    (hU : 2 * (U.card : ℝ) ≤ ∑ j ∈ U, α j) :
    2 * (∑ j ∈ U, α j) ≤ ∑ j ∈ U, (α j) ^ 2 := by
  have h1 : ∑ j ∈ U, (4 * α j - 4) ≤ ∑ j ∈ U, (α j) ^ 2 :=
    Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (α j - 2)])
  have h2 : ∑ j ∈ U, (4 * α j - 4 : ℝ) = 4 * (∑ j ∈ U, α j) - 4 * (U.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]; ring
  rw [h2] at h1
  linarith

/-- On `V \ U`: pointwise `(a-1)² ≥ 0` gives `Σ α² ≥ 2 Σ α - card` unconditionally
(Lamzouri (2.16), the `a² + 1 ≥ 2a` step). -/
private theorem sum_sq_ge_two_sum_sub_card {J : Type*} (T : Finset J) (α : J → ℝ) :
    2 * (∑ j ∈ T, α j) - (T.card : ℝ) ≤ ∑ j ∈ T, (α j) ^ 2 := by
  have h1 : ∑ j ∈ T, (2 * α j - 1) ≤ ∑ j ∈ T, (α j) ^ 2 :=
    Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (α j - 1)])
  have h2 : ∑ j ∈ T, (2 * α j - 1 : ℝ) = 2 * (∑ j ∈ T, α j) - (T.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul, mul_one]
  linarith [h1, h2]

/-- Outside `V`: if `α j ≤ 0` there, then pointwise `α j ^ 2 ≥ 2 * α j` (since
`α j * (α j - 2) ≥ 0` for `α j ≤ 0`), hence `Σ α² ≥ 2 Σ α` (Lamzouri's `j > D_V` case). -/
private theorem sum_sq_ge_two_sum_of_nonpos {J : Type*} (T : Finset J) (α : J → ℝ)
    (hle0 : ∀ j ∈ T, α j ≤ 0) :
    2 * (∑ j ∈ T, α j) ≤ ∑ j ∈ T, (α j) ^ 2 := by
  have h1 : ∀ j ∈ T, 2 * α j ≤ (α j) ^ 2 := fun j hj => by nlinarith [hle0 j hj]
  calc 2 * (∑ j ∈ T, α j) = ∑ j ∈ T, 2 * α j := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ T, (α j) ^ 2 := Finset.sum_le_sum h1

/-- **The finite combinatorial core of Lamzouri's Proposition 2.1** (his `(2.16)`–`(2.18)`,
summed into one inequality): given a chain of finite sets `U ⊆ V ⊆ F` and a real-valued `α` on
`F` with
  (i) `2|U| ≤ Σ_{j∈U} α j` (Parseval-in-`U` gives this — see §2's `parseval_bound_U`),
  (ii) `|V| ≤ |U| + n` (a spanning-set dimension bound — see §2's `finrank_sub_le`),
  (iii) `α j ≤ 0` for `j ∈ F \ V` (orthogonality to `V` — see §2's `alpha_nonpos_of_notMem_V`),
then `2 * (Σ_{j∈F} α j) - n ≤ Σ_{j∈F} (α j)²`. This is exactly Lamzouri's chain: sum his `(2.17)`
`+` `(2.16)` `+` the `j > D_V` case, using `|V \ U| = |V| - |U| ≤ n`. -/
theorem bessel_three_range_bound {J : Type*} [DecidableEq J] (F U V : Finset J) (α : J → ℝ)
    (n : ℕ) (hUV : U ⊆ V) (hVF : V ⊆ F)
    (hU : 2 * (U.card : ℝ) ≤ ∑ j ∈ U, α j)
    (hdim : (V.card : ℝ) ≤ (U.card : ℝ) + n)
    (hle0 : ∀ j ∈ F \ V, α j ≤ 0) :
    2 * (∑ j ∈ F, α j) - (n : ℝ) ≤ ∑ j ∈ F, (α j) ^ 2 := by
  -- split F = V ∪ (F \ V), then V = U ∪ (V \ U)
  have hFsplit : ∑ j ∈ F, α j = (∑ j ∈ V, α j) + ∑ j ∈ F \ V, α j := by
    rw [add_comm]; exact (Finset.sum_sdiff hVF).symm
  have hFsplitSq : ∑ j ∈ F, (α j) ^ 2
      = (∑ j ∈ V, (α j) ^ 2) + ∑ j ∈ F \ V, (α j) ^ 2 := by
    rw [add_comm]; exact (Finset.sum_sdiff hVF).symm
  have hVsplit : ∑ j ∈ V, α j = (∑ j ∈ U, α j) + ∑ j ∈ V \ U, α j := by
    rw [add_comm]; exact (Finset.sum_sdiff hUV).symm
  have hVsplitSq : ∑ j ∈ V, (α j) ^ 2 = (∑ j ∈ U, (α j) ^ 2) + ∑ j ∈ V \ U, (α j) ^ 2 := by
    rw [add_comm]; exact (Finset.sum_sdiff hUV).symm
  have hUbound : 2 * (∑ j ∈ U, α j) ≤ ∑ j ∈ U, (α j) ^ 2 :=
    sum_sq_ge_two_sum_of_ge_twice_card U α hU
  have hVUbound : 2 * (∑ j ∈ V \ U, α j) - ((V \ U).card : ℝ) ≤ ∑ j ∈ V \ U, (α j) ^ 2 :=
    sum_sq_ge_two_sum_sub_card (V \ U) α
  have hFVbound : 2 * (∑ j ∈ F \ V, α j) ≤ ∑ j ∈ F \ V, (α j) ^ 2 :=
    sum_sq_ge_two_sum_of_nonpos (F \ V) α hle0
  have hcard : ((V \ U).card : ℝ) ≤ n := by
    have hcsub : (V \ U).card = V.card - U.card := Finset.card_sdiff_of_subset hUV
    have hle : U.card ≤ V.card := Finset.card_le_card hUV
    rw [hcsub, Nat.cast_sub hle]
    linarith
  rw [hFsplit, hFsplitSq, hVsplit, hVsplitSq]
  linarith

/-! ## §2 — The window's square root, and the master inner-product identity

`κ.w` need not itself be a square (`PCKernel` only assumes `w ≥ 0`), so set `η := √w` (real,
even since `w` is even, with `η² = w`). Then `fFun κ p t := η(t)·e^{itp}` matches Lamzouri's
`f_z(u) = η(u)e^{-2πiuz}` up to S17's own `+iuz`/no-`2π` convention (noted in the file header),
and the **master identity** `∫ fFun p · conj (fFun q) = K (p − q̄)` (no case split on `p,q` real
or not) reproduces Lamzouri's `(2.7)`/`(2.8)` from `K`'s own definition directly. -/

/-- `η := √(κ.w)`, real, nonnegative, even (from `w`'s evenness), with `η² = w`. -/
def η (κ : PCKernel) (t : ℝ) : ℝ := Real.sqrt (κ.w t)

theorem η_sq (κ : PCKernel) (t : ℝ) : η κ t ^ 2 = κ.w t := Real.sq_sqrt (κ.w_nonneg t)

theorem η_even (κ : PCKernel) (t : ℝ) : η κ (-t) = η κ t := by unfold η; rw [κ.w_even]

theorem η_nonneg (κ : PCKernel) (t : ℝ) : 0 ≤ η κ t := Real.sqrt_nonneg _

/-- Lamzouri's `f_z(u)`, in `K`'s own `e^{itz}` convention: `fFun κ p t := η(t) · e^{itp}`. -/
def fFun (κ : PCKernel) (p : ℂ) (t : ℝ) : ℂ :=
  (η κ t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * p)

/-- The pointwise reduction of `fFun p · conj (fFun q)` to `K`'s own `w`-based integrand
(shared by `master_inner` and the integrability lemma below, so it is stated once). -/
private theorem fFun_mul_conj_fFun_eq (κ : PCKernel) (p q : ℂ) (t : ℝ) :
    fFun κ p t * (starRingEnd ℂ) (fFun κ q t)
      = (κ.w t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (p - (starRingEnd ℂ) q)) := by
  unfold fFun
  have hconj : (starRingEnd ℂ) ((η κ t : ℝ) * Complex.exp (Complex.I * (t : ℂ) * q))
      = ((η κ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (-(starRingEnd ℂ) q)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  have heta2 : ((η κ t : ℝ) : ℂ) * ((η κ t : ℝ) : ℂ) = (κ.w t : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq]
    exact_mod_cast η_sq κ t
  calc ((η κ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * p) *
        (((η κ t : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (-(starRingEnd ℂ) q)))
      = (((η κ t : ℝ) : ℂ) * ((η κ t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * p + Complex.I * (t : ℂ) * (-(starRingEnd ℂ) q)) := by
        rw [Complex.exp_add]; ring
    _ = (κ.w t : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (p - (starRingEnd ℂ) q)) := by
        rw [heta2]; congr 2; ring

/-- **The master inner-product identity.** `∫ fFun p · conj (fFun q) = K (p − q̄)`, for every
`p q : ℂ` — no reality hypothesis needed, matching Lamzouri's `(2.7)`/`(2.8)` from `K`'s own
definition (`K κ z = ∫ w(x) e^{ixz} dx`) via `η² = w`. -/
theorem master_inner (κ : PCKernel) (p q : ℂ) :
    (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (fFun κ q t))
      = K κ (p - (starRingEnd ℂ) q) := by
  unfold K
  simp_rw [fFun_mul_conj_fFun_eq]

/-- `PairCorrelationFinite`'s `integrable_w_mul_exp` is `private` to that file (not reusable
across files even though this file imports it), so the identical bound argument (its proof,
verbatim) is repeated here under a local name. -/
private theorem integrable_w_mul_exp' (κ : PCKernel) (z : ℂ) :
    Integrable (fun x : ℝ => (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)) := by
  have hbound : ∀ x : ℝ,
      ‖(κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)‖
        ≤ Real.exp (|z.im|) * |κ.w x| := by
    intro x
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (x : ℂ) * z).re = -(x * z.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt (|x|) 1 with hx | hx
    · have h1 : -(x * z.im) ≤ |z.im| := by
        have hle := le_abs_self (-(x * z.im))
        rw [abs_neg, abs_mul] at hle
        nlinarith [abs_nonneg z.im, mul_le_mul_of_nonneg_right hx (abs_nonneg z.im)]
      calc |κ.w x| * Real.exp (-(x * z.im)) ≤ |κ.w x| * Real.exp (|z.im|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (abs_nonneg _)
        _ = Real.exp (|z.im|) * |κ.w x| := mul_comm _ _
    · rw [κ.w_support x hx]; simp
  have hae : AEStronglyMeasurable
      (fun x : ℝ => (κ.w x : ℂ) * Complex.exp (Complex.I * (x : ℂ) * z)) volume := by
    apply AEStronglyMeasurable.mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable κ.w_integrable.aestronglyMeasurable
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  refine Integrable.mono' (κ.w_integrable.abs.const_mul (Real.exp (|z.im|))) hae ?_
  exact Filter.Eventually.of_forall hbound

/-- `fFun p · conj (fFun q)` is integrable for every `p q : ℂ` (via `integrable_w_mul_exp'`,
the same reduction as `master_inner`). -/
theorem fFun_conj_fFun_integrable (κ : PCKernel) (p q : ℂ) :
    Integrable (fun t : ℝ => fFun κ p t * (starRingEnd ℂ) (fFun κ q t)) := by
  simp_rw [fFun_mul_conj_fFun_eq]
  exact integrable_w_mul_exp' κ (p - (starRingEnd ℂ) q)

/-! ## §3 — `g`, `h`, and Lamzouri's `(2.9)` -/

/-- Lamzouri's `g_z := (f_z + f_z̄)/2` (real-symmetric part). -/
def gFun (κ : PCKernel) (z : ℂ) (t : ℝ) : ℂ :=
  (fFun κ z t + fFun κ ((starRingEnd ℂ) z) t) / 2

/-- Lamzouri's `h_z := (f_z − f_z̄)/(2i)` (imaginary-antisymmetric part). -/
def hFun (κ : PCKernel) (z : ℂ) (t : ℝ) : ℂ :=
  (fFun κ z t - fFun κ ((starRingEnd ℂ) z) t) / (2 * Complex.I)

/-- `f_z = g_z + i·h_z` pointwise. -/
theorem fFun_eq_gFun_add_I_mul_hFun (κ : PCKernel) (z : ℂ) (t : ℝ) :
    fFun κ z t = gFun κ z t + Complex.I * hFun κ z t := by
  unfold gFun hFun
  field_simp
  ring

/-- `conj (g_z) = (conj f_z + conj f_z̄) / 2` (pushing `conj` through `gFun`'s definition, kept
as a standalone rewrite so it can target only the *conjugated* copy of `gFun` below). -/
private theorem conj_gFun (κ : PCKernel) (z : ℂ) (t : ℝ) :
    (starRingEnd ℂ) (gFun κ z t)
      = ((starRingEnd ℂ) (fFun κ z t) + (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)) / 2 := by
  unfold gFun
  rw [map_div₀, map_add, map_ofNat]

/-- `conj (h_z) = (conj f_z − conj f_z̄) / (−2i)` (pushing `conj` through `hFun`'s definition). -/
private theorem conj_hFun (κ : PCKernel) (z : ℂ) (t : ℝ) :
    (starRingEnd ℂ) (hFun κ z t) = ((starRingEnd ℂ) (fFun κ z t)
      - (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)) / (-(2 * Complex.I)) := by
  unfold hFun
  rw [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I]
  ring_nf

/-- Pointwise: `g_z·conj(g_z) − h_z·conj(h_z) = (f_z·conj(f_z̄) + f_z̄·conj(f_z))/2`. -/
private theorem gFun_mul_conj_sub_hFun_mul_conj (κ : PCKernel) (z : ℂ) (t : ℝ) :
    gFun κ z t * (starRingEnd ℂ) (gFun κ z t) - hFun κ z t * (starRingEnd ℂ) (hFun κ z t)
      = (fFun κ z t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)
          + fFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (fFun κ z t)) / 2 := by
  rw [conj_gFun, conj_hFun]
  unfold gFun hFun
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hIne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp
  rw [hI2]
  ring

/-- `gFun z · conj (gFun z)` is integrable (a real linear combination of the four
`fFun p · conj (fFun q)` integrable pieces). -/
theorem gFun_conj_gFun_integrable (κ : PCKernel) (z : ℂ) :
    Integrable (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (gFun κ z t)) := by
  have heq : (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (gFun κ z t))
      = fun t => (fFun κ z t * (starRingEnd ℂ) (fFun κ z t)
          + fFun κ z t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)
          + fFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (fFun κ z t)
          + fFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)) / 4 := by
    funext t
    rw [conj_gFun]; unfold gFun; ring
  rw [heq]
  exact ((((fFun_conj_fFun_integrable κ z z).add (fFun_conj_fFun_integrable κ z
    ((starRingEnd ℂ) z))).add (fFun_conj_fFun_integrable κ ((starRingEnd ℂ) z) z)).add
    (fFun_conj_fFun_integrable κ ((starRingEnd ℂ) z) ((starRingEnd ℂ) z))).div_const 4

/-- `hFun z · conj (hFun z)` is integrable. -/
theorem hFun_conj_hFun_integrable (κ : PCKernel) (z : ℂ) :
    Integrable (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (hFun κ z t)) := by
  have heq : (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (hFun κ z t))
      = fun t => (fFun κ z t * (starRingEnd ℂ) (fFun κ z t)
          - fFun κ z t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)
          - fFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (fFun κ z t)
          + fFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) z) t)) / 4 := by
    funext t
    rw [conj_hFun]
    unfold hFun
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hIne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
    rw [hI2]
    ring
  rw [heq]
  exact ((((fFun_conj_fFun_integrable κ z z).sub (fFun_conj_fFun_integrable κ z
    ((starRingEnd ℂ) z))).sub (fFun_conj_fFun_integrable κ ((starRingEnd ℂ) z) z)).add
    (fFun_conj_fFun_integrable κ ((starRingEnd ℂ) z) ((starRingEnd ℂ) z))).div_const 4

/-- **Lamzouri's `(2.9)`, exactly, for every `z : ℂ` (no case split on real/non-real).**
`∫|g_z|² − ∫|h_z|² = 1`. -/
theorem g_normSq_sub_h_normSq (κ : PCKernel) (z : ℂ) :
    (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ z t))
      - (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ z t)) = 1 := by
  rw [← integral_sub (gFun_conj_gFun_integrable κ z) (hFun_conj_hFun_integrable κ z)]
  simp_rw [gFun_mul_conj_sub_hFun_mul_conj]
  rw [integral_div,
    integral_add (fFun_conj_fFun_integrable κ z ((starRingEnd ℂ) z))
      (fFun_conj_fFun_integrable κ ((starRingEnd ℂ) z) z),
    master_inner, master_inner, Complex.conj_conj, sub_self, sub_self, K_zero]
  norm_num

/-- **`⟨f_x,f_x⟩ = 1` for every real `x`** (Lamzouri's `(2.8)`). -/
theorem inner_fFun_real_self (κ : PCKernel) (x : ℝ) :
    (∫ t : ℝ, fFun κ (x : ℂ) t * (starRingEnd ℂ) (fFun κ (x : ℂ) t)) = 1 := by
  rw [master_inner, Complex.conj_ofReal, sub_self, K_zero]

/-! ## §4 — Realizing a finite family as vectors in `EuclideanSpace ℝ ι`

Given finitely many functions with pairwise-integrable Hermitian products (as `fFun`, `gFun`,
`hFun` all are, via `fFun_conj_fFun_integrable` / `gFun_conj_gFun_integrable` /
`hFun_conj_hFun_integrable`), the real parts of their pairwise inner products form a symmetric
PSD matrix — hence, via `Mathlib/Analysis/Matrix/Order.lean`'s
`posSemidef_iff_eq_conjTranspose_mul_self` (searched above), equal `Bᵀ * B` for some real `B`,
whose *columns*, read as vectors in `EuclideanSpace ℝ ι`, REPRODUCE those real parts as honest
dot products. This is the realization step that lets Mathlib's `gramSchmidt` / Bessel machinery
apply directly, with no `MeasureTheory.Lp` quotient-type machinery needed at all. -/

/-- The real-part Gram matrix of a finite family is symmetric. -/
theorem gram_symm {ι : Type*} (v : ι → ℝ → ℂ) (a b : ι) :
    (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t)).re
      = (∫ t : ℝ, v b t * (starRingEnd ℂ) (v a t)).re := by
  have hconj : (starRingEnd ℂ) (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t))
      = ∫ t : ℝ, v b t * (starRingEnd ℂ) (v a t) := by
    rw [← integral_conj]
    congr 1
    funext t
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hre := congrArg Complex.re hconj
  rwa [Complex.conj_re] at hre

/-- **The real-part Gram matrix of a finite family is positive semidefinite**, given pairwise
integrability of the Hermitian products. The proof reduces `xᵀGx` to `∫ ‖Σ xₐ vₐ‖² ≥ 0` via
`Complex.mul_conj`, without ever separately proving individual entries "real" — the `.re` in
`G`'s definition absorbs that (see the file header's reduction note). -/
theorem gram_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℝ → ℂ)
    (hint : ∀ a b, Integrable (fun t : ℝ => v a t * (starRingEnd ℂ) (v b t))) :
    (Matrix.of (fun a b : ι => (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t)).re)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact gram_symm v b a
  · intro x
    have hstarx : star x = x := rfl
    rw [hstarx]
    set M : Matrix ι ι ℝ := Matrix.of (fun a b : ι => (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t)).re)
      with hM
    have hexpand : x ⬝ᵥ (M *ᵥ x) = ∑ a : ι, ∑ b : ι, x a * x b * (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t)).re := by
      rw [hM]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    rw [hexpand]
    have hterm : ∀ a b : ι, x a * x b * (∫ t : ℝ, v a t * (starRingEnd ℂ) (v b t)).re
        = (∫ t : ℝ, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t))).re := by
      intro a b
      rw [MeasureTheory.integral_const_mul, Complex.re_ofReal_mul]
    simp_rw [hterm]
    simp_rw [← Complex.re_sum]
    have hswap1 : ∀ a : ι, ∑ b : ι, ∫ t : ℝ, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t))
        = ∫ t : ℝ, ∑ b : ι, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t)) := fun a =>
      (MeasureTheory.integral_finset_sum Finset.univ (fun b _ => (hint a b).const_mul _)).symm
    simp_rw [hswap1]
    have hswap2 : ∑ a : ι, ∫ t : ℝ, ∑ b : ι, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t))
        = ∫ t : ℝ, ∑ a : ι, ∑ b : ι, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t)) :=
      (MeasureTheory.integral_finset_sum Finset.univ (fun a _ =>
        MeasureTheory.integrable_finset_sum Finset.univ (fun b _ => (hint a b).const_mul _))).symm
    rw [hswap2]
    have hpt : ∀ t : ℝ, ∑ a : ι, ∑ b : ι,
        (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t))
          = (Complex.normSq (∑ a : ι, ((x a : ℝ) : ℂ) * v a t) : ℂ) := by
      intro t
      have hL : ∑ a : ι, ∑ b : ι, (((x a * x b : ℝ) : ℂ)) * (v a t * (starRingEnd ℂ) (v b t))
          = (∑ a : ι, ((x a : ℝ) : ℂ) * v a t) *
              (starRingEnd ℂ) (∑ b : ι, ((x b : ℝ) : ℂ) * v b t) := by
        rw [map_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
          rw [map_mul, Complex.conj_ofReal]; push_cast; ring))
      rw [hL, Complex.mul_conj]
    simp_rw [hpt]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact MeasureTheory.integral_nonneg (fun t => Complex.normSq_nonneg _)

/-- **Realization**: a real symmetric PSD matrix `G` on a finite index type equals `Bᵀ * B`;
its columns, read as vectors in `EuclideanSpace ℝ ι`, reproduce `G` as honest dot products. -/
theorem exists_euclideanRealization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.PosSemidef) :
    ∃ w : ι → EuclideanSpace ℝ ι, ∀ a b, @inner ℝ _ _ (w a) (w b) = G a b := by
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  refine ⟨fun a' => (WithLp.toLp 2 (fun k => B k a') : EuclideanSpace ℝ ι), fun a b => ?_⟩
  calc @inner ℝ _ _ ((fun a' => (WithLp.toLp 2 (fun k => B k a') : EuclideanSpace ℝ ι)) a)
        ((fun a' => (WithLp.toLp 2 (fun k => B k a') : EuclideanSpace ℝ ι)) b)
      = ∑ k : ι, B k a * B k b := by simp [PiLp.inner_apply, mul_comm]
    _ = G a b := by rw [hB, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, star_trivial]

/-! ## §5 — The `R1, R2, S` decomposition of `Z` and the cardinality identity -/

/-- Local re-derivation: `starRingEnd ℂ` is injective (private in `PairCorrelationFinite`). -/
private theorem conj_injective' : Function.Injective (starRingEnd ℂ) :=
  fun a b hab => by simpa using congrArg (starRingEnd ℂ) hab

/-- Local re-derivation: conjugation preserves multiplicities in a conjugation-invariant
multiset (private in `PairCorrelationFinite`). -/
private theorem count_conj_eq_count' {Z : Multiset ℂ} (hZ : IsConjInvariant Z) (z : ℂ) :
    Z.count ((starRingEnd ℂ) z) = Z.count z := by
  have h := Multiset.count_map_eq_count' (starRingEnd ℂ) Z conj_injective' z
  unfold IsConjInvariant at hZ
  rwa [hZ] at h

/-- The simple-real elements (multiplicity `1`) — matches `simpleReal Z`'s defining filter. -/
def R1 (Z : Multiset ℂ) : Finset ℂ := Z.toFinset.filter (fun z => z.im = 0 ∧ Z.count z = 1)

/-- The multiple-real elements (multiplicity `≥ 2`). -/
def R2 (Z : Multiset ℂ) : Finset ℂ := Z.toFinset.filter (fun z => z.im = 0 ∧ 2 ≤ Z.count z)

/-- One representative per conjugate pair: elements with positive imaginary part. -/
def SPos (Z : Multiset ℂ) : Finset ℂ := Z.toFinset.filter (fun z => 0 < z.im)

/-- The conjugate partners: elements with negative imaginary part. -/
def SNeg (Z : Multiset ℂ) : Finset ℂ := Z.toFinset.filter (fun z => z.im < 0)

theorem R1_card_eq_simpleReal (Z : Multiset ℂ) : (R1 Z).card = simpleReal Z := rfl

theorem mem_R1_count (Z : Multiset ℂ) {x : ℂ} (hx : x ∈ R1 Z) : Z.count x = 1 :=
  ((Finset.mem_filter.mp hx).2).2

/-- `R1 ⊥ R2` (mutually exclusive on `Z.count z`). -/
theorem R1_disjoint_R2 (Z : Multiset ℂ) : Disjoint (R1 Z) (R2 Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [R1, R2, Finset.mem_filter] at hz1 hz2
  omega

/-- `R1 ⊥ SPos` (mutually exclusive on `z.im`). -/
theorem R1_disjoint_SPos (Z : Multiset ℂ) : Disjoint (R1 Z) (SPos Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [R1, SPos, Finset.mem_filter] at hz1 hz2
  linarith [hz1.2.1, hz2.2]

/-- `R1 ⊥ SNeg` (mutually exclusive on `z.im`). -/
theorem R1_disjoint_SNeg (Z : Multiset ℂ) : Disjoint (R1 Z) (SNeg Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [R1, SNeg, Finset.mem_filter] at hz1 hz2
  linarith [hz1.2.1, hz2.2]

/-- `R2 ⊥ SPos` (mutually exclusive on `z.im`). -/
theorem R2_disjoint_SPos (Z : Multiset ℂ) : Disjoint (R2 Z) (SPos Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [R2, SPos, Finset.mem_filter] at hz1 hz2
  linarith [hz1.2.1, hz2.2]

/-- `R2 ⊥ SNeg` (mutually exclusive on `z.im`). -/
theorem R2_disjoint_SNeg (Z : Multiset ℂ) : Disjoint (R2 Z) (SNeg Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [R2, SNeg, Finset.mem_filter] at hz1 hz2
  linarith [hz1.2.1, hz2.2]

/-- `SPos ⊥ SNeg` (mutually exclusive on `z.im`). -/
theorem SPos_disjoint_SNeg (Z : Multiset ℂ) : Disjoint (SPos Z) (SNeg Z) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [SPos, SNeg, Finset.mem_filter] at hz1 hz2
  linarith [hz1.2, hz2.2]

/-- `Z.toFinset = R1 ∪ (R2 ∪ (SPos ∪ SNeg))`. -/
theorem toFinset_eq_union (Z : Multiset ℂ) :
    Z.toFinset = R1 Z ∪ R2 Z ∪ SPos Z ∪ SNeg Z := by
  ext z
  simp only [R1, R2, SPos, SNeg, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inr ⟨hz, h⟩
    · have hcpos : 0 < Z.count z := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
      rcases (by omega : Z.count z = 1 ∨ 2 ≤ Z.count z) with hc | hc
      · exact Or.inl (Or.inl (Or.inl ⟨hz, h, hc⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hz, h, hc⟩))
    · exact Or.inl (Or.inr ⟨hz, h⟩)
  · rintro (((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz

/-- The negative-imaginary-part elements are conjugates of the positive-imaginary-part
elements, with `Z`'s multiplicity carried along by `IsConjInvariant`. -/
theorem sum_count_SNeg_eq_sum_count_SPos {Z : Multiset ℂ} (hZ : IsConjInvariant Z) :
    ∑ z ∈ SNeg Z, Z.count z = ∑ z ∈ SPos Z, Z.count z := by
  apply Finset.sum_nbij' (fun z => (starRingEnd ℂ) z) (fun z => (starRingEnd ℂ) z)
  · intro z hz
    simp only [SPos, SNeg, Finset.mem_filter, Multiset.mem_toFinset] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have hc : Z.count ((starRingEnd ℂ) z) = Z.count z := count_conj_eq_count' hZ z
    have : 0 < Z.count z := Multiset.count_pos.mpr hz.1
    exact Multiset.count_pos.mp (hc ▸ this)
  · intro z hz
    simp only [SPos, SNeg, Finset.mem_filter, Multiset.mem_toFinset] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have hc : Z.count ((starRingEnd ℂ) z) = Z.count z := count_conj_eq_count' hZ z
    have : 0 < Z.count z := Multiset.count_pos.mpr hz.1
    exact Multiset.count_pos.mp (hc ▸ this)
  · intro z _; exact Complex.conj_conj z
  · intro z _; exact Complex.conj_conj z
  · intro z hz
    exact (count_conj_eq_count' hZ z).symm

/-- **The cardinality identity**: `|Z| = |R1| + Σ_{R2} count + 2·Σ_{SPos} count`. -/
theorem card_eq_R1_add_R2_add_two_SPos {Z : Multiset ℂ} (hZ : IsConjInvariant Z) :
    (Multiset.card Z : ℕ) = (R1 Z).card + (∑ x ∈ R2 Z, Z.count x) + 2 * ∑ z ∈ SPos Z, Z.count z := by
  have hcard : Multiset.card Z = ∑ z ∈ Z.toFinset, Z.count z := (Multiset.toFinset_sum_count_eq Z).symm
  rw [hcard, toFinset_eq_union Z,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨R1_disjoint_SNeg Z, R2_disjoint_SNeg Z⟩,
        SPos_disjoint_SNeg Z⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨R1_disjoint_SPos Z, R2_disjoint_SPos Z⟩),
    Finset.sum_union (R1_disjoint_R2 Z), sum_count_SNeg_eq_sum_count_SPos hZ]
  have hR1sum : ∑ x ∈ R1 Z, Z.count x = (R1 Z).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl (fun x hx => mem_R1_count Z hx)
  rw [hR1sum]
  ring

/-! ## §6 — Mixed integrability, uniformly, via a 2-term linear-combination lemma

`fFun`, `gFun`, `hFun` are all (`0`-, `1`-, or `2`-term) `ℂ`-linear combinations of `fFun`'s;
one lemma about `(c1·f_{p1}+c2·f_{p2}) · conj(d1·f_{q1}+d2·f_{q2})` therefore covers every
pairwise integrability fact the index family below needs, rather than re-deriving each of the
`3×3` block combinations by hand as was done for the pure `g`/`h` cases in §3. `ring` cannot see
through the opaque `starRingEnd ℂ` application, so `map_add`/`map_mul` are pushed through first. -/

/-- **Integrability of any 2-term-by-2-term `ℂ`-linear combination of `fFun`'s.** Covers
`fFun` (one term, the other coefficient `0`), `gFun`, `hFun`, and every mixed product among them. -/
theorem integrable_linComb2_conj (κ : PCKernel) (c1 c2 d1 d2 : ℂ) (p1 p2 q1 q2 : ℂ) :
    Integrable (fun t : ℝ => (c1 * fFun κ p1 t + c2 * fFun κ p2 t) *
      (starRingEnd ℂ) (d1 * fFun κ q1 t + d2 * fFun κ q2 t)) := by
  have heq : (fun t : ℝ => (c1 * fFun κ p1 t + c2 * fFun κ p2 t) *
      (starRingEnd ℂ) (d1 * fFun κ q1 t + d2 * fFun κ q2 t))
      = fun t => (starRingEnd ℂ) d1 * c1 * (fFun κ p1 t * (starRingEnd ℂ) (fFun κ q1 t))
          + (starRingEnd ℂ) d2 * c1 * (fFun κ p1 t * (starRingEnd ℂ) (fFun κ q2 t))
          + ((starRingEnd ℂ) d1 * c2 * (fFun κ p2 t * (starRingEnd ℂ) (fFun κ q1 t))
            + (starRingEnd ℂ) d2 * c2 * (fFun κ p2 t * (starRingEnd ℂ) (fFun κ q2 t))) := by
    funext t
    rw [map_add, map_mul, map_mul]
    ring
  rw [heq]
  exact (((fFun_conj_fFun_integrable κ p1 q1).const_mul _).add
      ((fFun_conj_fFun_integrable κ p1 q2).const_mul _)).add
    (((fFun_conj_fFun_integrable κ p2 q1).const_mul _).add
      ((fFun_conj_fFun_integrable κ p2 q2).const_mul _))

/-- `fFun p · conj (gFun z)` is integrable. -/
theorem fFun_conj_gFun_integrable (κ : PCKernel) (p z : ℂ) :
    Integrable (fun t : ℝ => fFun κ p t * (starRingEnd ℂ) (gFun κ z t)) := by
  have heq : (fun t : ℝ => fFun κ p t * (starRingEnd ℂ) (gFun κ z t))
      = fun t => (1 * fFun κ p t + 0 * fFun κ p t) *
          (starRingEnd ℂ) ((1/2 : ℂ) * fFun κ z t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) z) t) := by
    funext t
    congr 1
    · ring
    · congr 1; unfold gFun; ring
  rw [heq]; exact integrable_linComb2_conj κ 1 0 (1/2) (1/2) p p z ((starRingEnd ℂ) z)

/-- `gFun z · conj (fFun p)` is integrable. -/
theorem gFun_conj_fFun_integrable (κ : PCKernel) (z p : ℂ) :
    Integrable (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (fFun κ p t)) := by
  have heq : (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (fFun κ p t))
      = fun t => ((1/2 : ℂ) * fFun κ z t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) (1 * fFun κ p t + 0 * fFun κ p t) := by
    funext t
    congr 1
    · unfold gFun; ring
    · congr 1; ring
  rw [heq]; exact integrable_linComb2_conj κ (1/2) (1/2) 1 0 z ((starRingEnd ℂ) z) p p

/-- `fFun p · conj (hFun z)` is integrable. -/
theorem fFun_conj_hFun_integrable (κ : PCKernel) (p z : ℂ) :
    Integrable (fun t : ℝ => fFun κ p t * (starRingEnd ℂ) (hFun κ z t)) := by
  have heq : (fun t : ℝ => fFun κ p t * (starRingEnd ℂ) (hFun κ z t))
      = fun t => (1 * fFun κ p t + 0 * fFun κ p t) *
          (starRingEnd ℂ) ((1/(2*Complex.I) : ℂ) * fFun κ z t
            + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) z) t) := by
    funext t
    congr 1
    · ring
    · congr 1; unfold hFun; ring
  rw [heq]
  exact integrable_linComb2_conj κ 1 0 (1/(2*Complex.I)) (-(1/(2*Complex.I))) p p z
    ((starRingEnd ℂ) z)

/-- `hFun z · conj (fFun p)` is integrable. -/
theorem hFun_conj_fFun_integrable (κ : PCKernel) (z p : ℂ) :
    Integrable (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (fFun κ p t)) := by
  have heq : (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (fFun κ p t))
      = fun t => ((1/(2*Complex.I) : ℂ) * fFun κ z t
          + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) (1 * fFun κ p t + 0 * fFun κ p t) := by
    funext t
    congr 1
    · unfold hFun; ring
    · congr 1; ring
  rw [heq]
  exact integrable_linComb2_conj κ (1/(2*Complex.I)) (-(1/(2*Complex.I))) 1 0 z
    ((starRingEnd ℂ) z) p p

/-- `gFun z · conj (hFun w)` is integrable. -/
theorem gFun_conj_hFun_integrable (κ : PCKernel) (z w : ℂ) :
    Integrable (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (hFun κ w t)) := by
  have heq : (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (hFun κ w t))
      = fun t => ((1/2 : ℂ) * fFun κ z t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) ((1/(2*Complex.I) : ℂ) * fFun κ w t
            + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) w) t) := by
    funext t
    congr 1
    · unfold gFun; ring
    · congr 1; unfold hFun; ring
  rw [heq]
  exact integrable_linComb2_conj κ (1/2) (1/2) (1/(2*Complex.I)) (-(1/(2*Complex.I))) z
    ((starRingEnd ℂ) z) w ((starRingEnd ℂ) w)

/-- `hFun z · conj (gFun w)` is integrable. -/
theorem hFun_conj_gFun_integrable (κ : PCKernel) (z w : ℂ) :
    Integrable (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (gFun κ w t)) := by
  have heq : (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (gFun κ w t))
      = fun t => ((1/(2*Complex.I) : ℂ) * fFun κ z t
          + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) ((1/2 : ℂ) * fFun κ w t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) w) t) := by
    funext t
    congr 1
    · unfold hFun; ring
    · congr 1; unfold gFun; ring
  rw [heq]
  exact integrable_linComb2_conj κ (1/(2*Complex.I)) (-(1/(2*Complex.I))) (1/2) (1/2) z
    ((starRingEnd ℂ) z) w ((starRingEnd ℂ) w)

/-- `gFun z · conj (gFun w)` is integrable for *any* `z w : ℂ` (generalizing
`gFun_conj_gFun_integrable`, which only covered `z = w`). -/
theorem gFun_conj_gFun_integrable' (κ : PCKernel) (z w : ℂ) :
    Integrable (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (gFun κ w t)) := by
  have heq : (fun t : ℝ => gFun κ z t * (starRingEnd ℂ) (gFun κ w t))
      = fun t => ((1/2 : ℂ) * fFun κ z t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) ((1/2 : ℂ) * fFun κ w t + (1/2 : ℂ) * fFun κ ((starRingEnd ℂ) w) t) := by
    funext t; congr 1 <;> unfold gFun <;> ring
  rw [heq]
  exact integrable_linComb2_conj κ (1/2) (1/2) (1/2) (1/2) z ((starRingEnd ℂ) z) w
    ((starRingEnd ℂ) w)

/-- `hFun z · conj (hFun w)` is integrable for *any* `z w : ℂ`. -/
theorem hFun_conj_hFun_integrable' (κ : PCKernel) (z w : ℂ) :
    Integrable (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (hFun κ w t)) := by
  have heq : (fun t : ℝ => hFun κ z t * (starRingEnd ℂ) (hFun κ w t))
      = fun t => ((1/(2*Complex.I) : ℂ) * fFun κ z t
          + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) z) t) *
          (starRingEnd ℂ) ((1/(2*Complex.I) : ℂ) * fFun κ w t
            + (-(1/(2*Complex.I)) : ℂ) * fFun κ ((starRingEnd ℂ) w) t) := by
    funext t; congr 1 <;> unfold hFun <;> ring
  rw [heq]
  exact integrable_linComb2_conj κ (1/(2*Complex.I)) (-(1/(2*Complex.I))) (1/(2*Complex.I))
    (-(1/(2*Complex.I))) z ((starRingEnd ℂ) z) w ((starRingEnd ℂ) w)

/-! ## §7 — The index family and its PSD realization for a general `Z`

Order: `R2` (real, mult `≥2`, via `fFun`), `SPos` (via `gFun`), `R1` (real, mult `1`, via `fFun`),
`SPos` again (via `hFun`) — matching Lamzouri's `U = span(f_{R2}, g_S)`, `V = U + span(f_{R1})`,
`W = V + span(h_S)`. -/

/-- The index family: `R2 ⊕ SPos ⊕ R1 ⊕ SPos`, right-associated. -/
def ι (Z : Multiset ℂ) : Type := ↥(R2 Z) ⊕ ↥(SPos Z) ⊕ ↥(R1 Z) ⊕ ↥(SPos Z)

noncomputable instance instFintypeι (Z : Multiset ℂ) : Fintype (ι Z) := by unfold ι; infer_instance

noncomputable instance instDecidableEqι (Z : Multiset ℂ) : DecidableEq (ι Z) := by
  unfold ι; infer_instance

/-- The generator function: `fFun` on `R2`, `gFun` on the first `SPos` copy, `fFun` on `R1`,
`hFun` on the second `SPos` copy. -/
def genFun (κ : PCKernel) (Z : Multiset ℂ) : ι Z → ℝ → ℂ :=
  Sum.elim (fun x : ↥(R2 Z) => fFun κ (x : ℂ))
    (Sum.elim (fun z : ↥(SPos Z) => gFun κ (z : ℂ))
      (Sum.elim (fun x : ↥(R1 Z) => fFun κ (x : ℂ))
        (fun z : ↥(SPos Z) => hFun κ (z : ℂ))))

/-- Every pairwise product `genFun a · conj (genFun b)` is integrable — a `16`-case match on the
`4`-way sum, closed entirely by §2/§3/§6's `fFun`/`gFun`/`hFun` integrability lemmas. -/
theorem genFun_integrable (κ : PCKernel) (Z : Multiset ℂ) :
    ∀ a b : ι Z, Integrable (fun t : ℝ => genFun κ Z a t * (starRingEnd ℂ) (genFun κ Z b t)) := by
  intro a b
  rcases a with a | a | a | a <;> rcases b with b | b | b | b <;>
    simp only [genFun, Sum.elim_inl, Sum.elim_inr]
  · exact fFun_conj_fFun_integrable κ a b
  · exact fFun_conj_gFun_integrable κ a b
  · exact fFun_conj_fFun_integrable κ a b
  · exact fFun_conj_hFun_integrable κ a b
  · exact gFun_conj_fFun_integrable κ a b
  · exact gFun_conj_gFun_integrable' κ a b
  · exact gFun_conj_fFun_integrable κ a b
  · exact gFun_conj_hFun_integrable κ a b
  · exact fFun_conj_fFun_integrable κ a b
  · exact fFun_conj_gFun_integrable κ a b
  · exact fFun_conj_fFun_integrable κ a b
  · exact fFun_conj_hFun_integrable κ a b
  · exact hFun_conj_fFun_integrable κ a b
  · exact hFun_conj_gFun_integrable κ a b
  · exact hFun_conj_fFun_integrable κ a b
  · exact hFun_conj_hFun_integrable' κ a b

/-- **The realized family**: honest vectors in `EuclideanSpace ℝ (ι Z)` whose dot products
reproduce the real parts of the actual `genFun` inner products — via `gram_posSemidef` +
`exists_euclideanRealization` (§4), applied to `genFun`. -/
theorem exists_genFun_realization (κ : PCKernel) (Z : Multiset ℂ) :
    ∃ v : ι Z → EuclideanSpace ℝ (ι Z), ∀ a b,
      @inner ℝ _ _ (v a) (v b) = (∫ t : ℝ, genFun κ Z a t * (starRingEnd ℂ) (genFun κ Z b t)).re :=
  exists_euclideanRealization _ (gram_posSemidef (genFun κ Z) (genFun_integrable κ Z))

/-! ## §8 — Parseval for a finite orthonormal family with matching cardinality

A reusable, ambient-space-only Parseval identity: an orthonormal family `e : J → E`, all lying
in a finite-dimensional submodule `M`, with `|J| = finrank M`, gives an actual `OrthonormalBasis`
of `M` (via `OrthonormalBasis.mk` + a finrank-counting argument — no `Nonempty J` needed, unlike
`basisOfOrthonormalOfCardEqFinrank`), hence the Parseval equality `Σ_j⟪e j,x⟫² = ‖x‖²` for every
`x ∈ M` (not just Bessel's inequality). -/

/-- **Packaging**: an orthonormal family in `M` with `|J| = finrank M` is (the coercion of) a
genuine `OrthonormalBasis` of `M`. -/
theorem exists_orthonormalBasis_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Submodule ℝ E) [FiniteDimensional ℝ M] {J : Type*} [Fintype J]
    (e : J → E) (hmem : ∀ j, e j ∈ M) (he : Orthonormal ℝ e)
    (hcard : Fintype.card J = Module.finrank ℝ M) :
    ∃ b : OrthonormalBasis J ℝ M, ∀ j, (b j : E) = e j := by
  set e' : J → M := fun j => ⟨e j, hmem j⟩ with he'def
  have he'on : Orthonormal ℝ e' := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · exact he.1 j
    · exact he.2 hij
  have hli : LinearIndependent ℝ e' := he'on.linearIndependent
  have hspan_card : Module.finrank ℝ (Submodule.span ℝ (Set.range e')) = Fintype.card J :=
    finrank_span_eq_card hli
  have htop : Submodule.span ℝ (Set.range e') = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hspan_card, hcard]
  refine ⟨OrthonormalBasis.mk he'on htop.ge, fun j => ?_⟩
  have hcoe := congrFun (OrthonormalBasis.coe_mk he'on htop.ge) j
  rw [hcoe]

/-- **Parseval**: for `x ∈ M`, `Σ_j ⟪e j, x⟫² = ‖x‖²`. -/
theorem sum_sq_inner_of_mem_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Submodule ℝ E) [FiniteDimensional ℝ M] {J : Type*} [Fintype J]
    (e : J → E) (hmem : ∀ j, e j ∈ M) (he : Orthonormal ℝ e)
    (hcard : Fintype.card J = Module.finrank ℝ M) {x : E} (hx : x ∈ M) :
    ∑ j, (inner ℝ (e j) x : ℝ) ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_finrank_eq M e hmem he hcard
  have key := b.sum_sq_inner_right (⟨x, hx⟩ : M)
  have heq1 : ∀ j, (inner ℝ (b j : E) x : ℝ) = (inner ℝ (b j) (⟨x, hx⟩ : M) : ℝ) := fun j => rfl
  have heq2 : ‖x‖ = ‖(⟨x, hx⟩ : M)‖ := rfl
  simp_rw [← hb, heq1]
  rw [heq2]
  exact key

/-! ## §9 — The canonical realization, the four block injections, and `U, V, W`

Fixes ONE choice of `exists_genFun_realization`'s witness (any choice works for `KeyProposition`,
which does not care which realization is used), and names the four maps
`ι Z ← R2 Z`, `SPos Z (→g)`, `R1 Z`, `SPos Z (→h)` so `U, V, W` can be written as spans of their
images — matching Lamzouri's `U = span(f_{R2}, g_S)`, `V = U + span(f_{R1})`, `W = V + span(h_S)`. -/

/-- The canonical `EuclideanSpace` realization of `genFun κ Z` (any choice works). -/
noncomputable def genRealization (κ : PCKernel) (Z : Multiset ℂ) : ι Z → EuclideanSpace ℝ (ι Z) :=
  Classical.choose (exists_genFun_realization κ Z)

theorem genRealization_inner (κ : PCKernel) (Z : Multiset ℂ) (a b : ι Z) :
    @inner ℝ _ _ (genRealization κ Z a) (genRealization κ Z b)
      = (∫ t : ℝ, genFun κ Z a t * (starRingEnd ℂ) (genFun κ Z b t)).re :=
  Classical.choose_spec (exists_genFun_realization κ Z) a b

/-- The four block injections into `ι Z`. -/
def inR2 (Z : Multiset ℂ) : ↥(R2 Z) → ι Z := Sum.inl

def inSPosG (Z : Multiset ℂ) : ↥(SPos Z) → ι Z := fun z => Sum.inr (Sum.inl z)

def inR1 (Z : Multiset ℂ) : ↥(R1 Z) → ι Z := fun x => Sum.inr (Sum.inr (Sum.inl x))

def inSPosH (Z : Multiset ℂ) : ↥(SPos Z) → ι Z := fun z => Sum.inr (Sum.inr (Sum.inr z))

theorem genFun_inR2 (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R2 Z)) :
    genFun κ Z (inR2 Z x) = fFun κ (x : ℂ) := rfl

theorem genFun_inSPosG (κ : PCKernel) (Z : Multiset ℂ) (z : ↥(SPos Z)) :
    genFun κ Z (inSPosG Z z) = gFun κ (z : ℂ) := rfl

theorem genFun_inR1 (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R1 Z)) :
    genFun κ Z (inR1 Z x) = fFun κ (x : ℂ) := rfl

theorem genFun_inSPosH (κ : PCKernel) (Z : Multiset ℂ) (z : ↥(SPos Z)) :
    genFun κ Z (inSPosH Z z) = hFun κ (z : ℂ) := rfl

/-- `Ublock = range(inR2) ∪ range(inSPosG)`, `Vblock = Ublock ∪ range(inR1)`: the index sets of
Lamzouri's `U`, `V`. -/
def Ublock (Z : Multiset ℂ) : Set (ι Z) := Set.range (inR2 Z) ∪ Set.range (inSPosG Z)

def Vblock (Z : Multiset ℂ) : Set (ι Z) := Ublock Z ∪ Set.range (inR1 Z)

theorem univ_eq_Vblock_union_SPosH (Z : Multiset ℂ) :
    (Set.univ : Set (ι Z)) = Vblock Z ∪ Set.range (inSPosH Z) := by
  ext a
  simp only [Set.mem_univ, true_iff, Vblock, Ublock, Set.mem_union, Set.mem_range]
  rcases a with a | a | a | a
  · exact Or.inl (Or.inl (Or.inl ⟨a, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  · exact Or.inl (Or.inr ⟨a, rfl⟩)
  · exact Or.inr ⟨a, rfl⟩

/-- **`U, V, W`**: the submodules spanned by the block images of the canonical realization. -/
noncomputable def U (κ : PCKernel) (Z : Multiset ℂ) : Submodule ℝ (EuclideanSpace ℝ (ι Z)) :=
  Submodule.span ℝ (genRealization κ Z '' Ublock Z)

noncomputable def V (κ : PCKernel) (Z : Multiset ℂ) : Submodule ℝ (EuclideanSpace ℝ (ι Z)) :=
  Submodule.span ℝ (genRealization κ Z '' Vblock Z)

noncomputable def W (κ : PCKernel) (Z : Multiset ℂ) : Submodule ℝ (EuclideanSpace ℝ (ι Z)) :=
  Submodule.span ℝ (Set.range (genRealization κ Z))

theorem U_le_V (κ : PCKernel) (Z : Multiset ℂ) : U κ Z ≤ V κ Z :=
  Submodule.span_mono (Set.image_mono (Set.subset_union_left))

theorem V_le_W (κ : PCKernel) (Z : Multiset ℂ) : V κ Z ≤ W κ Z := by
  apply Submodule.span_mono
  rw [← Set.image_univ, univ_eq_Vblock_union_SPosH]
  exact Set.image_mono Set.subset_union_left

theorem genRealization_mem_W (κ : PCKernel) (Z : Multiset ℂ) (a : ι Z) :
    genRealization κ Z a ∈ W κ Z :=
  Submodule.subset_span (Set.mem_range_self a)

theorem inR2_mem_U (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R2 Z)) :
    genRealization κ Z (inR2 Z x) ∈ U κ Z :=
  Submodule.subset_span ⟨inR2 Z x, Or.inl ⟨x, rfl⟩, rfl⟩

theorem inSPosG_mem_U (κ : PCKernel) (Z : Multiset ℂ) (z : ↥(SPos Z)) :
    genRealization κ Z (inSPosG Z z) ∈ U κ Z :=
  Submodule.subset_span ⟨inSPosG Z z, Or.inr ⟨z, rfl⟩, rfl⟩

theorem inR1_mem_V (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R1 Z)) :
    genRealization κ Z (inR1 Z x) ∈ V κ Z :=
  Submodule.subset_span ⟨inR1 Z x, Or.inr ⟨x, rfl⟩, rfl⟩

/-! ## §10 — Gluing orthonormal bases of `U`, `V ⊓ Uᗮ`, `W ⊓ Vᗮ` into one orthonormal family

Replaces the originally-planned ordered `Fin N`/`gramSchmidt`/`WellFoundedLT` route (see the file
header): `stdOrthonormalBasis` needs no order typeclass at all, and
`Submodule.finrank_add_inf_finrank_orthogonal` gives the dimension bookkeeping directly. -/

/-- `V`'s orthogonal complement to `U`, within `V` — Lamzouri's "new directions added by `R1`". -/
noncomputable def Uc (κ : PCKernel) (Z : Multiset ℂ) : Submodule ℝ (EuclideanSpace ℝ (ι Z)) :=
  (U κ Z)ᗮ ⊓ V κ Z

/-- `W`'s orthogonal complement to `V`, within `W` — Lamzouri's "new directions added by `h_S`". -/
noncomputable def Vc (κ : PCKernel) (Z : Multiset ℂ) : Submodule ℝ (EuclideanSpace ℝ (ι Z)) :=
  (V κ Z)ᗮ ⊓ W κ Z

theorem finrank_U_add_Uc (κ : PCKernel) (Z : Multiset ℂ) :
    Module.finrank ℝ (U κ Z) + Module.finrank ℝ (Uc κ Z) = Module.finrank ℝ (V κ Z) :=
  Submodule.finrank_add_inf_finrank_orthogonal (U_le_V κ Z)

theorem finrank_V_add_Vc (κ : PCKernel) (Z : Multiset ℂ) :
    Module.finrank ℝ (V κ Z) + Module.finrank ℝ (Vc κ Z) = Module.finrank ℝ (W κ Z) :=
  Submodule.finrank_add_inf_finrank_orthogonal (V_le_W κ Z)

/-- The combined basis index: three `Fin` blocks, no order/`WellFoundedLT` typeclass needed. -/
def J (κ : PCKernel) (Z : Multiset ℂ) : Type :=
  Fin (Module.finrank ℝ (U κ Z)) ⊕ Fin (Module.finrank ℝ (Uc κ Z)) ⊕ Fin (Module.finrank ℝ (Vc κ Z))

noncomputable instance instFintypeJ (κ : PCKernel) (Z : Multiset ℂ) : Fintype (J κ Z) := by
  unfold J; infer_instance

noncomputable instance instDecidableEqJ (κ : PCKernel) (Z : Multiset ℂ) : DecidableEq (J κ Z) := by
  unfold J; infer_instance

theorem card_J_eq_finrank_W (κ : PCKernel) (Z : Multiset ℂ) :
    Fintype.card (J κ Z) = Module.finrank ℝ (W κ Z) := by
  show Fintype.card (Fin (Module.finrank ℝ (U κ Z)) ⊕ Fin (Module.finrank ℝ (Uc κ Z))
    ⊕ Fin (Module.finrank ℝ (Vc κ Z))) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← add_assoc, finrank_U_add_Uc, finrank_V_add_Vc]

/-- The three block bases glued into one function `J κ Z → EuclideanSpace ℝ (ι Z)`. -/
noncomputable def eBasis (κ : PCKernel) (Z : Multiset ℂ) : J κ Z → EuclideanSpace ℝ (ι Z) :=
  Sum.elim (fun i => ((stdOrthonormalBasis ℝ (U κ Z)) i : EuclideanSpace ℝ (ι Z)))
    (Sum.elim (fun i => ((stdOrthonormalBasis ℝ (Uc κ Z)) i : EuclideanSpace ℝ (ι Z)))
      (fun i => ((stdOrthonormalBasis ℝ (Vc κ Z)) i : EuclideanSpace ℝ (ι Z))))

theorem eBasis_mem_U (κ : PCKernel) (Z : Multiset ℂ) (i : Fin (Module.finrank ℝ (U κ Z))) :
    eBasis κ Z (Sum.inl i) ∈ U κ Z :=
  ((stdOrthonormalBasis ℝ (U κ Z)) i).2

theorem eBasis_mem_Uc (κ : PCKernel) (Z : Multiset ℂ) (i : Fin (Module.finrank ℝ (Uc κ Z))) :
    eBasis κ Z (Sum.inr (Sum.inl i)) ∈ Uc κ Z :=
  ((stdOrthonormalBasis ℝ (Uc κ Z)) i).2

theorem eBasis_mem_Vc (κ : PCKernel) (Z : Multiset ℂ) (i : Fin (Module.finrank ℝ (Vc κ Z))) :
    eBasis κ Z (Sum.inr (Sum.inr i)) ∈ Vc κ Z :=
  ((stdOrthonormalBasis ℝ (Vc κ Z)) i).2

theorem Uc_le_Uperp (κ : PCKernel) (Z : Multiset ℂ) : Uc κ Z ≤ (U κ Z)ᗮ := inf_le_left

theorem Vc_le_Vperp (κ : PCKernel) (Z : Multiset ℂ) : Vc κ Z ≤ (V κ Z)ᗮ := inf_le_left

theorem Uc_le_V (κ : PCKernel) (Z : Multiset ℂ) : Uc κ Z ≤ V κ Z := inf_le_right

theorem Vc_le_Uperp (κ : PCKernel) (Z : Multiset ℂ) : Vc κ Z ≤ (U κ Z)ᗮ :=
  (Vc_le_Vperp κ Z).trans (Submodule.orthogonal_le (U_le_V κ Z))

/-- **`eBasis` is orthonormal.** Within-block orthonormality comes from each block's own
`stdOrthonormalBasis`; cross-block orthogonality from `U ⊥ Uc`, `U ⊥ Vc` (via `Vc ≤ Uᗮ`), and
`Uc ⊥ Vc` (`Uc ≤ V`, `Vc ≤ Vᗮ`). -/
theorem orthonormal_eBasis (κ : PCKernel) (Z : Multiset ℂ) : Orthonormal ℝ (eBasis κ Z) := by
  constructor
  · rintro (i | i | i)
    · exact (stdOrthonormalBasis ℝ (U κ Z)).orthonormal.1 i
    · exact (stdOrthonormalBasis ℝ (Uc κ Z)).orthonormal.1 i
    · exact (stdOrthonormalBasis ℝ (Vc κ Z)).orthonormal.1 i
  · intro a b hab
    rcases a with i | i | i <;> rcases b with j | j | j
    · exact (stdOrthonormalBasis ℝ (U κ Z)).orthonormal.2
        (fun h => hab (by rw [h]))
    · exact Submodule.inner_right_of_mem_orthogonal (eBasis_mem_U κ Z i)
        (Uc_le_Uperp κ Z (eBasis_mem_Uc κ Z j))
    · exact Submodule.inner_right_of_mem_orthogonal (eBasis_mem_U κ Z i)
        (Vc_le_Uperp κ Z (eBasis_mem_Vc κ Z j))
    · exact Submodule.inner_left_of_mem_orthogonal (eBasis_mem_U κ Z j)
        (Uc_le_Uperp κ Z (eBasis_mem_Uc κ Z i))
    · exact (stdOrthonormalBasis ℝ (Uc κ Z)).orthonormal.2
        (fun h => hab (by rw [h]))
    · exact Submodule.inner_right_of_mem_orthogonal (Uc_le_V κ Z (eBasis_mem_Uc κ Z i))
        (Vc_le_Vperp κ Z (eBasis_mem_Vc κ Z j))
    · exact Submodule.inner_left_of_mem_orthogonal (eBasis_mem_U κ Z j)
        (Vc_le_Uperp κ Z (eBasis_mem_Vc κ Z i))
    · exact Submodule.inner_left_of_mem_orthogonal (Uc_le_V κ Z (eBasis_mem_Uc κ Z j))
        (Vc_le_Vperp κ Z (eBasis_mem_Vc κ Z i))
    · exact (stdOrthonormalBasis ℝ (Vc κ Z)).orthonormal.2
        (fun h => hab (by rw [h]))

theorem eBasis_mem_W (κ : PCKernel) (Z : Multiset ℂ) (j : J κ Z) : eBasis κ Z j ∈ W κ Z := by
  rcases j with i | i | i
  · exact (U_le_V κ Z).trans (V_le_W κ Z) (eBasis_mem_U κ Z i)
  · exact V_le_W κ Z (Uc_le_V κ Z (eBasis_mem_Uc κ Z i))
  · exact (eBasis_mem_Vc κ Z i).2

/-! ## §11 — `α_j`, `Σ_j α_j = |Z|` -/

/-- **`α_j`** (Lamzouri's `(2.15)`, weighted by `Z.count`, `±2` on the `SPos` blocks). -/
noncomputable def alpha (κ : PCKernel) (Z : Multiset ℂ) (j : J κ Z) : ℝ :=
  (∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
      (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR2 Z x))) ^ 2)
  + 2 * (∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
      ((inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosG Z z))) ^ 2
        - (inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosH Z z))) ^ 2))
  + ∑ x : ↥(R1 Z), (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR1 Z x))) ^ 2

theorem norm_sq_genRealization_R2 (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R2 Z)) :
    ‖genRealization κ Z (inR2 Z x)‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, genRealization_inner, genFun_inR2]
  have hxim : (x : ℂ).im = 0 := ((Finset.mem_filter.mp x.2).2).1
  have hxeq : (x : ℂ) = (((x : ℂ).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hxim]
  rw [hxeq, inner_fFun_real_self]
  exact Complex.one_re

theorem norm_sq_genRealization_R1 (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R1 Z)) :
    ‖genRealization κ Z (inR1 Z x)‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, genRealization_inner, genFun_inR1]
  have hxim : (x : ℂ).im = 0 := ((Finset.mem_filter.mp x.2).2).1
  have hxeq : (x : ℂ) = (((x : ℂ).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hxim]
  rw [hxeq, inner_fFun_real_self]
  exact Complex.one_re

theorem norm_sq_genRealization_SPos (κ : PCKernel) (Z : Multiset ℂ) (z : ↥(SPos Z)) :
    ‖genRealization κ Z (inSPosG Z z)‖ ^ 2 - ‖genRealization κ Z (inSPosH Z z)‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, genRealization_inner,
    genRealization_inner, genFun_inSPosG, genFun_inSPosH]
  have hg := g_normSq_sub_h_normSq κ (z : ℂ)
  have hre := congrArg Complex.re hg
  rw [Complex.sub_re] at hre
  exact hre.trans Complex.one_re

/-- **The cardinality identity**: `Σ_j α_j = |Z|`, via Parseval-on-`W` (§8) for every generator
plus `card_eq_R1_add_R2_add_two_SPos`. -/
theorem sum_alpha_eq_card (κ : PCKernel) (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    ∑ j : J κ Z, alpha κ Z j = (Multiset.card Z : ℝ) := by
  have hcardJ := card_J_eq_finrank_W κ Z
  have hmemW := eBasis_mem_W κ Z
  have hparsevalR2 : ∀ x : ↥(R2 Z), ∑ j, (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR2 Z x))) ^ 2
      = 1 := fun x => by
    rw [sum_sq_inner_of_mem_finrank_eq (W κ Z) (eBasis κ Z) hmemW (orthonormal_eBasis κ Z) hcardJ
      (genRealization_mem_W κ Z (inR2 Z x))]
    exact norm_sq_genRealization_R2 κ Z x
  have hparsevalR1 : ∀ x : ↥(R1 Z), ∑ j, (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR1 Z x))) ^ 2
      = 1 := fun x => by
    rw [sum_sq_inner_of_mem_finrank_eq (W κ Z) (eBasis κ Z) hmemW (orthonormal_eBasis κ Z) hcardJ
      (genRealization_mem_W κ Z (inR1 Z x))]
    exact norm_sq_genRealization_R1 κ Z x
  have hparsevalSPosDiff : ∀ z : ↥(SPos Z),
      (∑ j, (inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosG Z z))) ^ 2)
        - (∑ j, (inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosH Z z))) ^ 2) = 1 := fun z => by
    rw [sum_sq_inner_of_mem_finrank_eq (W κ Z) (eBasis κ Z) hmemW (orthonormal_eBasis κ Z) hcardJ
        (genRealization_mem_W κ Z (inSPosG Z z)),
      sum_sq_inner_of_mem_finrank_eq (W κ Z) (eBasis κ Z) hmemW (orthonormal_eBasis κ Z) hcardJ
        (genRealization_mem_W κ Z (inSPosH Z z))]
    exact norm_sq_genRealization_SPos κ Z z
  unfold alpha
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ j : J κ Z, ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
        (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR2 Z x))) ^ 2
      = ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum, hparsevalR2 x, mul_one])
  have hC : ∑ j : J κ Z, ∑ x : ↥(R1 Z),
        (inner ℝ (eBasis κ Z j) (genRealization κ Z (inR1 Z x))) ^ 2
      = ∑ _x : ↥(R1 Z), (1 : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => hparsevalR1 x)
  have hB : ∑ j : J κ Z, 2 * ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
        ((inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosG Z z))) ^ 2
          - (inner ℝ (eBasis κ Z j) (genRealization κ Z (inSPosH Z z))) ^ 2)
      = 2 * ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z _ => by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hparsevalSPosDiff z, mul_one])
  rw [hA, hB, hC, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  have hR2sum : ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) = (∑ x ∈ R2 Z, (Z.count x : ℝ)) :=
    Finset.sum_coe_sort (R2 Z) (fun x => (Z.count x : ℝ))
  have hSPossum : ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) = (∑ z ∈ SPos Z, (Z.count z : ℝ)) :=
    Finset.sum_coe_sort (SPos Z) (fun z => (Z.count z : ℝ))
  rw [hR2sum, hSPossum]
  have hcast : (Multiset.card Z : ℝ) = ((R1 Z).card : ℝ) + (∑ x ∈ R2 Z, (Z.count x : ℝ))
      + 2 * (∑ z ∈ SPos Z, (Z.count z : ℝ)) := by
    exact_mod_cast card_eq_R1_add_R2_add_two_SPos hZ
  rw [hcast]
  ring

/-! ## §12 — `α_j ≤ 0` outside `V` -/

theorem inR1_mem_V' (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(R1 Z)) :
    genRealization κ Z (inR1 Z x) ∈ V κ Z := inR1_mem_V κ Z x

/-- **`α_j ≤ 0` for `j` in the `Vc = W ⊓ Vᗮ` block** (Lamzouri's `j > D_V` case): `e_j ⊥ V`
kills the `R2`/`SPos`-via-`g`/`R1` terms, leaving `α_j = -2·Σ m_z⟪e_j,h_z⟫² ≤ 0`. -/
theorem alpha_le_zero_of_Vc (κ : PCKernel) (Z : Multiset ℂ)
    (k : Fin (Module.finrank ℝ (Vc κ Z))) : alpha κ Z (Sum.inr (Sum.inr k)) ≤ 0 := by
  unfold alpha
  have hEV : eBasis κ Z (Sum.inr (Sum.inr k)) ∈ (V κ Z)ᗮ := (eBasis_mem_Vc κ Z k).1
  have hR2 : ∀ x : ↥(R2 Z),
      inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inR2 Z x)) = 0 :=
    fun x => Submodule.inner_left_of_mem_orthogonal
      ((U_le_V κ Z) (inR2_mem_U κ Z x)) hEV
  have hSPosG : ∀ z : ↥(SPos Z),
      inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inSPosG Z z)) = 0 :=
    fun z => Submodule.inner_left_of_mem_orthogonal
      ((U_le_V κ Z) (inSPosG_mem_U κ Z z)) hEV
  have hR1 : ∀ x : ↥(R1 Z),
      inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inR1 Z x)) = 0 :=
    fun x => Submodule.inner_left_of_mem_orthogonal (inR1_mem_V' κ Z x) hEV
  have hterm1 : (∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
      (inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inR2 Z x))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro x _; rw [hR2 x]; ring
  have hterm3 : (∑ x : ↥(R1 Z),
      (inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inR1 Z x))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro x _; rw [hR1 x]; ring
  have hterm2 : (∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
      ((inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inSPosG Z z))) ^ 2
        - (inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inSPosH Z z))) ^ 2))
      = - ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
          (inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inSPosH Z z))) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [hSPosG z]
    ring
  rw [hterm1, hterm2, hterm3]
  have hnonneg : (0 : ℝ) ≤ ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
      (inner ℝ (eBasis κ Z (Sum.inr (Sum.inr k))) (genRealization κ Z (inSPosH Z z))) ^ 2 :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (by positivity) (sq_nonneg _))
  nlinarith [hnonneg]

/-! ## §13 — The `U`-block bound `Σ_{j∈U-block} α_j ≥ 2·dU` (Lamzouri's `(2.17)`–`(2.18)`) -/

/-- The `stdOrthonormalBasis` of a submodule, coerced to the ambient space, is `Orthonormal`
there too (coe preserves norm/inner — the submodule's structure IS the ambient one restricted). -/
theorem orthonormal_stdBasis_coe {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (M : Submodule ℝ E') [FiniteDimensional ℝ M] :
    Orthonormal ℝ (fun i => ((stdOrthonormalBasis ℝ M) i : E')) :=
  ⟨fun i => (stdOrthonormalBasis ℝ M).orthonormal.1 i,
    fun i j hij => (stdOrthonormalBasis ℝ M).orthonormal.2 hij⟩

/-- Bessel's inequality, specialized to `ℝ` (no `‖·‖` around the inner product needed). -/
theorem sum_sq_inner_le_of_orthonormal {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {ι' : Type*} {v : ι' → E'} (hv : Orthonormal ℝ v) (s : Finset ι') (x : E') :
    ∑ i ∈ s, (inner ℝ (v i) x : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := hv.sum_inner_products_le (x := x) (s := s)
  simp_rw [Real.norm_eq_abs, sq_abs] at h
  exact h

/-- The combined `R2 ∪ SPos(g)` spanning family, as one `Fin`-indexed function. -/
noncomputable def combinedU (κ : PCKernel) (Z : Multiset ℂ) :
    ↥(R2 Z) ⊕ ↥(SPos Z) → EuclideanSpace ℝ (ι Z) :=
  Sum.elim (fun x => genRealization κ Z (inR2 Z x)) (fun z => genRealization κ Z (inSPosG Z z))

theorem range_combinedU_eq (κ : PCKernel) (Z : Multiset ℂ) :
    Set.range (combinedU κ Z) = genRealization κ Z '' Ublock Z := by
  ext y
  simp only [combinedU, Ublock, Set.mem_range, Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨a | a, rfl⟩
    · exact ⟨inR2 Z a, Or.inl ⟨a, rfl⟩, rfl⟩
    · exact ⟨inSPosG Z a, Or.inr ⟨a, rfl⟩, rfl⟩
  · rintro ⟨w, (⟨a, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩

/-- **Dimension bound**: `dU ≤ |R2| + |SPos|` — `U` is spanned by `|R2|+|SPos|` vectors. -/
theorem finrank_U_le_R2_add_SPos_card (κ : PCKernel) (Z : Multiset ℂ) :
    Module.finrank ℝ (U κ Z) ≤ (R2 Z).card + (SPos Z).card := by
  have h := finrank_range_le_card (R := ℝ) (combinedU κ Z)
  rw [range_combinedU_eq] at h
  show Module.finrank ℝ (Submodule.span ℝ (genRealization κ Z '' Ublock Z)) ≤ _
  refine h.trans_eq ?_
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

theorem two_le_count_of_mem_R2 (Z : Multiset ℂ) {x : ℂ} (hx : x ∈ R2 Z) : 2 ≤ Z.count x :=
  ((Finset.mem_filter.mp hx).2).2

theorem one_le_count_of_mem_SPos (Z : Multiset ℂ) {z : ℂ} (hz : z ∈ SPos Z) : 1 ≤ Z.count z :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ((Finset.mem_filter.mp hz).1))

/-- **`Σ_{i:Fin dU} α_j(Sum.inl i) ≥ 2·dU`** (Lamzouri's `(2.17)`–`(2.18)`): exact Parseval for
the `R2`/`SPos`-via-`g` terms (they lie in `U`), Bessel for the `SPos`-via-`h` term (only needs
`g_normSq_sub_h_normSq`'s difference, not `‖g_z‖²` alone), and the dimension bound. Throughout,
`eBasis κ Z (Sum.inl i)` is used (never the raw `stdOrthonormalBasis` coercion) so the swap
lemmas below match `alpha`'s own `eBasis`-based definition syntactically. -/
theorem two_mul_finrank_U_le_sum_alpha (κ : PCKernel) (Z : Multiset ℂ) :
    2 * (Module.finrank ℝ (U κ Z) : ℝ)
      ≤ ∑ i : Fin (Module.finrank ℝ (U κ Z)), alpha κ Z (Sum.inl i) := by
  set dU := Module.finrank ℝ (U κ Z) with hdUdef
  have hcardU : Fintype.card (Fin dU) = Module.finrank ℝ (U κ Z) := Fintype.card_fin dU
  have hOnU : Orthonormal ℝ (fun i : Fin dU => eBasis κ Z (Sum.inl i)) :=
    ⟨fun i => (orthonormal_eBasis κ Z).1 (Sum.inl i),
      fun i j hij => (orthonormal_eBasis κ Z).2 (fun h => hij (by injection h))⟩
  have hmemU : ∀ i : Fin dU, eBasis κ Z (Sum.inl i) ∈ U κ Z := fun i => eBasis_mem_U κ Z i
  have hparsevalR2 : ∀ x : ↥(R2 Z),
      ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR2 Z x))) ^ 2
        = 1 := fun x => by
    rw [sum_sq_inner_of_mem_finrank_eq (U κ Z) (fun i => eBasis κ Z (Sum.inl i)) hmemU hOnU
      hcardU (inR2_mem_U κ Z x)]
    exact norm_sq_genRealization_R2 κ Z x
  have hparsevalSPosG : ∀ z : ↥(SPos Z),
      ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
        = ‖genRealization κ Z (inSPosG Z z)‖ ^ 2 := fun z =>
    sum_sq_inner_of_mem_finrank_eq (U κ Z) (fun i => eBasis κ Z (Sum.inl i)) hmemU hOnU
      hcardU (inSPosG_mem_U κ Z z)
  have hbesselSPosH : ∀ z : ↥(SPos Z),
      ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2
        ≤ ‖genRealization κ Z (inSPosH Z z)‖ ^ 2 :=
    fun z => sum_sq_inner_le_of_orthonormal hOnU Finset.univ (genRealization κ Z (inSPosH Z z))
  have hR1nonneg : ∀ x : ↥(R1 Z), (0 : ℝ) ≤
      ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR1 Z x))) ^ 2 :=
    fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hswap1 : ∑ i : Fin dU, ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
        (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR2 Z x))) ^ 2
      = ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
          ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR2 Z x))) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum])
  have hswap2 : ∑ i : Fin dU, 2 * ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
        ((inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
          - (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2)
      = 2 * ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
          (∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
            - ∑ i : Fin dU,
                (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun z _ => by rw [← Finset.mul_sum, Finset.sum_sub_distrib])
  have hswap3 : ∑ i : Fin dU, ∑ x : ↥(R1 Z),
        (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR1 Z x))) ^ 2
      = ∑ x : ↥(R1 Z), ∑ i : Fin dU,
          (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR1 Z x))) ^ 2 :=
    Finset.sum_comm
  have hswap : ∑ i : Fin dU, alpha κ Z (Sum.inl i)
      = (∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) *
          ∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR2 Z x))) ^ 2)
        + 2 * (∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
            (∑ i : Fin dU,
                (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
              - ∑ i : Fin dU,
                  (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2))
        + ∑ x : ↥(R1 Z), ∑ i : Fin dU,
            (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR1 Z x))) ^ 2 := by
    unfold alpha
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap1, hswap2, hswap3]
  rw [hswap]
  simp_rw [hparsevalR2, mul_one]
  have hstep : ∀ z : ↥(SPos Z),
      (1 : ℝ) ≤ (∑ i : Fin dU,
          (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
        - ∑ i : Fin dU,
            (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2) := fun z => by
    rw [hparsevalSPosG z]
    have := hbesselSPosH z
    have heq := norm_sq_genRealization_SPos κ Z z
    linarith
  have hgeSPos : 2 * ((SPos Z).card : ℝ) ≤ 2 * ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
      (∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
        - ∑ i : Fin dU,
            (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2) := by
    have hpt : ∀ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) ≤ (Z.count (z : ℂ) : ℝ) *
        (∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
          - ∑ i : Fin dU,
              (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2) := by
      intro z
      nlinarith [hstep z, (by positivity : (0 : ℝ) ≤ (Z.count (z : ℂ) : ℝ))]
    have hSPoscard : ((SPos Z).card : ℝ) ≤ ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) := by
      have h1 : ∑ _z : ↥(SPos Z), (1 : ℝ) ≤ ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) :=
        Finset.sum_le_sum (fun z _ => by exact_mod_cast one_le_count_of_mem_SPos Z z.2)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at h1
      linarith
    have h2 : ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) ≤ ∑ z : ↥(SPos Z), (Z.count (z : ℂ) : ℝ) *
        (∑ i : Fin dU, (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosG Z z))) ^ 2
          - ∑ i : Fin dU,
              (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inSPosH Z z))) ^ 2) :=
      Finset.sum_le_sum (fun z _ => hpt z)
    linarith
  have hR2card : 2 * ((R2 Z).card : ℝ) ≤ ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) := by
    have h1 : ∑ _x : ↥(R2 Z), (2 : ℝ) ≤ ∑ x : ↥(R2 Z), (Z.count (x : ℂ) : ℝ) :=
      Finset.sum_le_sum (fun x _ => by exact_mod_cast two_le_count_of_mem_R2 Z x.2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    linarith
  have hdim : (dU : ℝ) ≤ ((R2 Z).card : ℝ) + ((SPos Z).card : ℝ) := by
    have := finrank_U_le_R2_add_SPos_card κ Z
    rw [← hdUdef] at this
    exact_mod_cast this
  have hR1sum : (0 : ℝ) ≤ ∑ x : ↥(R1 Z), ∑ i : Fin dU,
      (inner ℝ (eBasis κ Z (Sum.inl i)) (genRealization κ Z (inR1 Z x))) ^ 2 :=
    Finset.sum_nonneg (fun x _ => hR1nonneg x)
  nlinarith [hgeSPos, hR2card, hdim, hR1sum]

/-! ## §14 — `dUc ≤ |R1|` (Lamzouri's `D_V - D_U ≤ n`) -/

noncomputable def combinedR1 (κ : PCKernel) (Z : Multiset ℂ) : ↥(R1 Z) → EuclideanSpace ℝ (ι Z) :=
  fun x => genRealization κ Z (inR1 Z x)

theorem V_eq_U_sup_spanR1 (κ : PCKernel) (Z : Multiset ℂ) :
    V κ Z = U κ Z ⊔ Submodule.span ℝ (Set.range (combinedR1 κ Z)) := by
  have hset : genRealization κ Z '' Set.range (inR1 Z) = Set.range (combinedR1 κ Z) := by
    ext y
    simp only [Set.mem_image, Set.mem_range, combinedR1]
    constructor
    · rintro ⟨w, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨inR1 Z a, ⟨a, rfl⟩, rfl⟩
  unfold V U Vblock
  rw [Set.image_union, Submodule.span_union, hset]

/-- **`dUc ≤ |R1|`**: `V = U + span(R1)`, so `finrank V ≤ finrank U + |R1|`; combined with the
exact `finrank U + finrank Uc = finrank V`, cancellation gives `finrank Uc ≤ |R1|`. -/
theorem finrank_Uc_le_R1_card (κ : PCKernel) (Z : Multiset ℂ) :
    Module.finrank ℝ (Uc κ Z) ≤ (R1 Z).card := by
  have hsub : Module.finrank ℝ (V κ Z) ≤ Module.finrank ℝ (U κ Z)
      + Module.finrank ℝ (Submodule.span ℝ (Set.range (combinedR1 κ Z))) := by
    rw [V_eq_U_sup_spanR1]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U κ Z)
      (Submodule.span ℝ (Set.range (combinedR1 κ Z)))
    omega
  have hR1bound : Module.finrank ℝ (Submodule.span ℝ (Set.range (combinedR1 κ Z))) ≤ (R1 Z).card := by
    have h := finrank_range_le_card (R := ℝ) (combinedR1 κ Z)
    rwa [Fintype.card_coe] at h
  have huc := finrank_U_add_Uc κ Z
  omega

/-! ## §15 — Final assembly

Every hypothesis of `bessel_three_range_bound` (§1) is now in hand for `J κ Z`, `Uidx`, `Vidx`,
`alpha κ Z`, `n := (R1 Z).card` — **except** `Σ_j α_j² ≤ (pairSum κ Z).re` (Lamzouri's Bessel
step on the *tensor squares*: `Σ_{a,b} m_am_b⟪v_a,v_b⟫²`-type expansion of `pairSum` via
`master_inner`/`pairSum_eq` with the conjugation reindexing over `Z.toEnumFinset`, which needs a
genuine complex-valued realization of `f_z` for non-real `z` — not just the real `g_z,h_z`
realizations this file built — so is isolated as the one named hypothesis below; see the closing
report for exactly where this stands and the precise goal it would need to close. -/

theorem Uidx_card_eq (κ : PCKernel) (Z : Multiset ℂ) :
    (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ).card
      = Module.finrank ℝ (U κ Z) := by
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

theorem Vidx_eq_disjoint_union (κ : PCKernel) (Z : Multiset ℂ) :
    Disjoint (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ)
      (Finset.image
        (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ) := by
  rw [Finset.disjoint_left]
  rintro a ha hb
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, hj⟩ := hb
  simp only [Function.comp_apply] at hj
  exact absurd hj (by simp)

/-- **`KeyProposition κ` from the one isolated Bessel hypothesis.** -/
theorem keyProposition_holds_of (κ : PCKernel)
    (hBessel : ∀ Z : Multiset ℂ, IsConjInvariant Z →
      ∑ j : J κ Z, (alpha κ Z j) ^ 2 ≤ (pairSum κ Z).re) :
    KeyProposition κ := by
  intro Z hZ
  have hUidxcard := Uidx_card_eq κ Z
  have hVcdisjoint := Vidx_eq_disjoint_union κ Z
  have hVccard : (Finset.image
      (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ).card
      = Module.finrank ℝ (Uc κ Z) := by
    rw [Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
      Finset.card_univ, Fintype.card_fin]
  have hVidxcard : (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ
      ∪ Finset.image
          (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ).card
      = Module.finrank ℝ (U κ Z) + Module.finrank ℝ (Uc κ Z) := by
    rw [Finset.card_union_of_disjoint hVcdisjoint, hUidxcard, hVccard]
  have hU : 2 * ((Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z)
      Finset.univ).card : ℝ)
      ≤ ∑ j ∈ Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ,
        alpha κ Z j := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl_injective h), hUidxcard]
    exact two_mul_finrank_U_le_sum_alpha κ Z
  have hdim : ((Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ
      ∪ Finset.image
          (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ).card : ℝ)
      ≤ ((Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z)
          Finset.univ).card : ℝ) + ((R1 Z).card : ℝ) := by
    rw [hVidxcard, hUidxcard]
    have h2 := finrank_Uc_le_R1_card κ Z
    push_cast
    exact_mod_cast Nat.add_le_add_left h2 (Module.finrank ℝ (U κ Z))
  have hle0 : ∀ j ∈ (Finset.univ : Finset (J κ Z)) \
      (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ
        ∪ Finset.image
            (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ),
      alpha κ Z j ≤ 0 := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hj
    rcases j with i | i | i
    · exact absurd (Or.inl ⟨i, rfl⟩) hj
    · exact absurd (Or.inr ⟨i, rfl⟩) hj
    · exact alpha_le_zero_of_Vc κ Z i
  have hmain := bessel_three_range_bound (Finset.univ : Finset (J κ Z))
    (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ)
    (Finset.image (Sum.inl : Fin (Module.finrank ℝ (U κ Z)) → J κ Z) Finset.univ
      ∪ Finset.image
          (Sum.inr ∘ Sum.inl : Fin (Module.finrank ℝ (Uc κ Z)) → J κ Z) Finset.univ)
    (alpha κ Z) (R1 Z).card Finset.subset_union_left (Finset.subset_univ _) hU hdim hle0
  have hsumcard : ∑ j : J κ Z, alpha κ Z j = (Multiset.card Z : ℝ) := sum_alpha_eq_card κ Z hZ
  have hbessel := hBessel Z hZ
  have hR1eq : ((R1 Z).card : ℝ) = (simpleReal Z : ℝ) := by
    exact_mod_cast R1_card_eq_simpleReal Z
  rw [hR1eq] at hmain
  linarith [hmain, hsumcard, hbessel]

/-- **`simpleReal_ge`**, unconditional on the isolated Bessel hypothesis for the given `κ`. -/
theorem simpleReal_ge_of (κ : PCKernel)
    (hBessel : ∀ Z : Multiset ℂ, IsConjInvariant Z →
      ∑ j : J κ Z, (alpha κ Z j) ^ 2 ≤ (pairSum κ Z).re)
    (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    (simpleReal Z : ℝ) ≥ 2 * (Multiset.card Z : ℝ) - (pairSum κ Z).re :=
  simpleReal_ge_of_keyProp (keyProposition_holds_of κ hBessel) Z hZ

end RiemannHypothesis.PairCorrelationKey



