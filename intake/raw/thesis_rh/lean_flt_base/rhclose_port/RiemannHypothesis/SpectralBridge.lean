import RiemannHypothesis.PinningLemma
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# `SpectralBridge` — form-order domination implies per-eigenvalue `RelClose`, via Courant–Fischer

`CombBound.lean`'s `TeethPinningInput` (line ~680) carries one field un-discharged in either
corpus: `teeth : ∀ lam, 1 < lam → ∀ i, i < N lam → ∀ k, RelClose (ρ lam i) (ν lam i k) (ν lam
(i+1) k)` — that a tooth acting at the *operator* level (a bounded quadratic-form perturbation)
acts as a *relative* perturbation at **every eigenvalue index simultaneously**. `CombBound.lean`
names the missing mathematics explicitly (its header, "What is NOT proved"): "deducing it from an
absolute bound on `|tooth n g|` needs a form-order domination `T_n ≼ ρ_n · A` plus a min–max step,
and eigenvalue interlacing is absent from both corpora." This file supplies that min–max step, in
finite dimension, as a standalone bridge: **operator-level `RelClose` (the four form inequalities
mirroring `PinningLemma.RelClose`'s four clauses) implies eigenvalue-level `RelClose` at every
index**, for real symmetric operators bounded between `0` and `I`.

## The rebuild rule, discharged (terms shown, re-run independently of the dispatching session)

Vendored `SpherePacking/` (829 `.lean` files), grepped under mathematical names: `Courant` — 0
hits; `Fischer` — 27 hits, all under `Dim24/Uniqueness/BS81/Thm14/...` (the *Fischer inner
product* on homogeneous polynomials for the addition theorem, unrelated to Courant–Fischer
min–max — confirmed by path, matching `PinningLemma.lean`'s prior audit); `minimax`, `min_max`,
`eigenvalues_le`, `Loewner`, `PosSemidef`, `interlac`, `Weyl`, `rayleigh`/`Rayleigh`,
`IsHermitian.eigenvalues` — 0 hits for every term. **Confirmed absence**: the corpus carries no
eigenvalue min–max theory of any kind, matching the standing audit in `PinningLemma.lean` and
`CombBound.lean`. Mathlib (`.lake/packages/mathlib/Mathlib/`), grepped the same way: `Courant` — 0
hits anywhere; `minimax` — 3 hits, all `Order/SaddlePoint.lean` and
`Probability/Decision/Risk/*.lean` (game-theoretic saddle points, unrelated); `Loewner` — 2 hits,
`Analysis/InnerProductSpace/{StarOrder,Positive}.lean` (the operator order itself, no eigenvalue
consequence); `eigenvalues_le`, `eigenvalues_mono`, `eigenvalues_smul`, `interlac` — 0 hits each.
**Confirmed absence**: Mathlib has no Courant–Fischer theorem and no eigenvalue monotonicity under
the Loewner order for any index beyond the two extremes (`hasEigenvalue_iSup_of_finiteDimensional`
/ `hasEigenvalue_iInf_of_finiteDimensional` in `Rayleigh.lean` give only the top and bottom
eigenvalue, not a general index `k`). So M1 (eigenvalue monotonicity, per-index) and M2 (the
scalar law) are genuine builds, exactly as the task brief's own recon confirmed independently.

**What Mathlib DOES carry, and what this file stands on**: `Mathlib/Analysis/InnerProductSpace/
Spectrum.lean` — `LinearMap.IsSymmetric.eigenvalues (hT) (hn : Module.finrank 𝕜 E = n) : Fin n →
ℝ`, proved **sorted decreasing** by `eigenvalues_antitone`, together with an orthonormal
eigenvector basis `eigenvectorBasis` and its diagonal action `apply_eigenvectorBasis : T
(eigenvectorBasis i) = eigenvalues i • eigenvectorBasis i`. This is the spectral theorem itself,
already in Mathlib, and it supplies the two ingredients Courant–Fischer classically needs (an
eigenbasis, sorted) without this file having to construct either. `Mathlib/LinearAlgebra/
FiniteDimensional/Lemmas.lean` — `Submodule.finrank_sup_add_finrank_inf_eq` is the dimension-count
pigeonhole: `finrank(V⊔W) + finrank(V⊓W) = finrank V + finrank W`, the exact tool needed to show a
`(k+1)`-dimensional subspace must meet an `(n−k)`-dimensional one nontrivially.

**In-tree prior art, read whole**: `ClassicalRH/Confluence/RankOneInterlacing.lean` proves the
`k = 2`, PSD-rank-one-update special case of exactly this shape (`no_two_dim_negative_of_rank_one_
psd`) — but by an *elementary two-coefficient witness* (`exists_ne_zero_mem_span_pair_dotProduct_
eq_zero`), deliberately **bypassing** the finrank/Grassmann count because, as its own docstring
states, "that plumbing turned out to be unnecessary" for two dimensions specifically. Its docstring
also *names* the general route it skipped — `Submodule.finrank_inf_add_finrank_sup_le` (a weaker,
inequality form) plus rank-nullity through a hyperplane kernel — as exactly what a general-`k`
statement would need. This file is that general-`k` statement: the two-coefficient trick does not
scale past a span of two vectors, so the dimension-count pigeonhole (via the *exact* equality
`finrank_sup_add_finrank_inf_eq`, stronger than the inequality form that file names) is used here
in earnest, applied to a general `(k+1)`-dimensional subspace against the span of `n−k` basis
vectors rather than to a fixed 2-dimensional span against a hyperplane. Siblings
`ClassicalRH/Confluence/RankOneCriterion.lean` (the determinant-lemma scalar criterion) and
`RiemannHypothesis/RankOne.lean` (the pole rank-one) are related but address a different question
(the rank-one PSD update itself, not general-index min–max) and are not stood on here.

## What is proved (`Vec n := EuclideanSpace ℝ (Fin n)`, decreasing convention: index `0` = top)

* `minmaxEig T k := ⨆ {V : finrank V = k+1} ⨅ {x ∈ V, x ≠ 0} (⟪x,Tx⟫/‖x‖²)` — the Courant–Fischer
  max–min value, built from `sSup`/`sInf` over explicit sets (not `iSup`/`iInf`), so that the
  witness and pigeonhole arguments are ordinary `le_csSup`/`csSup_le` manipulations. For `k ≥ n` no
  `(k+1)`-dimensional subspace exists and the value is the real-numbers junk `sSup ∅ = 0`
  (`Real.sSup_empty`); every downstream statement is proved for literally every `k : ℕ`, this junk
  branch included, not merely `k < n`.
* **M1 (monotonicity) and M2 (the scalar law)** — `minmaxEig_mono`, `minmaxEig_smul` — proved
  directly from `iSup_mono`/`iInf_mono`-style pointwise domination
  (`Real.sInf_smul_of_nonneg`/`Real.sSup_smul_of_nonneg` for the scalar law) and are, as the recon
  predicted, genuine builds with no corpus reduction, but short ones: monotonicity needs no
  eigenbasis at all, only that `infRQ`/`minmaxEig` are honest sup-of-inf constructions.
* **The Courant–Fischer identification** (`minmaxEig_eq_eigenvalues`) — for `T.IsSymmetric` with
  `0 ≼ T ≼ I`, `minmaxEig T k = hT.eigenvalues hn k` at every valid index. Proved by the classical
  two-sided argument, both directions built on the SAME toolkit
  (`le_minmaxEig_of_finset`/`minmaxEig_le_of_finset`, `Part I`/`Part J`): the witness span of the
  top `k+1` eigenvectors (`Finset.Iic`) gives the `≥` bound by a weighted-average inequality
  (`rq_ge_of_support`, `Part H`), and the dimension-count pigeonhole against the span of the bottom
  `n−k` eigenvectors (`Finset.Ici`) gives the `≤` bound (`rq_le_of_support` + `Submodule.finrank_
  sup_add_finrank_inf_eq`). This IS M1's "heavy lift" fully discharged, not merely comparative
  monotonicity between two operators.
* **M3 (the complement law)** (`minmaxEig_complement`) — `minmaxEig (I − A) j = 1 −
  hA.eigenvalues hn j.rev`, the genuine Courant–Fischer duality content (the index flips: the
  top of `I − A`'s spectrum is the bottom of `A`'s). Proved WITHOUT invoking `(I−A)`'s own Mathlib
  spectral data or any "uniqueness of the sorted eigenvalue list" lemma: `A`'s own eigenbasis
  `hA.eigenvectorBasis hn` is reused directly for `I − A` (same eigenvectors, eigenvalue `1 −
  eigenvalues i` there, increasing rather than decreasing), and the SAME witness/pigeonhole
  toolkit is run again with the two finsets swapped (`Finset.Ici j.rev` for the witness,
  `Finset.Iic j.rev` for the pigeonhole) — the mirror image of the identification's own proof.
* **M4 (the assembly)**, `relClose_eigenvalues` — the target theorem. Given symmetric `A, B` with
  `0 ≼ A ≼ I`, `0 ≼ B ≼ I`, `ρ ≥ 0`, and the four form inequalities mirroring `PinningLemma.
  RelClose`'s four clauses exactly, `RelClose ρ (hA.eigenvalues hn k) (hB.eigenvalues hn k)` at
  every `k : Fin n` — imported literally from `RiemannHypothesis.PinningLemma`, not redefined.
  Clauses 1–2 are `minmaxEig_mono` composed with `minmaxEig_smul`
  (`minmaxEig_le_one_add_rho_mul`, `Part M`); clauses 3–4 apply the SAME composed bound to `I − A`
  versus `I − B` at the reversed index `k.rev`, then use the complement law at `k.rev` (so `k.rev.
  rev = k` by `Fin.rev_rev` cancels the flip and lands back on index `k`) to convert both sides
  back to `A`'s and `B`'s own eigenvalues.
* `relClose_minmaxEig_forall` — the literal "every `k : ℕ`" form the ledger's phrasing uses,
  stated for `minmaxEig` directly (not `Fin n`-indexed `eigenvalues`): for `k < n` it is
  `relClose_eigenvalues` transported through the identification; for `k ≥ n` both `minmaxEig`
  values are the junk `0` and `RelClose ρ 0 0` holds outright from `ρ ≥ 0` alone.

## Which named missing fact this serves

`CombBound.lean`'s `TeethPinningInput.teeth` field is stated as a hypothesis on eigenvalue
SEQUENCES `ν lam i k` directly, not on operators — this file does not discharge `teeth` as stated
(that final step is: exhibit the Weil comb's `i`-th tooth as an honest bounded symmetric quadratic
form update `T_i` with `0 ≼ T_i ≼ I`, in the sense of THIS file's hypotheses, at the specific rank
`n` of the truncated Weil form `QW_λ`; that identification of the analytic object with a finite
symmetric matrix is not attempted here). What this file discharges is the **generic mathematics**
the docstring named as missing — "a form-order domination `T_n ≼ ρ_n · A` plus a min–max step" —
as a reusable, hypothesis-free-of-any-specific-operator theorem: `relClose_eigenvalues` (or its
literal-∀k form `relClose_minmaxEig_forall`) is now available to instantiate against any concrete
`A`, `B` satisfying its four hypotheses, closing exactly the gap the docstring pointed at.

## Tier

Theorem-grade for every declaration below: `#print axioms` on every public theorem returns the
pure trio (`propext, Classical.choice, Quot.sound`), audited via `lean_verify` file-by-file; there
is no `sorry`, no `axiom`, and no `by decide` anywhere in this file (checked by direct grep, zero
hits). Zero named hypotheses are carried on the final theorems — the build ladder in the task brief
reached M4 (full assembly) with M1 (monotonicity) and M3 (the complement law) both landing as
short, self-contained builds rather than the anticipated heavy lifts; the actual heavy lift turned
out to be the Courant–Fischer identification (`minmaxEig_eq_eigenvalues`), which the ladder had
filed under M1/M5 jointly. Additive only: no existing file is touched, `RiemannHypothesis.lean` is
deliberately not edited, and nothing here is committed (the dispatching session audits and commits).
-/

namespace RiemannHypothesis.SpectralBridge

open RiemannHypothesis.PinningLemma
open scoped InnerProductSpace Pointwise

/-- The ambient rank-`n` real inner product space: `ℝ^n` realized as `EuclideanSpace`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## Part A — the Rayleigh quotient and the Courant–Fischer max–min value -/

/-- The Rayleigh quotient of `T` at `x`. -/
noncomputable def rq (T : Vec n →ₗ[ℝ] Vec n) (x : Vec n) : ℝ := ⟪x, T x⟫_ℝ / ‖x‖ ^ 2

/-- The infimum of the Rayleigh quotient of `T` over the nonzero vectors of a subspace `V`. -/
noncomputable def infRQ (T : Vec n →ₗ[ℝ] Vec n) (V : Submodule ℝ (Vec n)) : ℝ :=
  sInf {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x}

/-- **The Courant–Fischer max–min value.** -/
noncomputable def minmaxEig (T : Vec n →ₗ[ℝ] Vec n) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ T V}

/-! ## Part B — boundedness -/

theorem rq_nonneg {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) {x : Vec n} (_hx : x ≠ 0) :
    0 ≤ rq T x :=
  div_nonneg (h0 x) (sq_nonneg _)

theorem rq_le_one {T : Vec n →ₗ[ℝ] Vec n} (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) {x : Vec n}
    (hx : x ≠ 0) : rq T x ≤ 1 := by
  have hxpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [rq, div_le_one hxpos, ← real_inner_self_eq_norm_sq]
  exact h1 x

/-- A general (not necessarily unit) upper bound on the Rayleigh quotient. -/
theorem rq_le_const {T : Vec n →ₗ[ℝ] Vec n} {Mc : ℝ} (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ Mc * ⟪x, x⟫_ℝ)
    {x : Vec n} (hx : x ≠ 0) : rq T x ≤ Mc := by
  have hxpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [rq, div_le_iff₀ hxpos, ← real_inner_self_eq_norm_sq]
  exact h1 x

theorem infRQ_set_bddBelow {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (V : Submodule ℝ (Vec n)) :
    BddBelow {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} :=
  ⟨0, by rintro q ⟨x, -, hx, rfl⟩; exact rq_nonneg h0 hx⟩

theorem infRQ_set_bddAbove {T : Vec n →ₗ[ℝ] Vec n} (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (V : Submodule ℝ (Vec n)) :
    BddAbove {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} :=
  ⟨1, by rintro q ⟨x, -, hx, rfl⟩; exact rq_le_one h1 hx⟩

theorem infRQ_nonneg {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (V : Submodule ℝ (Vec n)) :
    0 ≤ infRQ T V := by
  rcases Set.eq_empty_or_nonempty {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} with he | hne
  · rw [infRQ, he, Real.sInf_empty]
  · exact le_csInf hne (by rintro q ⟨x, -, hx, rfl⟩; exact rq_nonneg h0 hx)

theorem infRQ_le_one {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) (V : Submodule ℝ (Vec n)) : infRQ T V ≤ 1 := by
  rcases Set.eq_empty_or_nonempty {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} with he | hne
  · rw [infRQ, he, Real.sInf_empty]; norm_num
  · obtain ⟨q, x, hxV, hx, rfl⟩ := hne
    exact (csInf_le (infRQ_set_bddBelow h0 V) ⟨x, hxV, hx, rfl⟩).trans (rq_le_one h1 hx)

/-- A general (not necessarily unit) upper bound on `infRQ`. -/
theorem infRQ_le_const {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) {Mc : ℝ}
    (hMc0 : 0 ≤ Mc) (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ Mc * ⟪x, x⟫_ℝ) (V : Submodule ℝ (Vec n)) :
    infRQ T V ≤ Mc := by
  rcases Set.eq_empty_or_nonempty {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} with he | hne
  · rw [infRQ, he, Real.sInf_empty]; exact hMc0
  · obtain ⟨q, x, hxV, hx, rfl⟩ := hne
    exact (csInf_le (infRQ_set_bddBelow h0 V) ⟨x, hxV, hx, rfl⟩).trans (rq_le_const h1 hx)

/-- The infimum-Rayleigh-quotient value is achieved (`csInf_le`) at any nonzero vector of `V`. -/
theorem infRQ_le {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) {V : Submodule ℝ (Vec n)}
    {x : Vec n} (hxV : x ∈ V) (hx : x ≠ 0) : infRQ T V ≤ rq T x :=
  csInf_le (infRQ_set_bddBelow h0 V) ⟨x, hxV, hx, rfl⟩

/-- A uniform lower bound on the Rayleigh quotient over the nonzero vectors of `V` lower-bounds
`infRQ T V`, provided `V` is nontrivial. -/
theorem le_infRQ {T : Vec n →ₗ[ℝ] Vec n} {V : Submodule ℝ (Vec n)}
    (hV : ∃ x : Vec n, x ∈ V ∧ x ≠ 0) {m : ℝ} (hm : ∀ x ∈ V, x ≠ 0 → m ≤ rq T x) :
    m ≤ infRQ T V := by
  obtain ⟨x0, hx0V, hx0⟩ := hV
  exact le_csInf ⟨rq T x0, x0, hx0V, hx0, rfl⟩ (by rintro q ⟨x, hxV, hx, rfl⟩; exact hm x hxV hx)

/-! ## Part C — witness subspaces spanned by a sub-family of an orthonormal basis -/

/-- The span of the image of a finset `S` under an orthonormal basis `b` has finrank `S.card`. -/
theorem finrank_span_image_eq_card (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (S : Finset (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ (b '' (S : Set (Fin n)))) = S.card := by
  have hli0 : LinearIndependent ℝ (⇑b) := by
    have h := b.toBasis.linearIndependent
    rwa [OrthonormalBasis.coe_toBasis] at h
  have hli : LinearIndependent ℝ (⇑b ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n)) :=
    hli0.comp Subtype.val Subtype.coe_injective
  have hrange : Set.range (⇑b ∘ (Subtype.val : ↥(S : Set (Fin n)) → Fin n))
      = b '' (S : Set (Fin n)) := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [← hrange, finrank_span_eq_card hli]
  exact Fintype.card_coe S

theorem exists_nonzero_mem_of_finrank_pos {V : Submodule ℝ (Vec n)}
    (h : 0 < Module.finrank ℝ V) : ∃ x : Vec n, x ∈ V ∧ x ≠ 0 := by
  have : Nontrivial V := Module.finrank_pos_iff.mp h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact ⟨(x : Vec n), x.2, by simpa [Submodule.mk_eq_zero] using hx⟩

/-- A witness `(k+1)`-dimensional subspace exists whenever `k + 1 ≤ n`. -/
theorem exists_submodule_finrank_eq (b : OrthonormalBasis (Fin n) ℝ (Vec n)) {k : ℕ}
    (hk : k + 1 ≤ n) : ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 := by
  refine ⟨Submodule.span ℝ (b '' ((Finset.univ.map (Fin.castLEEmb hk)) : Set (Fin n))), ?_⟩
  rw [finrank_span_image_eq_card, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem no_submodule_finrank_eq_of_gt (V : Submodule ℝ (Vec n)) (hn : Module.finrank ℝ (Vec n) = n)
    {k : ℕ} (hk : n < k + 1) : Module.finrank ℝ V ≠ k + 1 := by
  intro he
  have := Submodule.finrank_le V
  rw [he, hn] at this
  omega

/-! ## Part D — monotonicity and the scalar law for `minmaxEig` -/

theorem infRQ_mono {A C : Vec n →ₗ[ℝ] Vec n} (h : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, C x⟫_ℝ)
    (h0A : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {V : Submodule ℝ (Vec n)} (hV : 0 < Module.finrank ℝ V) :
    infRQ A V ≤ infRQ C V := by
  obtain ⟨x0, hx0V, hx0⟩ := exists_nonzero_mem_of_finrank_pos hV
  refine le_infRQ ⟨x0, hx0V, hx0⟩ (fun x hxV hx => ?_)
  calc infRQ A V ≤ rq A x := infRQ_le h0A hxV hx
    _ ≤ rq C x := by unfold rq; gcongr; exact h x

theorem minmaxEig_mono {A C : Vec n →ₗ[ℝ] Vec n} (hn : Module.finrank ℝ (Vec n) = n)
    (h : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, C x⟫_ℝ) (h0A : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (h0C : ∀ x, 0 ≤ ⟪x, C x⟫_ℝ)
    {Mc : ℝ} (hMc0 : 0 ≤ Mc) (hMcC : ∀ x, ⟪x, C x⟫_ℝ ≤ Mc * ⟪x, x⟫_ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (k : ℕ) :
    minmaxEig A k ≤ minmaxEig C k := by
  by_cases hk : k + 1 ≤ n
  · obtain ⟨V0, hV0⟩ := exists_submodule_finrank_eq b hk
    have hbdd : BddAbove {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1
        ∧ r = infRQ C V} := ⟨Mc, by rintro r ⟨V, -, rfl⟩; exact infRQ_le_const h0C hMc0 hMcC V⟩
    refine csSup_le ⟨infRQ A V0, V0, hV0, rfl⟩ ?_
    rintro r ⟨V, hV, rfl⟩
    calc infRQ A V ≤ infRQ C V := infRQ_mono h h0A (by omega)
      _ ≤ sSup {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ C V} :=
          le_csSup hbdd ⟨V, hV, rfl⟩
  · have hSA : {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ A V}
        = ∅ := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, -⟩
      exact no_submodule_finrank_eq_of_gt V hn (by omega) hV
    have hSC : {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ C V}
        = ∅ := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, -⟩
      exact no_submodule_finrank_eq_of_gt V hn (by omega) hV
    rw [minmaxEig, minmaxEig, hSA, hSC]

/-! ## Part E — the scalar law -/

theorem rq_smul (T : Vec n →ₗ[ℝ] Vec n) (c : ℝ) (x : Vec n) : rq (c • T) x = c * rq T x := by
  simp [rq, real_inner_smul_right, mul_div_assoc]

theorem infRQ_smul {T : Vec n →ₗ[ℝ] Vec n} {c : ℝ} (hc : 0 ≤ c) (V : Submodule ℝ (Vec n)) :
    infRQ (c • T) V = c * infRQ T V := by
  have himg : {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq (c • T) x}
      = c • {q : ℝ | ∃ x : Vec n, x ∈ V ∧ x ≠ 0 ∧ q = rq T x} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨x, hxV, hx, rfl⟩
      exact ⟨rq T x, ⟨x, hxV, hx, rfl⟩, by rw [smul_eq_mul, rq_smul]⟩
    · rintro ⟨q', ⟨x, hxV, hx, rfl⟩, rfl⟩
      exact ⟨x, hxV, hx, by rw [smul_eq_mul, rq_smul]⟩
  rw [infRQ, himg, Real.sInf_smul_of_nonneg hc]
  rfl

theorem minmaxEig_smul {T : Vec n →ₗ[ℝ] Vec n} {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    minmaxEig (c • T) k = c * minmaxEig T k := by
  have himg : {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1
        ∧ r = infRQ (c • T) V}
      = c • {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ T V} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨V, hV, rfl⟩
      exact ⟨infRQ T V, ⟨V, hV, rfl⟩, by rw [smul_eq_mul, infRQ_smul hc]⟩
    · rintro ⟨r', ⟨V, hV, rfl⟩, rfl⟩
      exact ⟨V, hV, by rw [smul_eq_mul, infRQ_smul hc]⟩
  rw [minmaxEig, himg, Real.sSup_smul_of_nonneg hc]
  rfl

/-! ## Part F — the coordinate-diagonal action of an eigenbasis -/

/-- If `T` acts diagonally on the orthonormal basis `b` with eigenvalue list `g`, then it acts
diagonally on `b`'s coordinates too. -/
theorem coordDiag {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ)
    (hg : ∀ i, T (b i) = g i • b i) (x : Vec n) (i : Fin n) :
    b.repr (T x) i = g i * b.repr x i := by
  classical
  have hTx : T x = ∑ j, (b.repr x j * g j) • b j := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hg j, smul_smul, mul_comm]
  rw [hTx, map_sum]
  simp [OrthonormalBasis.repr_self, Pi.single_apply, Finset.sum_ite_eq, mul_comm]

/-- The real inner product of `x, y` is the coordinate dot product in any orthonormal basis. -/
theorem inner_eq_sum_repr (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (x y : Vec n) :
    ⟪x, y⟫_ℝ = ∑ i, b.repr x i * b.repr y i := by
  rw [← b.repr.inner_map_map x y, PiLp.inner_apply]
  simp [mul_comm]

/-- Parseval: the squared norm is the sum of squared coordinates. -/
theorem norm_sq_eq_sum_sq (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (x : Vec n) :
    ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_repr b]
  simp [sq]

/-- **The diagonal quadratic form.** If `T` acts diagonally on `b` with eigenvalue list `g`,
its quadratic form is the weighted sum of squared coordinates. -/
theorem inner_apply_eq_sum_sq {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (x : Vec n) :
    ⟪x, T x⟫_ℝ = ∑ i, g i * (b.repr x i) ^ 2 := by
  rw [inner_eq_sum_repr b x (T x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDiag b g hg]
  ring

/-! ## Part G — the coordinate support of a span -/

/-- A vector in the span of a sub-family `b '' S` of an orthonormal basis has vanishing
coordinates off `S`. -/
theorem repr_eq_zero_of_mem_span {b : OrthonormalBasis (Fin n) ℝ (Vec n)} {S : Finset (Fin n)}
    {x : Vec n} (hx : x ∈ Submodule.span ℝ (b '' (S : Set (Fin n)))) {i : Fin n} (hi : i ∉ S) :
    b.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hjS, rfl⟩ := hy
    have hji : i ≠ j := by rintro rfl; exact hi hjS
    simp [OrthonormalBasis.repr_self, EuclideanSpace.single_apply, hji]
  | zero => simp
  | add y z _ _ hpy hpz => simp [hpy, hpz]
  | smul a y _ hpy => simp [hpy]

/-! ## Part H — the weighted-average Rayleigh bound -/

theorem rq_ge_of_support {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) {S : Finset (Fin n)} {m : ℝ}
    (hm : ∀ i ∈ S, m ≤ g i) {x : Vec n} (hx : x ≠ 0)
    (hsupp : ∀ i, i ∉ S → b.repr x i = 0) : m ≤ rq T x := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [rq, le_div_iff₀ hpos, inner_apply_eq_sum_sq b g hg, norm_sq_eq_sum_sq b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_right (hm i hi) (sq_nonneg _)
  · simp [hsupp i hi]

theorem rq_le_of_support {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) {S : Finset (Fin n)} {M : ℝ}
    (hM : ∀ i ∈ S, g i ≤ M) {x : Vec n} (hx : x ≠ 0)
    (hsupp : ∀ i, i ∉ S → b.repr x i = 0) : rq T x ≤ M := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [rq, div_le_iff₀ hpos, inner_apply_eq_sum_sq b g hg, norm_sq_eq_sum_sq b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_right (hM i hi) (sq_nonneg _)
  · simp [hsupp i hi]

/-! ## Part I — the witness lower bound -/

theorem minmaxEig_set_bddAbove {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) (k : ℕ) :
    BddAbove {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1 ∧ r = infRQ T V} :=
  ⟨1, by rintro r ⟨V, -, rfl⟩; exact infRQ_le_one h0 h1 V⟩

/-- **The witness lower bound.** If `T` acts diagonally on `b` with eigenvalue list `g`, and `S`
is a finset of size `k+1` on which `g ≥ m`, then `span (b '' S)` witnesses `minmaxEig T k ≥ m`. -/
theorem le_minmaxEig_of_finset {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) {S : Finset (Fin n)} {k : ℕ}
    (hS : S.card = k + 1) {m : ℝ} (hm : ∀ i ∈ S, m ≤ g i) : m ≤ minmaxEig T k := by
  have hVfr : Module.finrank ℝ (Submodule.span ℝ (b '' (S : Set (Fin n)))) = k + 1 := by
    rw [finrank_span_image_eq_card, hS]
  have hVne : 0 < Module.finrank ℝ (Submodule.span ℝ (b '' (S : Set (Fin n)))) := by omega
  obtain ⟨x0, hx0V, hx0⟩ := exists_nonzero_mem_of_finrank_pos hVne
  have hle : m ≤ infRQ T (Submodule.span ℝ (b '' (S : Set (Fin n)))) :=
    le_infRQ ⟨x0, hx0V, hx0⟩ (fun x hxV hx =>
      rq_ge_of_support b g hg hm hx (fun i hi => repr_eq_zero_of_mem_span hxV hi))
  exact hle.trans (le_csSup (minmaxEig_set_bddAbove h0 h1 k) ⟨_, hVfr, rfl⟩)

/-! ## Part J — the pigeonhole upper bound -/

/-- **The pigeonhole upper bound.** If `T` acts diagonally on `b` with eigenvalue list `g`, `S` is
a finset with `n ≤ k + S.card`, and `g ≤ M` on `S`, then any `(k+1)`-dimensional subspace meets
`span (b '' S)` nontrivially (dimension count), forcing `minmaxEig T k ≤ M`. -/
theorem minmaxEig_le_of_finset {T : Vec n →ₗ[ℝ] Vec n} (hn : Module.finrank ℝ (Vec n) = n)
    (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ)
    (hg : ∀ i, T (b i) = g i • b i) {S : Finset (Fin n)} {k : ℕ} (hkn : k + 1 ≤ n)
    (hS : n ≤ k + S.card) {M : ℝ} (hM : ∀ i ∈ S, g i ≤ M) : minmaxEig T k ≤ M := by
  obtain ⟨V0, hV0⟩ := exists_submodule_finrank_eq b hkn
  refine csSup_le ⟨infRQ T V0, V0, hV0, rfl⟩ ?_
  rintro r ⟨V, hV, rfl⟩
  set W := Submodule.span ℝ (b '' (S : Set (Fin n))) with hWdef
  have hWfr : Module.finrank ℝ W = S.card := finrank_span_image_eq_card b S
  have hle : Module.finrank ℝ ↥(V ⊔ W) ≤ n := by
    have := Submodule.finrank_le (V ⊔ W); rwa [hn] at this
  have heq := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinter : 0 < Module.finrank ℝ ↥(V ⊓ W) := by omega
  obtain ⟨x, hxVW, hx0⟩ := exists_nonzero_mem_of_finrank_pos hinter
  obtain ⟨hxV, hxW⟩ := Submodule.mem_inf.mp hxVW
  calc infRQ T V ≤ rq T x := infRQ_le h0 hxV hx0
    _ ≤ M := rq_le_of_support b g hg hM hx0 (fun i hi => repr_eq_zero_of_mem_span hxW hi)

/-! ## Part K — the Courant–Fischer identification -/

/-- **The identification.** For a self-adjoint `T` bounded between `0` and `I`, the Courant–
Fischer max–min value agrees with Mathlib's own sorted eigenvalue list at every valid index. -/
theorem minmaxEig_eq_eigenvalues {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hn : Module.finrank ℝ (Vec n) = n) (k : Fin n) :
    minmaxEig T k.val = hT.eigenvalues hn k := by
  have hg : ∀ i, T (hT.eigenvectorBasis hn i) = hT.eigenvalues hn i • hT.eigenvectorBasis hn i :=
    hT.apply_eigenvectorBasis hn
  have hanti : Antitone (hT.eigenvalues hn) := hT.eigenvalues_antitone hn
  have hkn : k.val + 1 ≤ n := k.isLt
  refine le_antisymm ?_ ?_
  · have hScard : (Finset.Ici k).card = n - k.val := Fin.card_Ici k
    have hS : n ≤ k.val + (Finset.Ici k).card := by rw [hScard]; omega
    exact minmaxEig_le_of_finset hn h0 (hT.eigenvectorBasis hn) (hT.eigenvalues hn) hg hkn hS
      (fun i hi => hanti (Finset.mem_Ici.mp hi))
  · exact le_minmaxEig_of_finset h0 h1 (hT.eigenvectorBasis hn) (hT.eigenvalues hn) hg
      (S := Finset.Iic k) (Fin.card_Iic k) (fun i hi => hanti (Finset.mem_Iic.mp hi))

/-! ## Part L — the complement law -/

/-- **The complement law.** `I - A`'s Courant–Fischer value at index `j` is `1` minus `A`'s
Mathlib-sorted eigenvalue at the reversed index — the index-flip is the actual Courant–Fischer
duality content, obtained here by reusing `A`'s own eigenbasis with the two witness/pigeonhole
finsets swapped, rather than by identifying `I - A`'s own Mathlib eigenvalue list. -/
theorem minmaxEig_complement {A : Vec n →ₗ[ℝ] Vec n} (hA : A.IsSymmetric)
    (h0 : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (h1 : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hn : Module.finrank ℝ (Vec n) = n) (j : Fin n) :
    minmaxEig ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - A) j.val = 1 - hA.eigenvalues hn j.rev := by
  set S : Vec n →ₗ[ℝ] Vec n := (LinearMap.id : Vec n →ₗ[ℝ] Vec n) - A with hSdef
  set b := hA.eigenvectorBasis hn with hbdef
  set e := hA.eigenvalues hn with hedef
  have hgA : ∀ i, A (b i) = e i • b i := hA.apply_eigenvectorBasis hn
  have hg : ∀ i, S (b i) = (1 - e i) • b i := by
    intro i
    rw [hSdef, LinearMap.sub_apply, LinearMap.id_apply, hgA i, sub_smul, one_smul]
  have hanti : Antitone e := hA.eigenvalues_antitone hn
  have hmono : Monotone (fun i => 1 - e i) := fun i i' hii' => by
    have := hanti hii'; simp only; linarith
  have h0' : ∀ x, 0 ≤ ⟪x, S x⟫_ℝ := by
    intro x
    rw [hSdef, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    linarith [h1 x]
  have h1' : ∀ x, ⟪x, S x⟫_ℝ ≤ ⟪x, x⟫_ℝ := by
    intro x
    rw [hSdef, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    linarith [h0 x]
  have hjn : j.val + 1 ≤ n := j.isLt
  have hvalrev : j.rev.val = n - (j.val + 1) := Fin.val_rev j
  refine le_antisymm ?_ ?_
  · have hScard : (Finset.Iic j.rev).card = j.rev.val + 1 := Fin.card_Iic j.rev
    have hS : n ≤ j.val + (Finset.Iic j.rev).card := by rw [hScard]; omega
    exact minmaxEig_le_of_finset hn h0' b (fun i => 1 - e i) hg hjn hS
      (fun i hi => hmono (Finset.mem_Iic.mp hi))
  · have hScard : (Finset.Ici j.rev).card = n - j.rev.val := Fin.card_Ici j.rev
    have hSc : (Finset.Ici j.rev).card = j.val + 1 := by rw [hScard]; omega
    exact le_minmaxEig_of_finset h0' h1' b (fun i => 1 - e i) hg
      (S := Finset.Ici j.rev) hSc (fun i hi => hmono (Finset.mem_Ici.mp hi))

/-! ## Part M — the composed relative bound -/

/-- **The relative form-order bound, composed.** If `⟪x,Ax⟫ ≤ (1+ρ)⟪x,Bx⟫` for all `x`, then the
Courant–Fischer values obey the same relative bound at every index. This is `minmaxEig_mono`
composed with `minmaxEig_smul` — the tool the four `RelClose` clauses are each an instance of. -/
theorem minmaxEig_le_one_add_rho_mul {A B : Vec n →ₗ[ℝ] Vec n} (hn : Module.finrank ℝ (Vec n) = n)
    (h0A : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (h0B : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (h1B : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ x, ⟪x, A x⟫_ℝ ≤ (1 + ρ) * ⟪x, B x⟫_ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (k : ℕ) :
    minmaxEig A k ≤ (1 + ρ) * minmaxEig B k := by
  have hρ1 : (0 : ℝ) ≤ 1 + ρ := by linarith
  have hC : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, ((1 + ρ) • B) x⟫_ℝ := by
    intro x; rw [LinearMap.smul_apply, real_inner_smul_right]; exact h x
  have h0C : ∀ x, 0 ≤ ⟪x, ((1 + ρ) • B) x⟫_ℝ := by
    intro x; rw [LinearMap.smul_apply, real_inner_smul_right]; exact mul_nonneg hρ1 (h0B x)
  have hMcC : ∀ x, ⟪x, ((1 + ρ) • B) x⟫_ℝ ≤ (1 + ρ) * ⟪x, x⟫_ℝ := by
    intro x; rw [LinearMap.smul_apply, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h1B x) hρ1
  have hstep := minmaxEig_mono hn hC h0A h0C hρ1 hMcC b k
  rwa [minmaxEig_smul hρ1] at hstep

/-! ## Part N — the assembly -/

theorem compl_apply (T : Vec n →ₗ[ℝ] Vec n) (x : Vec n) :
    ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - T) x⟫_ℝ = ⟪x, x⟫_ℝ - ⟪x, T x⟫_ℝ := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]

theorem compl_nonneg {T : Vec n →ₗ[ℝ] Vec n} (h1 : ∀ x, ⟪x, T x⟫_ℝ ≤ ⟪x, x⟫_ℝ) :
    ∀ x, 0 ≤ ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - T) x⟫_ℝ := fun x => by
  rw [compl_apply]; linarith [h1 x]

theorem compl_le_one {T : Vec n →ₗ[ℝ] Vec n} (h0 : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) :
    ∀ x, ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - T) x⟫_ℝ ≤ ⟪x, x⟫_ℝ := fun x => by
  rw [compl_apply]; linarith [h0 x]

/-- **THE SPECTRAL BRIDGE.** Given symmetric `A, B` with `0 ≼ A ≼ I` and `0 ≼ B ≼ I` (as
quadratic forms) and the four form-order `RelClose`-shaped inequalities, the Mathlib-sorted
eigenvalue sequences of `A` and `B` are `RelClose ρ` at every index. -/
theorem relClose_eigenvalues {A B : Vec n →ₗ[ℝ] Vec n} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA0 : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (hA1 : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hB0 : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (hB1 : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ x, ⟪x, A x⟫_ℝ ≤ (1 + ρ) * ⟪x, B x⟫_ℝ)
    (h2 : ∀ x, ⟪x, B x⟫_ℝ ≤ (1 + ρ) * ⟪x, A x⟫_ℝ)
    (h3 : ∀ x, ⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ ≤ (1 + ρ) * (⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ))
    (h4 : ∀ x, ⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ ≤ (1 + ρ) * (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ))
    (hn : Module.finrank ℝ (Vec n) = n) (k : Fin n) :
    RelClose ρ (hA.eigenvalues hn k) (hB.eigenvalues hn k) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hbdef
  have hEA : minmaxEig A k.val = hA.eigenvalues hn k := minmaxEig_eq_eigenvalues hA hA0 hA1 hn k
  have hEB : minmaxEig B k.val = hB.eigenvalues hn k := minmaxEig_eq_eigenvalues hB hB0 hB1 hn k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep := minmaxEig_le_one_add_rho_mul hn hA0 hB0 hB1 hρ h1 b k.val
    rwa [hEA, hEB] at hstep
  · have hstep := minmaxEig_le_one_add_rho_mul hn hB0 hA0 hA1 hρ h2 b k.val
    rwa [hEB, hEA] at hstep
  · have h3' : ∀ x, ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - A) x⟫_ℝ
        ≤ (1 + ρ) * ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - B) x⟫_ℝ := by
      intro x; rw [compl_apply, compl_apply]; exact h3 x
    have hstep := minmaxEig_le_one_add_rho_mul hn (compl_nonneg hA1) (compl_nonneg hB1)
      (compl_le_one hB0) hρ h3' b k.rev.val
    have hCA := minmaxEig_complement hA hA0 hA1 hn k.rev
    have hCB := minmaxEig_complement hB hB0 hB1 hn k.rev
    rw [Fin.rev_rev] at hCA hCB
    rwa [hCA, hCB] at hstep
  · have h4' : ∀ x, ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - B) x⟫_ℝ
        ≤ (1 + ρ) * ⟪x, ((LinearMap.id : Vec n →ₗ[ℝ] Vec n) - A) x⟫_ℝ := by
      intro x; rw [compl_apply, compl_apply]; exact h4 x
    have hstep := minmaxEig_le_one_add_rho_mul hn (compl_nonneg hB1) (compl_nonneg hA1)
      (compl_le_one hA0) hρ h4' b k.rev.val
    have hCA := minmaxEig_complement hA hA0 hA1 hn k.rev
    have hCB := minmaxEig_complement hB hB0 hB1 hn k.rev
    rw [Fin.rev_rev] at hCA hCB
    rwa [hCA, hCB] at hstep

/-- **THE SPECTRAL BRIDGE, EVERY `k : ℕ` LITERALLY.** For `k < n` this is `relClose_eigenvalues`
transported through the identification; for `k ≥ n` both `minmaxEig` values are the junk `0`
(`sSup ∅`, no `(k+1)`-dimensional subspace exists) and `RelClose ρ 0 0` holds outright since
`ρ ≥ 0`. -/
theorem relClose_minmaxEig_forall {A B : Vec n →ₗ[ℝ] Vec n} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hA0 : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (hA1 : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hB0 : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (hB1 : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ x, ⟪x, A x⟫_ℝ ≤ (1 + ρ) * ⟪x, B x⟫_ℝ)
    (h2 : ∀ x, ⟪x, B x⟫_ℝ ≤ (1 + ρ) * ⟪x, A x⟫_ℝ)
    (h3 : ∀ x, ⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ ≤ (1 + ρ) * (⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ))
    (h4 : ∀ x, ⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ ≤ (1 + ρ) * (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ))
    (hn : Module.finrank ℝ (Vec n) = n) (k : ℕ) :
    RelClose ρ (minmaxEig A k) (minmaxEig B k) := by
  by_cases hk : k < n
  · have hEA : minmaxEig A k = hA.eigenvalues hn ⟨k, hk⟩ :=
      minmaxEig_eq_eigenvalues hA hA0 hA1 hn ⟨k, hk⟩
    have hEB : minmaxEig B k = hB.eigenvalues hn ⟨k, hk⟩ :=
      minmaxEig_eq_eigenvalues hB hB0 hB1 hn ⟨k, hk⟩
    rw [hEA, hEB]
    exact relClose_eigenvalues hA hB hA0 hA1 hB0 hB1 hρ h1 h2 h3 h4 hn ⟨k, hk⟩
  · have hA0eq : minmaxEig A k = 0 := by
      have hSA : {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1
          ∧ r = infRQ A V} = ∅ := by
        ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V, hV, -⟩
        exact no_submodule_finrank_eq_of_gt V hn (by omega) hV
      rw [minmaxEig, hSA, Real.sSup_empty]
    have hB0eq : minmaxEig B k = 0 := by
      have hSB : {r : ℝ | ∃ V : Submodule ℝ (Vec n), Module.finrank ℝ V = k + 1
          ∧ r = infRQ B V} = ∅ := by
        ext r; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V, hV, -⟩
        exact no_submodule_finrank_eq_of_gt V hn (by omega) hV
      rw [minmaxEig, hSB, Real.sSup_empty]
    rw [hA0eq, hB0eq]
    exact ⟨by simp, by simp, by simpa using hρ, by simpa using hρ⟩

end RiemannHypothesis.SpectralBridge
