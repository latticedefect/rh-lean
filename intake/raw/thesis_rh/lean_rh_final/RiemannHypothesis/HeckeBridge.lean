import RiemannHypothesis.SpectralBridge
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# `HeckeBridge` — the four-from-one reduction, and the exact commuting (Hecke) shortcut

`SpectralBridge.relClose_eigenvalues` (line 549) is the target `relClose_eigenvalues_of_teeth`
would need to instantiate: it takes symmetric `A, B` with `0 ≼ A ≼ I`, `0 ≼ B ≼ I`, and **four**
form-order inequalities (mirroring `PinningLemma.RelClose`'s four clauses), and returns
`RelClose ρ` at every Mathlib-sorted eigenvalue index. An analytic tooth bound — an absolute
estimate on `|⟪x,(B−A)x⟫|` — produces ONE inequality, not four. This file supplies the missing
translation, in two registers:

* **Part A** — the general register. ONE relative perturbation bound (`|⟪x,Bx⟫−⟪x,Ax⟫| ≤
  δ·min(⟪x,Ax⟫, ⟪x,x⟫−⟪x,Ax⟫)`, the natural two-sided "tooth is small against both the value
  and its headroom to the ceiling" estimate) is shown to imply all four of `relClose_eigenvalues`'s
  hypotheses, with the exact constant `ρ = δ/(1−δ)` (no `O(·)`), then composed with
  `SpectralBridge.relClose_eigenvalues` itself (not reproved) into one corollary.
* **Part B** — the commuting (Hecke) register. When the perturbation `B` **commutes** with `A`,
  Courant–Fischer is not needed at all: `B` preserves every eigenspace of `A` (`Commute` ⟹
  invariance, a four-line consequence of Mathlib's generalized-eigenspace `MapsTo` lemma), and on
  a genuine joint eigenvector the two quadratic forms `⟪v,Av⟫`, `⟪v,Bv⟫` are not sandwiched by a
  witness/pigeonhole argument, they are **exactly** `μ‖v‖²` and `ν‖v‖²` — so Part A's own scalar
  lemma, fed the *exact* values instead of the *bounded* ones, delivers `RelClose` with NO
  complement-index dance, no orthonormal basis, no dimension count.

## The rebuild rule, discharged (terms shown, all three corpora)

**Vendored `SpherePacking/`** (829 `.lean` files), grepped under mathematical names: `tooth` — 0
hits; `Hecke` — 0 hits; `Eichler` — 0 hits; `jointEigen`/`JointEigen` — 0 hits; `four-from-one` —
0 hits; `RelClose` — 0 hits; `Commute` — 10 hits, all in `Dim24/{MagicFunction,Inequalities,
Uniqueness,...}` and `CohnElkies/{EqualityCaseVanishing,LPBoundReindex,LPBoundSwapSums}.lean`,
every one confirmed by path to be ring/scalar commutativity inside a Laurent-coefficient or LP-sum
computation, not operator commutativity on an inner product space. **Confirmed absence**: no
tooth-bound reduction, no joint-eigenspace theory, no commuting-operator eigenvalue result
anywhere in the corpus.

**Mathlib** (`.lake/packages/mathlib/Mathlib/`), grepped the same way: `Hecke` — 2 hits
(`NumberTheory/ModularForms/Bounds.lean`, `NumberTheory/FLT/Basic.lean`), both about classical
Hecke *L*-function bounds, unrelated to operator perturbation theory; `JointEigenspace` (the
literal string) — 0 hits outside the file itself. **What Mathlib DOES carry, and what Part B
stands on**: `Mathlib/LinearAlgebra/Eigenspace/Basic.lean` —
`Module.End.mapsTo_genEigenspace_of_comm (h : Commute f g) (μ) (k) : MapsTo g (f.genEigenspace μ k)
(f.genEigenspace μ k)` (4 hits: the definition site plus its three call sites in
`Semisimple.lean`, `Triangularizable.lean`, and `JointEigenspace.lean` itself) and
`Module.End.mem_eigenspace_iff : x ∈ f.eigenspace μ ↔ f x = μ • x`; `Mathlib/Analysis/
InnerProductSpace/JointEigenspace.lean` — `LinearMap.IsSymmetric.directSum_isInternal_of_commute`
(1 hit, the def site) and `.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute` (1 hit, the def
site): in finite dimensions a commuting symmetric pair's joint eigenspaces exhaust the whole
space — cited in Part B's docstring as the standing existence guarantee for the Hecke setting,
**not reproved, not invoked as a term** (Part B's theorems need only the single-block invariance
fact, not the full internal-direct-sum decomposition). `Module.End.eigenspace`'s definitional
unfolding (`f.genEigenspace μ 1`) and `mem_eigenspace_iff` are the only other Mathlib facts used.

**The third corpus** (`ClassicalRH/` incl. `Confluence/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` under `lean_rh_final`, per the 2026-08-31 rule): `Commute` — **0 hits,
tree-wide**. No file in this entire RH development has ever invoked Mathlib's operator-commutativity
predicate; Part B is new territory in this tree, not a rebuild. `RelClose` — 4 hits
(`PinningLemma.lean`, its def site; `SpectralBridge.lean`, `CombBound.lean`, `PinningWire.lean`,
all consumers), all read, none defining or reducing the tooth-bound-to-four-hypotheses gap this
file closes. `tooth` — 19 hits (the `PinningLemma`/`CombBound`/`SpectralBridge`/`Payment*` lane,
already read); `Hecke` — 23 hits and `Eichler` — 45 hits, concentrated in `ClassicalRH/Routes/
HeckeOperator.lean` (read whole) and its siblings (`CascadeHecke.lean`, `DelignePSD167.lean`,
`WeilExplicit.lean`, `Confluence/EichlerMetric.lean`, ...) — a **separate, axiom-carrying route**
to RH (Eichler–Selberg trace formula, Jacquet–Langlands, and Ihara-zeta nonvanishing, each stated
as an `axiom`) that names exactly the objects Part B's docstring points at as the intended
consumer (`heckeOperator`, `brandtEndomorphism`, the Jacquet–Langlands identification of Hecke
eigenvalues with Brandt-matrix eigenvalues) but carries its own axioms throughout and is **not
imported, not stood on, and not depended on anywhere below** — it is cited in prose only, exactly
as the task specifies ("Eichler; cited prose only"). `CombBound.lean`'s own header (§"What is NOT
proved") names the gap this file answers verbatim: *"deducing [`RelClose`] from an absolute bound
on `|tooth n g|` needs a form-order domination `T_n ≼ ρ_n · A` plus a min–max step"* — `SpectralBridge`
supplied the min–max step generically; this file supplies the form-order domination itself, from
one natural analytic hypothesis, in both the general and the commuting register.

## Part A — the scalar core, and its two liftings

`relClose_four_of_tooth_bound` is pure real-number algebra: given `0 ≤ a ≤ s`, `0 ≤ δ < 1`, and
`|b − a| ≤ δ·min(a, s−a)`, all four of `RelClose`'s clauses hold for `(a,b)` against the ceiling
`s`, with `ρ = δ/(1−δ)` **exact** (not an upper bound on the true constant — the dictionary is
run explicitly via `le_div_iff₀`, no `O(·)` anywhere). The proof needs only `min_le_left`/
`min_le_right` to drop to the two one-sided bounds `|b−a| ≤ δa` and `|b−a| ≤ δ(s−a)`, and
`(1+δ)(1−δ) = 1 − δ² ≤ 1` for the two "wrong-direction" clauses (`clauses 2,4`).

`relClose_forms_of_tooth_bound` lifts this pointwise over `x : Vec n` with `a := ⟪x,Ax⟫_ℝ`,
`b := ⟪x,Bx⟫_ℝ`, `s := ⟪x,x⟫_ℝ`, producing the literal four `∀x` hypotheses `SpectralBridge.
relClose_eigenvalues` consumes. `relClose_eigenvalues_of_tooth_bound` is the one-line composition:
apply `SpectralBridge.relClose_eigenvalues` (not reproved) to those four forms. This is the shape
an analytic tooth bound `|tooth n g|` will plug into once such a bound is exhibited at the operator
level (not attempted here — see `CombBound.lean`'s own residual gap, unchanged by this file).

## Part B — the commuting shortcut, and what it adds over Part A

`mapsTo_eigenspace_of_commute` is the four-line invariance fact: `Commute A B` ⟹ `B` maps
`eigenspace A μ` into itself, a direct specialization of `Module.End.mapsTo_genEigenspace_of_comm`
at index `k = 1`. `block_tooth_bound_of_operator_tooth_bound` shows Part A's *global* operator
hypothesis, restricted to any single `A`-eigenspace, collapses to exactly the *local*, `A`-free
hypothesis `|⟪x,Bx⟫−μ⟪x,x⟫| ≤ δ⟪x,x⟫·min(μ,1−μ)` — the substitution `⟪x,Ax⟫ = μ⟪x,x⟫` is exact on
an eigenspace, not a sandwich. `relClose_of_block_tooth_bound` is the payoff: given that local
bound on the whole `μ`-eigenspace, **every** genuine joint eigenvector `v` in it (`Bv = ν•v`)
satisfies `RelClose (δ/(1−δ)) μ ν` — no Courant–Fischer, no orthonormal basis, no complement
sandwich, because a joint eigenvector realizes its Rayleigh quotient exactly rather than merely
bounding it. `relClose_of_joint_eigenvector_tooth_bound` is the same fact stated with Part A's own
operator-level hypothesis shape (rather than the pre-substituted block shape), to make the
"exactness, not sandwich" comparison against Part A syntactically explicit at the single-vector
level.

**What Part B adds over Part A, stated plainly**: (i) *exactness* — the four `RelClose` clauses
are read off a single scalar identity (`⟪v,Tv⟫ = c·‖v‖²` for an eigenvector), not derived from a
witness-subspace/pigeonhole sandwich; (ii) *weaker hypotheses* — neither `relClose_of_joint_
eigenvector_tooth_bound` nor `relClose_of_block_tooth_bound` needs `A` or `B` symmetric, needs
`0 ≼ A ≼ I` or `0 ≼ B ≼ I` globally, or needs an ambient orthonormal basis at all: only the single
joint eigenvalue `μ` need lie in `[0,1]`, and the bound need hold only on the one eigenspace in
play; (iii) *no complement sandwich* — Part A's clauses 3–4 require running the whole
witness/pigeonhole machinery a second time against `I − A`, `I − B` (`SpectralBridge` Part L/N);
Part B's `1 − μ` side falls out of the same one-line algebra as the `μ` side, for free.
**Intended consumer** (cited in prose only, per the corpus scan above, not imported): the
Brandt/Hecke carrier `ClassicalRH/Routes/HeckeOperator.lean`, where `A` would be a Brandt-type
operator and the "teeth" are Hecke operators `T_q` — classically *commuting* with each other and
with the ambient trace-form operator (Eichler's theory of Hecke operators on `S₂(Γ₀(p))`), so Part
B's exact route, not Part A's sandwich, is the one this future carrier would actually use.

**What is NOT attempted, so it cannot be laundered.** The task's stretch goal — extracting a
single `Fin n`-indexed orthonormal basis that is *simultaneously* Mathlib's own sorted eigenbasis
for `A` (`hA.eigenvectorBasis hn`) *and* diagonalizes `B`, so that a literal per-`k : Fin n`
`RelClose (hA.eigenvalues hn k) (hB.eigenvalues hn k)` statement (matching `SpectralBridge.
relClose_eigenvalues`'s own conclusion shape) could be produced for the commuting case — is
**not built here**. It needs, beyond `mapsTo_eigenspace_of_commute`: re-diagonalizing `B`
restricted to each `A`-eigenspace (Mathlib's spectral theorem applied a second time, inside a
submodule), assembling a global basis from the pieces, and reconciling **two independent sort
orders** (`A`'s own antitone order and `B`'s own antitone order need not agree on how the pieces
interleave) — genuine extra construction, not a corollary of what Part A already built. This is
exactly the honest fallback the task names: `relClose_of_block_tooth_bound` is the bridge on each
eigenspace block, stated over *whichever* joint eigenvalue `ν` a vector of that block realizes,
rather than over a pre-assigned Mathlib index `k`.

## Tier

Theorem-grade for every declaration below: `#print axioms` returns the pure trio (`propext,
Classical.choice, Quot.sound`) on every public theorem, audited via `lean_verify`; no `sorry`, no
`axiom`, no `by decide` anywhere in this file. Additive only: no existing file is touched,
`RiemannHypothesis.lean` is deliberately not edited, and nothing here is committed (the
dispatching session audits and commits).
-/

namespace RiemannHypothesis.HeckeBridge

open RiemannHypothesis.PinningLemma
open RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## Part A — the scalar four-from-one lemma -/

/-- **THE SCALAR FOUR-FROM-ONE LEMMA.** If `0 ≤ a ≤ s`, `0 ≤ δ < 1`, and `b` is within `δ` of `a`
*relative to the smaller of `a` and its headroom `s − a`* (the natural two-sided tooth bound),
then `(a,b)` against the ceiling `s` satisfies all four `RelClose`-shaped inequalities with the
**exact** constant `ρ = δ/(1 − δ)`. This is pure real-number algebra: no inner product space, no
operator, appears anywhere in the statement or proof. -/
theorem relClose_four_of_tooth_bound {a b s δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ s)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hd : |b - a| ≤ δ * min a (s - a)) :
    a ≤ (1 + δ / (1 - δ)) * b ∧
      b ≤ (1 + δ / (1 - δ)) * a ∧
      s - a ≤ (1 + δ / (1 - δ)) * (s - b) ∧
      s - b ≤ (1 + δ / (1 - δ)) * (s - a) := by
  have hδ1' : (0 : ℝ) < 1 - δ := by linarith
  have hsa0 : 0 ≤ s - a := by linarith
  have hd_a : |b - a| ≤ δ * a := hd.trans (mul_le_mul_of_nonneg_left (min_le_left a (s - a)) hδ0)
  have hd_sa : |b - a| ≤ δ * (s - a) :=
    hd.trans (mul_le_mul_of_nonneg_left (min_le_right a (s - a)) hδ0)
  obtain ⟨hlo_a, hhi_a⟩ := abs_le.mp hd_a
  obtain ⟨hlo_sa, hhi_sa⟩ := abs_le.mp hd_sa
  have hexpand : ∀ y : ℝ, (1 + δ / (1 - δ)) * y = y / (1 - δ) := fun y => by
    have hne : (1 : ℝ) - δ ≠ 0 := hδ1'.ne'
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexpand]
    exact (le_div_iff₀ hδ1').mpr (by nlinarith [hlo_a])
  · rw [hexpand]
    refine (le_div_iff₀ hδ1').mpr ?_
    have hb1 : b ≤ a * (1 + δ) := by nlinarith [hhi_a]
    have hstep : b * (1 - δ) ≤ a * (1 + δ) * (1 - δ) := mul_le_mul_of_nonneg_right hb1 hδ1'.le
    have hfin : a * (1 + δ) * (1 - δ) ≤ a := by nlinarith [mul_nonneg ha0 (sq_nonneg δ)]
    linarith [hstep, hfin]
  · rw [hexpand]
    exact (le_div_iff₀ hδ1').mpr (by nlinarith [hhi_sa])
  · rw [hexpand]
    refine (le_div_iff₀ hδ1').mpr ?_
    have hsb1 : s - b ≤ (s - a) * (1 + δ) := by nlinarith [hlo_sa]
    have hstep4 : (s - b) * (1 - δ) ≤ (s - a) * (1 + δ) * (1 - δ) :=
      mul_le_mul_of_nonneg_right hsb1 hδ1'.le
    have hfin4 : (s - a) * (1 + δ) * (1 - δ) ≤ s - a := by
      nlinarith [mul_nonneg hsa0 (sq_nonneg δ)]
    linarith [hstep4, hfin4]

/-! ## Part A, lifted — the operator-level form, and the composed corollary -/

/-- **THE FOUR FORM INEQUALITIES, FROM ONE.** Given `0 ≼ A ≼ I` (as forms) and one tooth bound
`|⟪x,Bx⟫ − ⟪x,Ax⟫| ≤ δ·min(⟪x,Ax⟫, ⟪x,x⟫−⟪x,Ax⟫)` uniform in `x`, all four hypotheses of
`SpectralBridge.relClose_eigenvalues` hold with `ρ = δ/(1−δ)`. Pointwise application of
`relClose_four_of_tooth_bound` at `a := ⟪x,Ax⟫_ℝ`, `b := ⟪x,Bx⟫_ℝ`, `s := ⟪x,x⟫_ℝ`. -/
theorem relClose_forms_of_tooth_bound {A B : Vec n →ₗ[ℝ] Vec n}
    (hA0 : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (hA1 : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hdelta : ∀ x, |⟪x, B x⟫_ℝ - ⟪x, A x⟫_ℝ| ≤ δ * min ⟪x, A x⟫_ℝ (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ)) :
    (∀ x, ⟪x, A x⟫_ℝ ≤ (1 + δ / (1 - δ)) * ⟪x, B x⟫_ℝ) ∧
      (∀ x, ⟪x, B x⟫_ℝ ≤ (1 + δ / (1 - δ)) * ⟪x, A x⟫_ℝ) ∧
      (∀ x, ⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ ≤ (1 + δ / (1 - δ)) * (⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ)) ∧
      (∀ x, ⟪x, x⟫_ℝ - ⟪x, B x⟫_ℝ ≤ (1 + δ / (1 - δ)) * (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ)) :=
  ⟨fun x => (relClose_four_of_tooth_bound (hA0 x) (hA1 x) hδ0 hδ1 (hdelta x)).1,
    fun x => (relClose_four_of_tooth_bound (hA0 x) (hA1 x) hδ0 hδ1 (hdelta x)).2.1,
    fun x => (relClose_four_of_tooth_bound (hA0 x) (hA1 x) hδ0 hδ1 (hdelta x)).2.2.1,
    fun x => (relClose_four_of_tooth_bound (hA0 x) (hA1 x) hδ0 hδ1 (hdelta x)).2.2.2⟩

/-- **THE COMPOSED COROLLARY.** One tooth bound ⟹ `RelClose (δ/(1−δ))` at every eigenvalue
index, in one application of `SpectralBridge.relClose_eigenvalues` (not reproved). This is the
shape an analytic bound `|tooth n g| ≤ …` plugs into. -/
theorem relClose_eigenvalues_of_tooth_bound {A B : Vec n →ₗ[ℝ] Vec n}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hA0 : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (hA1 : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    (hB0 : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (hB1 : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, x⟫_ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hdelta : ∀ x, |⟪x, B x⟫_ℝ - ⟪x, A x⟫_ℝ| ≤ δ * min ⟪x, A x⟫_ℝ (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ))
    (hn : Module.finrank ℝ (Vec n) = n) (k : Fin n) :
    RelClose (δ / (1 - δ)) (hA.eigenvalues hn k) (hB.eigenvalues hn k) := by
  obtain ⟨h1, h2, h3, h4⟩ := relClose_forms_of_tooth_bound hA0 hA1 hδ0 hδ1 hdelta
  exact SpectralBridge.relClose_eigenvalues hA hB hA0 hA1 hB0 hB1
    (div_nonneg hδ0 (by linarith)) h1 h2 h3 h4 hn k

/-! ## Part B — the commuting (Hecke) shortcut -/

/-- An eigenvector's own Rayleigh numerator is exact, not sandwiched: `⟪v,Tv⟫ = c·‖v‖²`. -/
theorem real_inner_eq_of_eigenvector {T : Vec n →ₗ[ℝ] Vec n} {c : ℝ} {v : Vec n}
    (h : T v = c • v) : ⟪v, T v⟫_ℝ = c * ⟪v, v⟫_ℝ := by
  rw [h, real_inner_smul_right]

/-- **COMMUTE ⟹ INVARIANCE.** If `B` commutes with `A`, `B` maps every eigenspace of `A` into
itself — a direct specialization of `Module.End.mapsTo_genEigenspace_of_comm` at index `1`
(`eigenspace f μ` is definitionally `f.genEigenspace μ 1`). This is what licenses restricting
`B` to a single block of `A`'s spectrum in the theorems below. -/
theorem mapsTo_eigenspace_of_commute {A B : Vec n →ₗ[ℝ] Vec n} (hAB : Commute A B) (μ : ℝ) :
    Set.MapsTo B (Module.End.eigenspace A μ) (Module.End.eigenspace A μ) :=
  Module.End.mapsTo_genEigenspace_of_comm hAB μ 1

/-- **PART A'S HYPOTHESIS, RESTRICTED TO AN EIGENSPACE, IS EXACTLY PART B'S.** Part A's global
operator-level tooth bound, evaluated at any `x` in `A`'s `μ`-eigenspace, collapses to the local,
`A`-free bound `|⟪x,Bx⟫ − μ⟪x,x⟫| ≤ δ⟪x,x⟫·min(μ,1−μ)` — the substitution `⟪x,Ax⟫ = μ⟪x,x⟫` is
exact there (`mem_eigenspace_iff`), not an estimate. So anything satisfying Part A's hypothesis
automatically satisfies Part B's, on every block. -/
theorem block_tooth_bound_of_operator_tooth_bound {A B : Vec n →ₗ[ℝ] Vec n} {μ δ : ℝ}
    (hop : ∀ x, |⟪x, B x⟫_ℝ - ⟪x, A x⟫_ℝ| ≤ δ * min ⟪x, A x⟫_ℝ (⟪x, x⟫_ℝ - ⟪x, A x⟫_ℝ)) :
    ∀ x ∈ Module.End.eigenspace A μ, x ≠ 0 →
      |⟪x, B x⟫_ℝ - μ * ⟪x, x⟫_ℝ| ≤ δ * ⟪x, x⟫_ℝ * min μ (1 - μ) := by
  intro x hx0 _hxne
  have hAx : A x = μ • x := Module.End.mem_eigenspace_iff.mp hx0
  have hAeq : ⟪x, A x⟫_ℝ = μ * ⟪x, x⟫_ℝ := real_inner_eq_of_eigenvector hAx
  have h := hop x
  rw [hAeq] at h
  have hxx0 : 0 ≤ ⟪x, x⟫_ℝ := real_inner_self_nonneg
  have hmin_eq : min (μ * ⟪x, x⟫_ℝ) (⟪x, x⟫_ℝ - μ * ⟪x, x⟫_ℝ) = ⟪x, x⟫_ℝ * min μ (1 - μ) := by
    have hh := min_mul_of_nonneg μ (1 - μ) hxx0
    rw [show (1 - μ) * ⟪x, x⟫_ℝ = ⟪x, x⟫_ℝ - μ * ⟪x, x⟫_ℝ from by ring] at hh
    rw [← hh]; exact mul_comm _ _
  rw [hmin_eq] at h
  rw [mul_assoc]
  exact h

/-- **THE EXACT SINGLE-VECTOR BRIDGE.** If `v` is a genuine *joint* eigenvector (`Av = μ•v`,
`Bv = ν•v`, `v ≠ 0`), `0 ≤ μ ≤ 1`, and Part A's own operator-level tooth bound holds at `v`, then
`RelClose (δ/(1−δ)) μ ν` — with no min–max, no orthonormal basis, no complement sandwich: both
`⟪v,Av⟫` and `⟪v,Bv⟫` are read off exactly (`real_inner_eq_of_eigenvector`), reducing directly to
`relClose_four_of_tooth_bound`'s scalar hypothesis at `a := μ`, `b := ν`, `s := 1`. Neither `A`
nor `B` need be symmetric, and neither need be globally bounded between `0` and `I` — only the one
joint eigenvalue `μ` need lie in `[0,1]`. -/
theorem relClose_of_joint_eigenvector_tooth_bound {A B : Vec n →ₗ[ℝ] Vec n} {μ ν δ : ℝ}
    {v : Vec n} (hv : v ≠ 0) (hAv : A v = μ • v) (hBv : B v = ν • v)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd : |⟪v, B v⟫_ℝ - ⟪v, A v⟫_ℝ| ≤ δ * min ⟪v, A v⟫_ℝ (⟪v, v⟫_ℝ - ⟪v, A v⟫_ℝ)) :
    RelClose (δ / (1 - δ)) μ ν := by
  have hAeq : ⟪v, A v⟫_ℝ = μ * ⟪v, v⟫_ℝ := real_inner_eq_of_eigenvector hAv
  have hBeq : ⟪v, B v⟫_ℝ = ν * ⟪v, v⟫_ℝ := real_inner_eq_of_eigenvector hBv
  have hvpos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  rw [hAeq, hBeq] at hd
  have hmin_eq : min (μ * ⟪v, v⟫_ℝ) (⟪v, v⟫_ℝ - μ * ⟪v, v⟫_ℝ) = ⟪v, v⟫_ℝ * min μ (1 - μ) := by
    have hh := min_mul_of_nonneg μ (1 - μ) hvpos.le
    rw [show (1 - μ) * ⟪v, v⟫_ℝ = ⟪v, v⟫_ℝ - μ * ⟪v, v⟫_ℝ from by ring] at hh
    rw [← hh]; exact mul_comm _ _
  rw [hmin_eq] at hd
  have hδv : |ν * ⟪v, v⟫_ℝ - μ * ⟪v, v⟫_ℝ| = |ν - μ| * ⟪v, v⟫_ℝ := by
    rw [← sub_mul, abs_mul, abs_of_pos hvpos]
  rw [hδv] at hd
  have hd' : |ν - μ| ≤ δ * min μ (1 - μ) := by nlinarith [hd, hvpos]
  exact relClose_four_of_tooth_bound hμ0 hμ1 hδ0 hδ1 hd'

/-- **THE BRIDGE ON EACH EIGENSPACE BLOCK.** Given the local tooth bound on the whole
`μ`-eigenspace of `A` (Part A's global hypothesis, restricted — see
`block_tooth_bound_of_operator_tooth_bound`), *every* joint eigenvector `v` realized in that
block (`v ∈ eigenspace A μ`, `v ≠ 0`, `Bv = ν•v` for some `ν`) satisfies `RelClose (δ/(1−δ)) μ ν`.
This is the exact analogue, block by block, of `SpectralBridge.relClose_eigenvalues`'s per-index
conclusion — except no shared index set with Mathlib's own sorted `eigenvalues` sequence is
constructed (see the file docstring, "What is NOT attempted"): the conclusion ranges over
*whichever* `ν` a joint eigenvector of the block happens to realize. -/
theorem relClose_of_block_tooth_bound {A B : Vec n →ₗ[ℝ] Vec n} {μ δ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hblock : ∀ x ∈ Module.End.eigenspace A μ, x ≠ 0 →
      |⟪x, B x⟫_ℝ - μ * ⟪x, x⟫_ℝ| ≤ δ * ⟪x, x⟫_ℝ * min μ (1 - μ))
    {ν : ℝ} {v : Vec n} (hv0 : v ∈ Module.End.eigenspace A μ) (hvne : v ≠ 0)
    (hBv : B v = ν • v) :
    RelClose (δ / (1 - δ)) μ ν := by
  have hd0 := hblock v hv0 hvne
  have hBeq : ⟪v, B v⟫_ℝ = ν * ⟪v, v⟫_ℝ := real_inner_eq_of_eigenvector hBv
  have hvpos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hvne
  rw [hBeq] at hd0
  have hδv : |ν * ⟪v, v⟫_ℝ - μ * ⟪v, v⟫_ℝ| = |ν - μ| * ⟪v, v⟫_ℝ := by
    rw [← sub_mul, abs_mul, abs_of_pos hvpos]
  rw [hδv] at hd0
  have hd' : |ν - μ| ≤ δ * min μ (1 - μ) := by nlinarith [hd0, hvpos]
  exact relClose_four_of_tooth_bound hμ0 hμ1 hδ0 hδ1 hd'

end RiemannHypothesis.HeckeBridge
