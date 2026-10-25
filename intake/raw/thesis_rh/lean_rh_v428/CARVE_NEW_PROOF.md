# The new-proof carve — Lean work orders for the confluence chain (2026-07-01)

*The Lean is the addendum, not the main course. This file is the complete spec for
Sonnet grinder agents to formalize the NEW architecture (paper v2 / `proof.md`'s
finish: Invariance Proposition + Heisenberg–Hurwitz + one transport axiom). It
supersedes the W1/W3 emphasis in AUDIT_2026-07-01.md; W0 (soundness repair) still
gates everything. Source of truth for every statement: `../proof.md` (final
sections) and the v2 paper §6. The lean-lsp MCP is available — search before
writing, always.*

## Mathlib capability map (verified against the pinned rev 8f9d9cff, v4.28)

- **`Mathlib.NumberTheory.LSeries.HurwitzZeta{,Even,Odd}`**: hurwitzZeta defined
  VIA Jacobi-theta Mellin transforms; completed variants; functional equations
  (`completedHurwitzZetaEven_one_sub` etc.). The membership formula's machinery
  is upstream — mine it hard.
- **`Mathlib.Analysis.MellinTransform` + `MellinInversion`**: present.
- **`AddSubgroup.dense_or_cyclic`, `dense_of_not_isolated_zero`**
  (`Topology.Algebra.Order.Archimedean`): present — the density step is provable.
- **Stone's theorem / one-parameter unitary groups: ABSENT.** Consequence: state
  the Invariance Proposition in its Stone-free form (invariance + restricted
  unitary flow); generator self-adjointness lives only inside the transport axiom.

## Modules (new folder `ClassicalRH/Confluence/`; each = one work order)

**C1 `EichlerMetric.lean`** — general: for positive diagonal D with B·D = D·Bᵀ,
the D-weighted bilinear form makes B symmetric ⟹ real spectrum (finite dim;
avoid D^{1/2} irrationality by working with the symmetric matrix B·D and the
D-inner product). Concrete: `(B167 * D167).IsSymm` by `native_decide`,
D167 = diag(2,1,1,1,1,1,1,1,1,1,1,3,2,1,1) — VERIFY against
`sage/_out/73_keystone_confluence_certificate.json` before hardcoding.
[Paper §2.2/§6.2; fully provable.]

**C2 `DegreeForm.lean`** — the identity m² − amn + qn² = n²·((m/n)² − a(m/n) + q)
in polynomial form (state `ring`-provably; skip resultant machinery), plus:
form PSD on ℝ² ⟺ a² ≤ 4q ⟺ both roots of qu²−au+1 on ‖u‖ = 1/√q (compose with
existing `PerLevel`; add the converse). [Paper §3.1; fully provable.]

**C3 `PoleParity.lean`** — reflection parity ⟹ M₁ = ±M₀ ⟹ pole term = ±2M₀²
(pure algebra on the quadratic-form model; ~30 lines). [Paper §8.2; provable.]

**C4 `EMap.lean`** — E(f)(u) := √u · ∑' n : ℕ+, f(n·u) (values in ℂ, u : ℝ>0).
Theorem `E_map_dilation`: for every 0 < λ,
E(fun y => f (λ·y)) u = λ^(-(1:ℝ)/2) • E f (λ·u) — termwise tsum algebra, no
convergence hypotheses needed beyond what tsum gives for free (state with the
tsum as-is; the identity is exact whether or not the sum converges — check both
sides rewrite by `tsum_congr` + ring on √-factors). [Invariance Prop. step 2 —
the ledger notes it holds for ALL λ > 0, not just primes; provable.]

**C5 `DenseInvariance.lean`** — (a) closed subspace of a topological module,
invariant under a family {U_λ} with λ in a dense subset of a topological group
acting strongly continuously ⟹ invariant under all λ (two lines: continuity +
closedness; state concretely for L²-type spaces if the abstract form fights).
(b) `log_primes_dense`: the subgroup ⟨log 2, log 3⟩ ≤ (ℝ,+) is dense — via
`AddSubgroup.dense_or_cyclic` + irrationality of log 2/log 3 (⟸ 2^a = 3^b
impossible for positive integers: parity/unique factorization —
`Nat.factorization` API). [Invariance Prop. steps 3–4; fully provable.]

**C6 `InvarianceProposition.lean`** — assemble C4+C5 in the Stone-free form:
the closure V of the E-map range in L²(ℝ>0, Haar) is invariant under every
dilation U_λ, and the restricted family is a group of isometries of V. Note for
the grinder: Mathlib's Lp/measure-theory API on multiplicative Haar of ℝ>0 may
be the hard part — an acceptable fallback is the sequence-space or
weighted-L²(ℝ) model via x = e^t (dilations become translations; L²(ℝ, dt);
translations are `MeasureTheory` standard). State the theorem in the model where
Mathlib cooperates; record the model choice. [The proposition is PROVED
mathematics (ledger, 2026-07-01); this is transcription.]

**C7 `HurwitzMembership.lean`** — mine `Mathlib.NumberTheory.LSeries.HurwitzZeta*`:
re-export/derive the statement "hurwitzZeta a s is the Mellin transform of the
shifted theta/periodization kernel" in the exact shape the transport axiom needs
(Mathlib defines it this way — the work is unwrapping definitions, not new
proof). Also the boundary value: hurwitzZeta a s at the ψ(0)=0 normalization ⟺
riemannZeta s = 0 relation used by BBM (their eigenfunction condition).
[Cite-grade made theorem-grade where Mathlib already carries it.]

**C8 `Transport.lean`** — THE ONE AXIOM, stated once, with docstring quoting the
ledger's finish verbatim: the dressed (BBM) eigenproblem on the sector V of C6,
with the pole/photon direction removed (ψ(0) = 0 ⟺ kernel bookkeeping of
script 78), has self-adjoint generator in the η-weighted space; eigenvalue
i(2z−1) real ⟺ Re z = ½. Hypotheses it may consume: C1 (metric), C4/C5/C6
(invariance), C7 (membership). Conclusion feeds the existing functional-equation
Step-D blocks (RH.lean pattern) to give `riemann_hypothesis_confluence`. All
Species-B axioms of the audit are then retired to `Routes/` — this ONE axiom is
the honest residue, matching paper v2 §9's open item 1 (the domain checklist).

## Order and parallelism

W0 (running) → C1, C2, C3, C4, C5 in PARALLEL (independent) → C6 (needs C4+C5)
→ C7 (independent of C6, can run parallel to it) → C8 (last; consumes all).
One agent per module; each agent: read this file + the relevant `proof.md`
sections + paper v2 §§ cited, search Mathlib via MCP before every lemma, one
change then build, build individual modules only, never touch .lake/manifest/
toolchain, no new axioms except C8, verify all data against `sage/_out/`
receipts, report statements verbatim in the final message, no git commits.

## Acceptance

- C1–C7: sorry-free, axiom-free (C7 may re-export Mathlib theorems only).
- C8: exactly one axiom in the whole Confluence/ folder; `#print axioms
  riemann_hypothesis_confluence` shows [transport axiom + propext/choice/quot].
- The root imports Confluence/*; old routes stay quarantined.

## Mathlib name table (mined from the pinned rev — use these, don't re-search)

**C7 (Hurwitz membership) — `Mathlib.NumberTheory.LSeries.HurwitzZetaEven`:**
- `evenKernel_def` : the kernel IS `jacobiTheta₂` (theta kernel, verbatim)
- `hasSum_int_evenKernel` / `hasSum_nat_cosKernel₀` : the periodization sum identities
  (the membership formula's kernel-family fact)
- `evenKernel_functional_equation` : the Poisson/modularity step
- `hurwitzEvenFEPair : WeakFEPair ℂ` : kernel + Mellin + FE packaged as one structure —
  C7 is largely unwrapping this
- `completedHurwitzZetaEven` / `completedHurwitzZetaEven_eq` : ζ(z,a) via Mellin of the kernel
- `hurwitzZeta_one_sub`, `expZeta_one_sub` (in `HurwitzZeta.lean`) : functional equations

**C4/C6 (E-map, dilations) — `Mathlib.Analysis.MellinTransform`:**
- `mellin_comp_mul_left` (f(a·t), 0 < a) / `mellin_comp_mul_right` / `mellin_comp_inv` /
  `mellin_comp_rpow` : the dilation–Mellin intertwining family — C4's identity in Mellin form
- `mellin`, `mellinInv` : the transforms

**C5 (density) — `Mathlib.Topology.Algebra.Order.Archimedean`:**
- `AddSubgroup.dense_or_cyclic` (to_additive of `Subgroup.dense_or_cyclic`, line ~80)
- `AddSubgroup.dense_of_not_isolated_zero`, `AddSubgroup.dense_of_no_min` : alternates

**C1 (PSD API):** `Matrix.PosSemidef.dotProduct_mulVec_nonneg` (the W0 agent confirmed this
is the field accessor shape in this rev).

**C6 caveat confirmed:** no invariant-subspace/restriction API for unitary groups found in
`Analysis/InnerProductSpace/` — build the two-line restriction lemma by hand or use the
translation model (x = e^t) where dilations are `MeasureTheory` translations.
