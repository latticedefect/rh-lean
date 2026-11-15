# V309 independent review: Moebius rows and Meissel-Bezout bilinear compression

Reviewer: fresh `rh:reviewer` subagent (Claude, driver session a3ae392c), not the author.
Date: 2026-11-09. Task packet: `lattice-graph/research/rh-coordination/plugin-runtime/tasks/v309-review.json`.

## Verdict

**PASS at the stated scope**: `lean_candidate` structural unit (unconditional finite
identities over the pinned objects plus one rearrangement of the already proved V308
bounds). No estimate on the row head, no SC1, no (CI), no RH node is claimed or
implied. The V305 premise (one-sided sparse estimate) remains open; nothing in this
unit signs or bounds `Σ_{b ≤ L} r(b) rowSum b` or any `meisselMatrix` entry.

## Reviewed hashes (all match the packet and FREEZE.json)

| File | sha256 |
| --- | --- |
| FREEZE.json | eb667d11466f7be4e1504c0f7e2ac44b9d1a112c37617cee036cb58e9f1e013b |
| MeisselRows.lean | 98fe21d82b4969fb20b10cfeef0c2132d65e0354ebd735959ba4d5ad4ef5170b |
| V309Audit.lean | 1cabe108698874913ff7e6ac5728176a36a44bda897801d25e605bf6648fb3ad |
| check.py | afc779375c89151cfcd4c5ca2a48d407cbdf89f6bffdd5ae48ada84553d49841 |
| INPUTS.json | cdb13aef066912afe5d08b2e2aa81cd790be0d9c48f23a63e57398ddbe8d7073 |
| evidence/BUILD_RESULT.json | ee25ab941c02ad089976c2c0f5711c74268c7369f04636d95b44ecbd73b18654 |
| evidence/AXIOM_AUDIT.json | abf9db7bd952842fc567962a5aaf05b6d46838e6e1f62ddb2fe7a1a79ecd3c3c |
| evidence/V309Audit.log | 09bb5a128df72083c27b5010dfe7701fa5b555db17601eb35d6b30545c8c3cef |

Suppliers re-hashed: V308 ColumnIdentities.lean f498cb4a, Renormalization.lean 731e49cf,
V308 FREEZE.json 6398694d (V308 has its own PASS review at
`v308-column-identities/review/REVIEW.md`); V307 TransferTail.lean 2633b1f2; V295
FullConvolutionArithmetic.lean af88e9ad; V298 ProjectedReader.lean 47283a7b; V282
WindowLPFindings.lean 679ea1b5. V308 release1 objects match both V308 FREEZE and the
V309 FREEZE `v308_chain`.

## Build and axiom reproduction (rerun, not reused)

Rerun through `tools/rh_collab/rh_collab.py run --host claude --session a3ae392c-...
--task v309-review --workspace .rh-worktrees/lattice-collab/.build/v309-review
--memory-gb 8 --threads 2 -- python3 -B .../v309-meissel-rows/check.py --output <ws>`
(status checked first, slot free; token 3d43938d; wrapper exit 0; slot released, no live
processes). Native Lean 4.28.0 (commit 7e01a1bf), Mathlib 8f9d9cff; LEAN_PATH over the
hash-verified V305 run objects, V307 release1 and V308 release1 objects; no lake, no
network, default limits.

Result in `.build/v309-review/BUILD_RESULT.json`: status PASS; `MeisselRows.olean`
295bcb23... and `V309Audit.olean` d1436ac0... **identical to the frozen object hashes**;
both logs identical (owned-module log empty); 72 constants in module `MeisselRows`, one
axiom record per constant, union exactly {propext, Classical.choice, Quot.sound};
`declarations` and `direct_dependency_modules` lists identical to the frozen evidence;
direct project dependencies only within the pinned suppliers (ColumnIdentities,
FullConvolutionArithmetic/RenewalBound/Support, ProjectedArithmeticPrefix,
ProjectedReader, TransferTail, WindowLPFindings). Peak 5.61 GB (the field
`peak_rss_kb_max` is in bytes on Darwin; cosmetic label inherited from the route).

## Semantic checks (definition-first)

- `rowSum x w b = Σ_{a ∈ Icc 1 N, b a ∈ Icc (E+1) N} μ(a) G(b a)` with `N = blockTop =
  ⌈wx⌉₊ - 1`, `E = V295.E = ⌊√x⌋₊`, `G = columnReader` (the face-free column reader over
  `V282.blk`, `V298.B`, `V298.ktilde`). Matches P13-L `rowSum` and the P12-W/P12-C row
  `M_b` (P12_MB_EXACT.md:25-28,64-69: the product form `E < ab ≤ N` and the floor form
  agree, columns above N/2 vanish).
- `sparse_eq_rows`, `sparse_head_eq_rows_le`: `V295.h = muAF * r` and `V308.h_le M =
  muAF * r_le M` are Dirichlet convolutions; `V307.conv_reindex` with `A = Icc (E+1) N`
  gives exactly the row regrouping. `0 ∉ Icc (E+1) N` for every real `x`, so dropping
  `(hx : 0 < x)` from the plan is a **legitimate strengthening** (R-P13L item 1 already
  noted it); for `M > N` the extra rows vanish by `rowSum_eq_zero_of_gt_top`.
- `rowSum_eq_half (0 < b)`: `Icc (E/b + 1) (N/(2b))` with literal `ℕ` floor divisions;
  upper half removed by `columnReader_eq_zero_of_gt_half` (no x hypothesis needed);
  `N/(2b) = (N/2)/b` so it equals P12-A's `U_b = ⌊N/(2b)⌋` and P13_HB_EXACT's
  `⌊255/b⌋` at x = 256.
- `sum_Icc_mu_eq_neg_meissel (F) (1 ≤ A) (U)`: `muLe A`, `nuLe A = muLe A * ζ`,
  `tauGt A` (strict tail). `nuLe A m = δ(m)` for `m ≤ A` (every divisor admitted), hence
  `nuLe = 1 + tauGt` where `1 ≤ A` is exactly what makes `m > A ⇒ m ≠ 1`; then
  `μ * nuLe = muLe` from `μ * ζ = 1` and `μ * nuLe = μ + μ * tauGt`, so `μ(d) = -(μ *
  tauGt)(d)` for `d > A`. This is the two-line P12-A proof. Ranges: `m = a k` with
  `a ≤ A`, `a k > A ⇔ k ≥ A/a + 1`, `a j k ≤ U ⇔ k ≤ U/(a j)`; `j > U/(A+1)` gives an
  empty k-range since `(A/a + 1) a j ≥ (A+1) j > U` (proved in `hsub`). Hypothesis
  `1 ≤ A` is necessary (A = 0 would make the right side 0). `U` and `F` arbitrary.
- `meisselMatrix x w b a j = Σ_{(E/b)/a < k ≤ (N/(2b))/(a j)} G(b a j k)`:
  symbol-for-symbol P12-A `H_b(a,j) = Σ_{k=⌊A_b/a⌋+1}^{⌊U_b/(aj)⌋} G(bajk)` with
  `A_b = E/b`, `U_b = N/(2b)` as nested `ℕ` divisions (guardrail G1: named def).
- `meissel_bilinear_M_b (0 < b) (1 ≤ E/b)`: `rowSum_eq_half` then the generic identity
  with `F m = G(b m)`, `A = E/b`, `U = N/(2b)`, `J = U/(A+1)`; sign is minus, as in MB-1.
- `ceil_root4_le_E`, `one_le_E_div_of_le_L (256 ≤ x)`: `⌈√√x⌉₊ ≤ ⌊√x⌋₊` from `s = √√x ≥ 4
  ⇒ s + 1 ≤ s²`; so `b ≤ L ⇒ b ≤ E ⇒ 1 ≤ E/b` (bridge B1; weaker than P12-A's
  `A_b ≥ 3` but sufficient). `head_eq_neg_meissel_bilinear (256 ≤ x)` for every real w.
- `reader_sub_head_abs_le (256 ≤ x) (w = 2 ∨ w = 4)`: `reader_eq_columns` (needs
  `0 < x`, supplied), `sum_Icc_split` at `E` (terms above N vanish by
  `column_eq_zero_of_gt_top`), `h = h_le L + (h - h_le L)`, `sparse_head_eq_rows_le`
  with `M = L`; then `|dense| ≤ 13 C0(1 + log 4x)` (`V308.dense_abs_le`) and
  `|tail| ≤ 26 C0(1 + log 4x)` (`V308.sparse_squareful_tail_abs_le`) give 39 C0. This is
  the P12-C composition; it is an absolute logarithmic error on the difference only.
- V309Audit.lean `#check` ascriptions reproduce each endpoint statement verbatim; the
  `run_cmd` covers every constant of the owned module (count 72 = records).
- Docstrings and module header: every claim is "exact identity", "no estimate",
  "neither signed nor bounded"; no SC1/(CI)/RH wording beyond the explicit disclaimers.
  The five recorded `deviations_from_plan` are accurate and non-weakening.

## Imported assumptions / open suppliers

None inside the unit. Transitively it rests on the frozen, PASS-reviewed V308
(`dense_abs_le`, `sparse_squareful_tail_abs_le`, `reader_eq_columns`) and the pinned
V307/V298/V295/V282 chain. The open supplier is **outside**: the V305 one-sided sparse
premise (`σ Σ_{b ≤ L} r(b) rowSum b ≤ C_ε x^ε`), SC1, (CI) and every RH node.

## Corrections

None required. Cosmetic only (no action): `peak_rss_kb*` fields hold bytes.
