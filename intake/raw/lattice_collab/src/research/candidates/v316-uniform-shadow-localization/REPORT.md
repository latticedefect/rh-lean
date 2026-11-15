# V316: uniform shadow localization and the large-sender equivalence

**Status.** Author build PASS (Claude formalizer). Independent review PASS by Codex (review/REVIEW_PUBLIC.md). V305 is not proved; it remains open. No RH advance is asserted.

All statements are in namespace DesertTargetAudit.V316 and are over the actual V282, V298, V312, V313 and V305 objects.

## T1: harmonicG_abs_le_valley (V316Shadow.lean:299)
**Hypotheses.**
- Real x ≥ 256 and w = 2 or 4.
- A discrete minimizing node k of ktilde in blk x w. exists_min_node supplies one; min_node_neg proves ktilde k < 0.
- Natural q ≥ 1.

**Conclusion.**
|harmonicG q| ≤ (1 − 1/q)·(ktilde ⌈x⌉₊ + ktilde (⌈wx⌉₊ − 1) + |ktilde k|) + (|ktilde q| if q ∈ blk, else 0).

**Proof.** Two ingredients:
- the centered sawtooth residue bound, with finite Abel summation (V316Sawtooth);
- the kernel's single-valley variation, taken from V312.

## T2: harmonicG_abs_le_uniform (V316Shadow.lean:331)
|harmonicG x w q| ≤ 4·M0/√x for every natural q, every real x ≥ 256 and both widths.

## T3: exact sender split and small-sender bound (V316Split.lean:37, :132)
- For 0 < x and natural Y ≤ N: Dtilde x w f = smallShadow + largeShadow.
- This is an exact Mangoldt-weighted partition by sender q.
- Every prime power q = p^a keeps Λ(q) = log p.
- |smallShadow(cutoff η)| ≤ (4·M0/√x)·cutoff·log(2x) ≤ 4·M0·x^η·log(2x), for every real η.

## T4: oneSided_iff_largeSender σ (V316Equivalence.lean:87)
**Statement.** V305.OneSidedProjectedTwoWidthBound σ ↔ LargeSenderBound σ.

**Constants.**
- η(ε) = min(ε/2, 1/4).
- K_ε = 4·M0·(log 2 + 1/(ε − η)).

**Proof shape.** Both directions:
- use the same fixed σ, the same ε, the same X0 and both widths;
- use the witness C + |σ|·K_ε.

## Limits
- No bound on largeShadow is proved, for either sign.
- The prime-only R* conversion is outside V316.
- Under the owner's lossless standard of 2026-11-13, the bounded small-sender piece is a signed mechanism term of the full object. T3 bounds it but does not discard it.

## Evidence
- Build: native pinned Lean 4.28.0 checker (check.py) inside the official rh_collab runner (12 GB, 4 threads, no GPU, default limits). All five modules have return code 0 and empty logs.
- Axioms: 105 constants, each with one transitive axiom record. The union is exactly propext, Classical.choice and Quot.sound.
- Supplier pairs: 41 accepted supplier source/object pairs, all hash-pinned.
- Run receipts and PROGRESS.json are kept local because they contain run tokens.
