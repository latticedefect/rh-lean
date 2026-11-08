# V120: retain the desert branches across root levels

User direction: discover through the actual subdimension objects at levels
1/2, 1/4, 1/8, 1/16 and 1/24, and work outward toward RH. No literature survey.

## Existing inputs, not new claims

`Generations/RootTower.lean` already proves full-family character filtering
and shortened finite zeta sums for every positive integer root degree.
`Generations/PartialFamily.lean` proves the binary partial desert fibers,
Walsh decomposition and opposite-family identity. The actual height/cut
connection and octavian sign algebra are retained. The completed source audit
at `../all-lean-rh-map-audit-2026-10-29/` is an immutable earlier checkpoint.

## Selected structural target

For a finite set D of primes, a positive root degree d and residues
r : D → Fin d, put q_r = product_{p in D} p^(r_p). Prove that positive
integers n up to N, with exponents divisible by d outside D and residues r
inside D, are exactly

    n = q_r m^d,    1 <= m,    q_r m^d <= N.

The exact finite image is the main target. It must preserve the shortened
cutoff, not replace it with an asymptotic count. Establish unique positive m
and the kernel factorization data on the actual natural-number objects.
This generalizes the existing binary partial fiber, rather than specializing
the already proved all-level full average.

## Discovery question

At levels above two, bilinear character averaging pairs residue r with its
complement -r, rather than always with itself. Investigate the arithmetic
carry q_r q_s = q_(r+s mod d) c(r,s)^d and the support product in the
complement case. Retain both unequal shortened cutoffs in the resulting
paired coefficient. Search local Lean, Python, papers and results first.

Test whether these objects impose an independent signed constraint on the
original arithmetic weights and actual height. An exact identity, finite
sample, positive norm or reformulation of the same unknown sum is not such
a constraint. Do not revive the previously rejected kernel-wise mirror/AFE
argument. Root degree and cyclotomic conductor/lattice dimension are not
identified without a theorem.

## Ownership and acceptance

- Coordinator `/root/desert_dimensions`: dependency map, duplication, proof
  scope and checkpoint; no mathematical authorship.
- `/root/desert_norm_transfer`: `RootFibers.lean`, actual all-degree fibers.
- `/root/desert_signed_discovery`: `discovery/`, complement/carry mechanism,
  exact calculations and noncircularity review before any bound is proposed.
- Root: integration, carry/complement Lean extension if useful, fresh build,
  axiom audit, independent review and incremental manifest.

No completed result is claimed at target creation. Completed claims require
fresh Lean builds, no admissions or custom axioms, default limits and
independent semantic review. Validated earlier sources remain unchanged.

## RH boundary

This target is a structural input to the signed-desert investigation. It
does not close the uniform transfer, the every-height original-weight signed
bound or the exact implication to RH. Those three obligations remain
separate. A useful next step must name the additional quantitative constraint
and its connection to an actual RH interface; an identity alone is not RH.
