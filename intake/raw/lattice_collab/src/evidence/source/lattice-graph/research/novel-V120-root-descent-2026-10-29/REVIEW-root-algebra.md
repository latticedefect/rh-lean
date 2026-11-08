# Independent review of complementary root algebra

Reviewed by the RootFibers formalization worker on 2026-10-29. This is a semantic source review of the following frozen contents; the root agent owns the reproducible compilation and complete transitive axiom audit.

| File | SHA256 |
| --- | --- |
| RootBilinear.lean | `453ca8781b2e40f4da0465af81df78bffdc44de568ad2206546b9fc8758b9052` |
| ResidueAlgebra.lean | `fe2b3919e5b1f851fcfd73c1da1a6357592caaf518030019803760aa51fdbb39` |

Result: **pass at the stated structural scope**. No mathematical correction requested.

## Finite character pairing

`DesertRoot.residue_character_bilinear` in RootBilinear.lean (lines 69–93) uses the same character in both factors, with no complex conjugation. The original finite root filter therefore selects coordinatewise `r+s=0 mod d`, exactly `s=complement hd r`. Its value is `d^(card ι)`. Consequently `residue_family_bilinear` (lines 97–122) is a bilinear identity, not Parseval or a positivity statement. The displayed sum is unnormalized; division by `d^(card ι)` gives the average.

The complement definition uses least nonnegative residues. The explicit zero-residue branch is necessary and present. `complement_involutive` handles all `d>0`, including `d=1`; an empty index type also has the expected single term. The finite type and decidable equality assumptions support finite summation and introduce no analytic premise.

## Integer kernels and clocks

In `ResidueAlgebra.lean`, `residueKernel_complement` (lines 13–21) gives `q_r q_{-r}=supportKernel(r)^d`: a nonzero residue and its complement add to `d`, whereas two zero residues contribute zero. `residueKernel_mul` (lines 31–41) retains the exact integer carry. `residueKernel_refinement` (lines 64–73) is the exact lower-digit/upper-digit decomposition at level `d*e`. These three product identities do not need the members of `D` to be prime. Primality is correctly required for the factorization-character bridge `lamN_residueKernel` (lines 44–50).

`complement_kernel_cpow` (lines 76–92) uses nonnegative real bases and the original natural-power cpow lemma, so there is no unproved complex logarithm branch cancellation. The only division that must be nonzero here is `d`, supplied by `hd`. At `s=1/2+it`, its right side is the support's full-height clock and magnitude, not the original root-level clock alone.

## Actual finite family and retained cutoffs

`partial_root_family_coefficients` (lines 105–114) instantiates the exact `partialRootMember` from RootFibers; it does not assume an arbitrary coefficient vector has arithmetic meaning. `rootInner` (lines 94–99) preserves the condition `m^d <= N/q_r` separately for every residue. The bound `m<=N` is only the harmless finite enumeration bound established by the fiber theorem.

The endpoint `partial_root_family_bilinear` (lines 118–135) is therefore exactly

`sum_epsilon partialRootMember(s/d,epsilon)^2 = d^|D| sum_r supportKernel(r)^(-s) rootInner(r) rootInner(-r)`.

Both inner cutoffs remain present. No step identifies them with one common truncation or removes their complex phases. The endpoint is valid for every finite prime set `D`, `d>0`, natural cutoff `N` (including zero), and complex `s`.

## Proof boundary

These are finite structural identities with actual integer kernels, coefficients, and clocks. They supply neither a sign bound on the right side nor the original weighted desert inequality or an RH implication. They also do not by themselves supply a new theorem identifying this filtered `partialRootMember` with an average over some separately defined larger finite prime universe; such a formulation would require its own explicit coverage hypothesis and root-filter bridge if used later. None of those further claims is present in the reviewed theorem statements.

This review read the exact sources and the unchanged imported root-filter/power interfaces. It did not run a duplicate build of the root-owned files; final compilation and axiom evidence belong to the release's central Audit and manifest.

## Original excerpt provenance

Independently compared all eight declaration bodies in OriginalRootPower.lean with `../lean-generations-2026-10-26/Generations/RootTower.lean`. Each entire declaration body occurs byte-for-byte exactly once in that original source: `rootOf` at line 33, `root_filter` at 35, `root_monomial_sum` at 50, `lamN` at 67, `lamN_avg` at 70, `exists_pow_of_dvd_factorization` at 76, `dvd_factorization_pow` at 85, and `natPow_cpow` at 134. Both files import Mathlib, open Complex and Finset, and use namespace Generations; the original has no enclosing section variables or additional local hypotheses for these declarations. The omitted declarations and commentary do not change those contexts. Thus the reused declarations are existing inputs, not new V120 discoveries.

The separate discovery worker's proposed shifted correlations are not premises or conclusions of these reviewed identities.
