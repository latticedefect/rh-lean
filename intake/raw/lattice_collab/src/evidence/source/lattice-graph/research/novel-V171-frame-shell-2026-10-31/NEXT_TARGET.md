# Next: universal arithmetic growth of the embedded square-count family

This handoff activates after V171's independent reviewed release. Recover
canonical state, restore one nonauthor coordinator, and reuse unchanged
evidence. Read analysis/counting/EVIDENCE.md and the exact V171 sources before
new discovery. Preserve branch/ and all frozen releases.

V171 closes the actual-coordinate bridge: frameAdmissible_iff_exists gives
the exact integerFrame image, both inverses are proved, shellFrameEquiv
identifies every complete ShellIndex n with the precise admissible frame
norm level, and eightSquareEmbedding injects all signed ordered integer
eight-square representations of 2n into the original shell. Therefore
eightSquareCount n ≤ V158.shellCard n for all n≥0. Do not repeat those proofs.

The first substantive open arithmetic target is a universal count lower law.
The smaller proposed target is

    ∀ m : ℕ, 0 < m → Odd m → m ≤ R₄(m),
    R₄(m) = number of all ordered signed integer a : Fin 4 → ℤ
            with Σ_i a_i² = m.

This is OPEN. An appropriate fixed positive linear constant would also work;
an alternative direct lower law R₈(2n) ≥ c n³ is acceptable. The actual
four-square type/count must be defined and proved finite, with no quotient by
signs/permutations, primitivity restriction or empirical count. Existing
Nat.sum_four_squares proves existence only. The bounded local search found no
usable Lean representation-count formula; do not substitute a theta identity,
the old E8 divisor-count prose or a sampled table as a proof. Before attempting
the arithmetic law, inspect any relevant later local work for duplication.
Discover a concrete distinct-representation mechanism and prove it universally.

The proposed connection to eight dimensions is exact but still UNFORMALIZED:
for each j<n, concatenate tuples of norms 2j+1 and 2n-2j-1. The first four
coordinates recover j through their norm, so the dependent family should inject
into EightSquareShell n. Both component norms are positive and odd for every
n≥1, including even n and every prime power. The required finite algebra is

    3 Σ_{j<n} (2j+1)(2n-2j-1) = n(2n²+1).

If the substantive odd four-square bound and the finite counting bridges are
proved, this yields R₈(2n) ≥ (2/3)n³. V171 would then give a cubic actual-shell
lower bound, and the already proved collisionNormalization≥2 would give the
needed denominator growth. Formalize the implication and constants after the
arithmetic supplier is obtained; a conditional wrapper alone is not progress
on that missing count law.

Then use V170's exact |e_n|≤K n²/(shellCard n*collisionNormalization n) to
derive residual decay, and separately prove original prime-power-weight
summation. No decay or summation result is part of V171. Preserve all weights,
cuts/taper, physical scale, literal factor order and actual-height connection.
Baseline value/sign, reader calibration and height remainder stay separate;
uniform H-G transfer, independent signed every-height control and the exact
moving-height implication to Mathlib RH remain open. Require default-limit
Lean, standard transitive axioms, reproducible builds and independent review.
Update the minimal dependency graph and canonical handoff before yielding.
No successor or job is launched by this file.
