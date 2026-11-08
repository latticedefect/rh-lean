# V132: complete signed-profile coefficient test

The complete exact calculation gives

    a₂ = −5963/117600
    a₄ = −543373/11095560
    a₄ − a₂ = 384721/221911200 ≠ 0.

These unequal coefficients reject the selected V131 reader's **exact constant
calibration** at paper/external scope. The full indexed state, other readers,
and a calibration retaining a controlled correction remain available.
No new Lean theorem is claimed; V131 remains the verified mathematical frontier.

The calculation preserves both signed source orders, all source multiplicities,
complete return shells and the original normalization. It compares every
coefficient in the full quadratic-form profile criterion. It uses no sampling
or statistical inference. Exact grouping removes the inner source factor and
one return-shell loop. The two scans took about 8 and 50 seconds; full shell-four
generation took about one second. Small CPU integer batches were sufficient.

The calculation also separates a nonzero identity-profile contribution from
the remaining profile intersections:

    a_n = c_identity + e_n,
    c_identity = −727/15120,
    e₂ = −2777/1058400,    e₄ = −59257/66573360.

The split is currently a paper identity with external finite counts. Two
residual values establish no universal decay or signed bound. In particular,
the off-profile height remainder and an independent upper bound on the reader
remain additional problems.

Detailed mathematical scope and reproducibility are in
[DISCOVERY.md](discovery/DISCOVERY.md). The rational full-profile criterion
and complete shell coverage remain paper dependencies, explicitly recorded
in [CRITERION_SCOPE.md](CRITERION_SCOPE.md). Independent review is recorded in
[REVIEW.md](review/REVIEW.md), with integration status and immutable hashes in
[VALIDATION.json](VALIDATION.json).

The [next bounded Lean target](NEXT_TARGET.md) is the actual complete
coefficient/count bridge, correct-order lookup and identity-profile split.
The finite rejection itself still needs the profile criterion and kernel-checked
complete coverage, or a structural proof separating the actual coefficients.
Assuming the computed rational values is not that proof.

The uniform H−G transfer, independent original-weight signed inequality and
exact growing-height implication to RH remain separate open obligations.
