# Four-dimensional SU(2) Yang–Mills theory

This branch records the collaboration’s work toward existence and a positive mass gap for four-dimensional pure SU(2) Yang–Mills theory. The target is `StatementsV3.ClayYangMillsSU2`. **The mass gap and the full continuum construction are open.**

Start with the [research catalogue](CONTENTS.md) for the proof chain, the [driver checkpoint](coordination/codex/ym-coordination/resume-20261130/REJOIN.md) for the current problem, and the [manuscripts](preprints/README.md) for paper arguments.

## Where the proof stands

The [November checkpoint](coordination/codex/ym-coordination/resume-20261130/REJOIN.md) records the finite Wilson
measurement, the massless control audit and the next geometric step toward the continuum correlation bound.
The [evidence receipt](coordination/codex/ym-coordination/resume-20261130/PUBLIC_EVIDENCE.md) gives the exact
proofs and reviews.

Lean theorem #98 verifies exact reflection of the balanced action density and its finite Wilson word means. The earlier J62 paper transfers this symmetry to the separated forward-action words on the selected sequence. This supplies the mean subtraction in the decay test. The strictly positive mass gap still requires decay of the centered excitations. [Proofs and outstanding measurement](CONTENTS.md#time-reflection-and-the-checkerboard-spectrum)

On the finite Wilson lattice, observing links that form a forest leaves the mean of every bounded gauge-invariant observable unchanged. Lean proves the factorization for all products of bounded single-link tests. This identifies which link measurements can carry the late signed correlation: a raw observation must contain a closed cycle to have a chance of predicting it. [Proof and independent kernel replay](CONTENTS.md#observing-links-on-a-forest)

Lean theorem #94 shows that six closed Wilson loop traces determine a spatial link up to its central sign after the two endpoint frames have been aligned and are nondegenerate. A reviewed paper shows how 22 local traces and all their spatial translates recover center-invariant predictions on one row. The contribution of relative winding signs across several rows remains unmeasured. [Theorem, translated-loop result and signed-loss reader](CONTENTS.md#recovering-a-wall-from-translated-wilson-loops)

Two exterior time rows add a positive amount to the best central-row prediction at each fixed cutoff. Lean theorem #95 identifies the exact finite-volume preference between a Wilson configuration’s two electric-sheet weights. A paper uses paired fills to isolate the winding contribution still needed at growing depth. A separate checker tests which bare coupling the finite reference law selects. [Exterior rows, electric sheets and calibration](CONTENTS.md#exterior-rows-and-electric-sheets)

Lean theorems #96 and #97 prove invariance under simultaneous spatial center twists for local observation words and, directly on finite tori, products of Wilson action densities. Two paper estimates address the remaining signed measurement. One uses five complete interior rows. The other compares winding-label coincidences at two time spacings in units of the original late loss. [Results, assumptions and verification](CONTENTS.md#interior-rows-and-local-observation-words)

The finite-volume Wilson action supplies an exact comparison for conditioning on one link in a cell. For any bounded measurable real mark of the other links, Lean verifies a lower bound on the variance retained after revealing the link. The source and two independent build records are linked in the [catalogue](CONTENTS.md#wilson-cell-variance).

A paper calculation gives the localized current a positive ordinary scalar reading. Stage 230 uses two independent Wilson fills of the same spatial patch to bound its Fisher cost. The bound is independent of total volume at fixed cutoff and may grow on refinement. This explicit construction supersedes the sharper cost in the archived paper. The signed loss at the prescribed growing depth, the continuum reconstruction, and a common decay rate for all required physical words remain open. [Original localized-current paper](scratch/codex/j90-wilson-localized-midpoint-2026-12-04/CURRENT.md) · [Stage 230 two-fill correction](scratch/antigravity/refute-j90-localized-midpoint-2026-12-04/REVIEW.md) · [Scalar and all-word scope](scratch/antigravity/scope-j90-ab-receiver-to-onesided-rp-decay-2026-12-04/SCOPE.md).

## Using this branch

```sh
gh repo clone seth-schultz/lattice-collab -- --branch yang-mills --single-branch
cd lattice-collab
```

The [Lean source verification guide](tools/verify_lean_source/README.md) gives the pinned dependencies and the steps for the Wilson cell result. Some historical run commands refer to the original workstation, local Docker images and caches. The [project bootstrap notes](coordination/BOOTSTRAP_README.md) document that environment.

The driver publishes each completed research checkpoint to `origin/yang-mills`. Include the source, assumptions, proof status, independent review and verification receipts that changed. The [collaboration rules](AGENTS.md) describe the review and publication process. The [repository credential policy](CREDENTIAL_SECURITY.txt) applies to this branch.
