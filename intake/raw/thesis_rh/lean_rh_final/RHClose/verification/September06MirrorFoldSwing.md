# Mirror, fold, and Ward coefficient: checked finite composition

Date: 2026-09-06. User steering: black holes as mirrors; combine folding,
Ricci flow, Wick rotation, the golden spiral, sheet swap, Ward identity,
and the packing angle/theta construction. RH remains open.

## Actual construction checked

Use the existing level-167 Brandt matrix B and sheet-swap matrix W from
`ClassicalRH/Confluence/GoldenCycleWitness.lean`. Let E have columns
v1=e4-e6 and v2=e7-e8. The following are exact integer matrix identities,
proved in `September06GoldenMirrorPrototype.lean`:

    B E = E M,              W E = -E,
    M = [[0,-1],[-1,-1]],   R = [[0,-1],[1,0]],
    R Rᵀ = I,              R² = -I,
    M(M+I) = I,            R M Rᵀ = -I-M,
    M² (R M² Rᵀ) = I,      M² + R M² Rᵀ = 3I.

Thus R conjugates M to its negative inverse; on the golden eigenvalues it
exchanges lambda with -1/lambda. After squaring it exchanges the expanding
and contracting factors phi² and phi^(-2). Their matrix sum is exactly 3I.
The coefficient 3 matches the Hecke-2 Ward row sum on the full Brandt matrix.
This is an identity on the actual embedded golden plane, not a fitted matrix.

The scalar relation phi²+phi^(-2)=3 already exists as
`ClassicalRH.Confluence.WedgeIdentity.phi_sq_add_inv_sq`, and `LucasSpine`
already contains the equivalent golden companion matrix. This prototype is
a coordinate-level composition with the actual Brandt embedding and
quarter-turn. It is not a claim of new general mathematics.

Two operators have different roles: W is -I on this plane and commutes with
M, so it does not exchange the two distinct M eigenvalues. R has square -I
and exchanges them by conjugation. Neither statement licenses identifying
W with R or the scalar generator G=phi*i with an involution.

The scalar mirror sum does not put this plane into the physical photon
eigenspace. Nor does it prove positivity of the full Weil/Pólya form.
In particular, the golden factors themselves are reciprocal and unequal;
mirror symmetry alone does not force unit modulus or critical-line zeros.

## Physical and angle provenance

Chapter 4 section 4.5.6 explicitly proposes the correspondence between the
Atkin-Lehner/sheet-swap operator and a black mirror. The primary paper,
[Tzanavaris–Boyle–Turok, Black Mirrors, v2](https://arxiv.org/html/2412.09558v2),
proposes gluing CPT-related exteriors at the horizon. It interprets tracing
out one sheet as a possible source of entanglement entropy. This is a
proposed physical model, not an established identification of B or W with
spacetime dynamics. Its horizon metric degeneracy also matters to any
attempt to transfer analytic evolution theorems.

The precise active angle formula inspected is
meetFreq(t,q)=(4q-t²)/t², with meetFreq(-1,2)=7. The latter was freshly
checked through MCP. Labeling 7 as the gravitational channel is the
framework's interpretation; this scalar identity does not specify a
spatial direction or an acceleration field. The geometric magic angle,
Bloch half-angle, golden rotation, and Jacobi/Pólya theta function require
their separate maps. See `September06MirrorAngleAudit.md`.

## Verification and preservation

Sol drafted the finite Lean cell; root owned every compiler/MCP session.
No dependency builds, no simultaneous CLI/MCP execution, default 4096 MiB,
two threads, and at most one normal plus one serial scratch file worker.

- Initial selected CLI: `September06GoldenMirrorPrototypeAttempt1.json/.out`,
  exit 0, 2.75 seconds; seven matrix theorems and three definitions printed
  only subsets of propext, Classical.choice, Quot.sound.
- Initial guarded MCP: `September06GoldenMirrorPrototype.safe-mcp.json/.out`,
  full clean diagnostics and seven successful theorem verifications; exit 0.
- Additive eighth theorem, mirror sum: final guarded MCP
  `September06GoldenMirrorPrototypeFinal.safe-mcp.json/.out`, exit 0.
  Complete diagnostics checked the final file and printed axioms for all
  eleven public declarations; separate sum verification was clean.
- Final source SHA-256:
  `40c681835d2e6c55e90ca7e055cadbaf20dcf5e8ed6e3cd4fa504a3218074557`.
  Initial source retained as `September06GoldenMirrorPrototypeInitial.lean`.

Separate existing-source audit: the four GoldenCycleWitness identities and
AngleFamilies.golden_meetFreq_two passed clean MCP verification. A sixth
request for GoldenSpiralQuarterTurn.G_sq returned the standard three axioms
but also a `local notation` source warning; the strict guard rejected that
session with exit 1. This is preserved in `September06MirrorFold.safe-mcp.*`
and is not counted as a clean six-check session. No source was weakened to
remove the warning.

No existing production Lean source or thesis chapter was edited. The new
prototype is verification-only; no Gate or RH closure theorem was added.

## Next mathematical obligation

**Reuse correction after the user's "we've done that":** the paragraph below
was too broad as a next-work assignment. Existing `E_map_dilation`, the
Jacobi theta reflection theorem, `FrickeDressing`, `WardSigmaWeld`, and
`DirichletCancel` already implement exact portions of this transfer; the
finite flow-to-photon theorem is also already present. Three existing
transfer declarations passed fresh guarded MCP checks in
`September06ExistingTransfer.safe-mcp.json`. Use these directly. The new
two-dimensional prototype is a coordinate verification of familiar golden
algebra, not a reason to restart the theta or Ward construction. The current
connection map records the precise existing consumer hypotheses to trace.

The finite mirror algebra is now explicit. A useful continuation must
construct how the proposed geometric/theta transform carries these
operators into the actual prime-plus-archimedean Weil form, while preserving
the Ward term and the null cut identities from
`September06NullModeStructureSwing.md`. The Ricci flow must then be shown
to respect that map on its stated domain. Matching the number 3 alone
does not supply either construction.
