# V291 P/F relative determinant transfer

Status: **lean_verified at P/F relative-distance scope** after independent
source review and a fresh nine-module kernel build. [Root acceptance](ROOT_ACCEPTANCE.json)
and [independent review](review/REVIEW.md) record the exact scope. The accepted
V291 core E/D suppliers remain separate.

The exact scope is [INTENDED_PF.md](INTENDED_PF.md), with the original
specification preserved in [evidence/ORIGINAL_INTENDED_STATEMENT.md](evidence/ORIGINAL_INTENDED_STATEMENT.md).
Only P and F are accepted endpoints. [DeterminantTransfer.lean](DeterminantTransfer.lean)
uses the literal V282 `blk`, `kW`, `deltaW` and `detBlk`, accepted V288 endpoint
mass/localization, and accepted V291 E/D definitions. Its complete nonprime
complement retains every proper prime power and the original real half-open cuts.

For real `x >= 128`, `w = 2` or `w = 4`, let
`N = windowN x = Nat.ceil (4*x) - 1`. Both endpoints retain the original box
`0 <= g(n) <= log(n)` for `1 <= n <= N`, the divisor rows
`sum_{d | m} g(d) = log(m)` for `(N+1)/2 <= m <= N` (natural division), and
`J_B: endpointMass g (2*x) 2 <= localizationR (2*x) 2`.
Writing `L = log(4*x)` and `Lambda = ArithmeticFunction.vonMangoldt`:

- P, `DesertTargetAudit.V291.primeObjective_distance`:
  `abs(primeObjective x w g - primeObjective x w Lambda)
  <= 7168*(1-1/sqrt(2))*(L^2+3*L)/sqrt(x)`.
- F, `DesertTargetAudit.V291.full_determinant_distance`, additionally requires
  `J_U: endpointMass g x 4 <= localizationR x 4` and concludes
  `abs(V282.deltaW x w g - V282.detBlk x w)
  <= 7168*(1-1/sqrt(2))*(L^2+3*L)/sqrt(x)
  + 14336*(3*L^2+7*L)`.

The actual Mangoldt endpoint feasibility uses accepted V288. The source keeps
upper-prime W pinning, the `7/sqrt(x)` kernel envelope, the common-offset sign
from the box, and the complete prime/composite partition. These are relative
distance bounds. C, an independent absolute signed bound, TwoWidthBound, S, I
and RH remain outside this unit.

[FREEZE.json](FREEZE.json) pins 22 unchanged files. The source SHA-256 is
`a27a23559a5a8fd1da29922e16d7f94d778bd2b0435f4d9cab37acd641dc0077`;
[TransferAudit.lean](TransferAudit.lean) is
`85d807ac59776223325bf3295c1555e75e0b820df6a88dea25d50e119880f827`.
The seven retained module records were selected from nine successful author
compile attempts. The audit covers all 35 module-owned constants, including
16 generated/private names, with only the three permitted standard axioms.
The raw author record retains 559 direct constants and 92 module identities.

[evidence/BUILD_RESULT.json](evidence/BUILD_RESULT.json) maps that evidence to
the existing repository verifier contract; its `PASS` means author compilation
and audit only. [REPRODUCE.md](REPRODUCE.md) records provenance and a portable
seven-module reproduction using the pinned toolchain. No build was run for
this normalization. The independent nine-module build subsequently passed:
35 candidate and24 harness constants, seven matching objects and identical audit.
An original reporting schema error was corrected from retained successful build
outputs, without recompilation; [VALIDATION.json](review/VALIDATION.json) records
that distinction. The absolute signed bound remains open.
