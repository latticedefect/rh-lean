# V173 universal odd four-square lower count

For every positive odd natural m, `odd_le_fourSquareCount` proves

    m ≤ Nat.card {v : Fin 4 → ℤ // ∑ i, v i ^ 2 = (m : ℤ)}.

The carrier is the complete ordered signed integer four-square level. It has
no primitivity, nonzero-coordinate, unit-orbit or sign quotient restriction.
The theorem includes m=1, every odd prime power and every odd composite.

## Exact construction

`OddModSplit.lean` proves A²+B²=−1 in ZMod m universally: a nonzero
prime-field coordinate is lifted through every prime power, then coprime
factors are combined. `HurwitzResidue.lean` reduces the actual V172 Hurwitz
integer-basis coordinates and proves the matrix operation and determinant
laws. All multiplication orders remain literal.

`LabelIdeals.lean` constructs the concrete right ideals with both columns on
the line (1,t), proves scalar m membership and norm divisibility, and constructs
an integral lift with matrix [[1,0],[t,0]] and trace one modulo m. V172's scalar
correction retains that full matrix and gives norm m modulo m².

`NormRepresentatives.lean` uses the verified actual minimum-norm integral
right generator. Its positive norm d satisfies m|d, d|m² and d|the corrected
norm, hence d=m. Equal chosen generators force the corrected t-lift to lie
in the s-ideal, so t=s. This proves an injection from ZMod m into the complete
four-square level. A coordinate bound proves that entire carrier finite;
cardinality gives the displayed lower count. The generator is not assumed to
have the corrected lift's matrix.

## Evidence and scope

The final release gate is a fresh combined default-limit pinned Lean 4.28
build, complete environment/public/supplier transitive axiom coverage,
source/object provenance, unchanged prior Lean paths, and independent nonauthor
review in `review/REVIEW.md`. Only propext, Classical.choice and Quot.sound
are permitted. Before `VALIDATION.json` records those gates, this is a Lean
candidate. Intermediate failed logs are retained as diagnostic history; final
source-matched combined evidence is authoritative.

No statistics or external calculations supply a proof premise. No global
novelty claim is made for this auxiliary arithmetic. The associative Hamilton
product is not identified with the original octavian product: the connection
uses the exact integer four-square norm and V171's separate eight-square
actual-shell embedding.

Odd-split concatenation/cardinality, cubic actual-shell lower growth, residual
decay, original-weight summation, baseline/height reader control, uniform
transfer, independent signed control and exact moving-height implication to
RH remain separate open obligations. Prior verified height and signed results
are preserved.
