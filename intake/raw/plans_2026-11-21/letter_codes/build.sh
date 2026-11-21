#!/bin/sh
# Elaborates LetterCodes.lean with `#print axioms` appended, against the intake module CyclicCode that scripts/intake_graph.py
# compiles into .lake/intake_build/. Output: LetterCodes.out.
# Usage (repository root): sh intake/raw/plans_2026-11-21/letter_codes/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/letter_codes
mkdir -p .lake/letter_codes_scratch
{ cat $D/LetterCodes.lean; for n in ev_two_mul ev_zero_two_pow squares_closed_iff coin_two_heads_iff heads_iff_half_cycle QR_const_of_tails QR_const_of_mod_eight; do echo "#print axioms RH.LetterCodes.$n"; done; } > .lake/letter_codes_scratch/LetterCodesAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/letter_codes_scratch/LetterCodesAxioms.lean" > $D/LetterCodes.out 2>&1
echo "== LetterCodes: exit $?, $(grep -c 'error' $D/LetterCodes.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/LetterCodes.out
