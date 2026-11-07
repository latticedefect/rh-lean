# layout.sh <stacks-module-copy> <test-file> <out>: imports of both first (Stacks keywords de-publicised: `module` dropped,
# `public import`->`import`, `@[expose] public noncomputable section`->`noncomputable section`, `public theorem`->`theorem`),
# then the Stacks body, then the test body (its import of the Stacks module dropped). Proofs untouched.
S="$1"; T="$2"; O="$3"
{ grep -E '^(public )?import ' "$S" | sed 's/^public import/import/'
  grep -E '^import ' "$T" | grep -v 'StacksFrontier'
  grep -vE '^(public )?import |^module$' "$S" | sed -e 's/^@\[expose\] public noncomputable section/noncomputable section/' -e 's/^public theorem/theorem/'
  grep -vE '^import ' "$T"
  echo; echo '#print axioms RHIntake.WeilKummer.test_ramanujan_of_weil_kummer'
} > "$O"
