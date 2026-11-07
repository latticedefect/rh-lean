# layout_flt.sh <ESWeilFromFLT.lean> <test-file> <out>: the imports of both, then the FLT link body (its `#print` dropped),
# then the test body. Neither file's proofs are changed.
A="$1"; T="$2"; O="$3"
{ grep -E '^import ' "$A"; grep -E '^import ' "$T"
  grep -vE '^import |^#print' "$A"
  grep -vE '^import ' "$T"
  echo; echo '#print axioms RHIntake.EichlerAll.test_hodge_of_brandtHalf'
} > "$O"
