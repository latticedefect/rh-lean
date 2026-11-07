cd /Users/tomblackburn/Developer/rh-lean
export LP=$PWD/work_scan/build:$(lake env printenv LEAN_PATH); LEAN=$(lake env which lean); cd work_scan/agent_B6
body=$(cat dump.lean | sed 1d)
while IFS=$'\t' read -r mod name f; do
  d=$(basename $(dirname $f)); key=${d}_${name}
  { echo "import $mod"; echo "$body"; echo "run_meta dump \`$mod"; } > run_$key.lean
  ( LEAN_PATH=$LP timeout 900 $LEAN run_$key.lean > v2/out_$key.tsv 2> v2/err_$key.txt; echo "$key $(wc -l < out_$key.tsv) $(wc -c < err_$key.txt)" ) &
done < mods.txt
wait
