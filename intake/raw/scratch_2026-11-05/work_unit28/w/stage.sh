#!/bin/sh
# unit 28: Stage 1 (decl graph), used-modules pass, Stage 2 for one laid-out module; project = modules Plans.* (unit 11's stage script, prefix edited).
R=$(pwd); SC=/Users/tomblackburn/Developer/rh-lean/work_unit28/w; m=$1; d=$SC/run/$m; mkdir -p $d
p=$(echo $m | tr . /)
sed -e "s/^import SumSquares\$/import $m/" -e 's/let projPrefix := `SumSquares/let projPrefix := `Plans/' $R/scripts/extract_decl_graph.lean > $d/stage1.lean
grep -q 'projPrefix := `Plans' $d/stage1.lean || { echo "$m: prefix edit did not apply"; exit 1; }
sed -e "s/^import MODULE\$/import $m/" $SC/used_mods.tmpl.lean > $d/used_mods.lean
cp $R/scripts/extract_sketch_info.lean $d/extract_sketch_info.lean
LEAN=$(lake env which lean); BASE=$(lake env printenv LEAN_PATH)
( cd $d && LEAN_PATH="$SC/build:$BASE" $LEAN --root=$d stage1.lean ) > $d/stage1.log 2>&1; e1=$?
( cd $d && LEAN_PATH="$SC/build:$BASE" $LEAN --root=$d used_mods.lean ) > $d/used_mods.log 2>&1; e2=$?
( cd $SC/src && LEAN_PATH="$SC/build:$BASE" $LEAN --root=$SC/src --run $d/extract_sketch_info.lean $p.lean ) > $d/sketch_info.jsonl 2> $d/sketch_info.err; e3=$?
echo "$m stage1 $e1 used $e2 stage2 $e3 rows $(wc -l < $d/decl_graph.jsonl) facts $(wc -l < $d/sketch_info.jsonl)"
