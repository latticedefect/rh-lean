#!/bin/sh
# usage: cyc.sh M1 M2 ... ; compile each, apply using! autofix up to 3 times, print compact errors
cd /Users/tomblackburn/Developer/rh-lean
for m in "$@"; do
case $m in SpherePacking*) ;; *) m=SpherePacking.$m;; esac
for i in 1 2 3; do
  r=$(sh work_spl_mi/compile.sh $m)
  case "$r" in *" exit 0 "*) break;; esac
  n=$(python3 -c "import sys;sys.path.insert(0,'work_spl_mi');import fixsimpa;print(fixsimpa.fix('$m'))")
  [ "$n" = "0" ] && break
done
echo "$r"
case "$r" in *" exit 0 "*) echo "  $m OK" >> work_spl_mi/ok.txt;; *) grep -A${A:-9} "error" work_spl_mi/log/$m.txt | sed 's|/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/||' | head -${LINES_MAX:-40};; esac
done
