#!/bin/sh
# compile one module, print errors only. usage: c.sh Dim8.Foo (prefix SpherePacking. added if missing)
cd /Users/tomblackburn/Developer/rh-lean
for m in "$@"; do
case $m in SpherePacking*) ;; *) m=SpherePacking.$m;; esac
sh work_spl_mi/compile.sh $m
grep -A12 "error" work_spl_mi/log/$m.txt | sed 's|/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/||' | head -${LINES_MAX:-60}
done
