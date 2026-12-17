#!/bin/sh
W=/private/tmp/claude-501/s/824713970963/scratchpad/intake/work
cd /Users/tomblackburn/Developer/rh-lean
cat $W/ax_todo.txt | xargs -P 3 -I{} sh -c "/usr/bin/python3 $W/axioms.py {} 2>&1 | cut -c1-400" > $W/axall.out
echo ALLDONE >> $W/axall.out
