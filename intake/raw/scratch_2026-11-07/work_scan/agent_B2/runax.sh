#!/bin/sh
cd /Users/tomblackburn/Developer/rh-lean
m=$1; o=$2
sed "s/MODULE/$m/g" work_scan/agent_B2/ax_template.lean > work_scan/agent_B2/ax_run_$o.lean
LEAN_PATH=$PWD/work_scan/build:$(lake env printenv LEAN_PATH) timeout 900 $(lake env which lean) work_scan/agent_B2/ax_run_$o.lean > work_scan/agent_B2/ax_$o.txt 2>&1
