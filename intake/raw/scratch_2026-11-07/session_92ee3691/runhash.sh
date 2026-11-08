#!/bin/sh
cd /Users/tomblackburn/Developer/rh-lean
M=$1
sed "s/MODNAME/$M/g" work_scan/agent_B8/hash_tmpl.lean > work_scan/agent_B8/hash_$M.lean
LEAN_PATH=$PWD/work_scan/build:$(lake env printenv LEAN_PATH) $(lake env which lean) work_scan/agent_B8/hash_$M.lean > work_scan/agent_B8/hash_$M.out 2>&1
