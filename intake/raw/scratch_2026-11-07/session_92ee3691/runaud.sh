#!/bin/sh
# usage: runaud.sh Module
cd /Users/tomblackburn/Developer/rh-lean
M=$1
F=work_scan/agent_B8/aud_$M.lean
sed "s/MODNAME/$M/g" work_scan/agent_B8/tmpl.lean > $F
LEAN_PATH=$PWD/work_scan/build:$(lake env printenv LEAN_PATH) $(lake env which lean) $F > work_scan/agent_B8/aud_$M.out 2>&1
