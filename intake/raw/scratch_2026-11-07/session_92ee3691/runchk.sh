#!/bin/sh
cd /Users/tomblackburn/Developer/rh-lean
F=work_scan/agent_B8/chk_$1.lean
LEAN_PATH=$PWD/work_scan/build:$(lake env printenv LEAN_PATH) timeout 900 $(lake env which lean) $F > work_scan/agent_B8/chk_$1.out 2>&1
