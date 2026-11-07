#!/bin/sh
cd /Users/tomblackburn/Developer/rh-lean
LP=$PWD/work_scan/build:$(lake env printenv LEAN_PATH)
LEAN=$(lake env which lean)
i=$1
LEAN_PATH=$LP $LEAN work_scan/agent_B5/ax_$i.lean > work_scan/agent_B5/ax_$i.out 2>&1
