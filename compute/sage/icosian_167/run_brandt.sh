#!/bin/sh
# Brandt matrices at the inert (3) and both primes above 11, 19, 29, 31 (pi_P = x + y*phi, totally positive), in parallel.
# Usage (repo root): sh compute/sage/icosian_167/run_brandt.sh compute/receipts/2026-10-30_icosian_167/data
D=$1
S=compute/sage/icosian_167/ic_classes.py
sage -python $S brandt $D 3 3 0 3 1 > $D/B_3.log 2>&1 &
sage -python $S brandt $D 11a 3 1 11 0 > $D/B_11a.log 2>&1 &
sage -python $S brandt $D 11b 4 -1 11 0 > $D/B_11b.log 2>&1 &
sage -python $S brandt $D 19a 4 1 19 0 > $D/B_19a.log 2>&1 &
sage -python $S brandt $D 19b 5 -1 19 0 > $D/B_19b.log 2>&1 &
sage -python $S brandt $D 29a 5 1 29 0 > $D/B_29a.log 2>&1 &
sage -python $S brandt $D 29b 6 -1 29 0 > $D/B_29b.log 2>&1 &
sage -python $S brandt $D 31a 5 2 31 0 > $D/B_31a.log 2>&1 &
sage -python $S brandt $D 31b 7 -2 31 0 > $D/B_31b.log 2>&1 &
wait
