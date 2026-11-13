#!/bin/sh
# Compiles OddPrimeTwoLevel.lean at the pin, saving Lean's output beside it as OddPrimeTwoLevel.out. LEAN_PATH adds
# .lake/intake_build (the module OddPrimeTwo, built by `/usr/bin/python3 scripts/intake_graph.py build`) and
# .lake/intake_build_oddcheck (the certificate modules, built by check/build.sh or check/build_all.sh).
# Usage (repository root): sh intake/raw/plans_2026-11-12/odd_prime_two/test_level.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/.lake/intake_build_oddcheck lean $D/OddPrimeTwoLevel.lean" > $D/OddPrimeTwoLevel.out 2>&1 || { cat $D/OddPrimeTwoLevel.out; exit 1; }
cat $D/OddPrimeTwoLevel.out
