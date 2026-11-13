#!/bin/sh
# Compiles a file of this folder at the pin against the modules in .lake/intake_build_oddcheck/ (built by build.sh),
# without writing an olean, saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-12/odd_prime_two/check/test.sh OddCheckSound
set -e
cd "$(dirname "$0")/../../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two/check
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build_oddcheck lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
