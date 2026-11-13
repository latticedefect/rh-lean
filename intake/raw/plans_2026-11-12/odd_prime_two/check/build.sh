#!/bin/sh
# Compiles a module of this folder at the pin into .lake/intake_build_oddcheck/<Module>.olean (gitignored), against the
# repository's build and the modules already there, saving Lean's output beside the source as <Module>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-12/odd_prime_two/check/build.sh OddCertDefs
set -e
cd "$(dirname "$0")/../../../../.."
D=intake/raw/plans_2026-11-12/odd_prime_two/check
OUT=.lake/intake_build_oddcheck
mkdir -p $OUT
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$OUT lean --root=$D -o $OUT/$1.olean -i $OUT/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
