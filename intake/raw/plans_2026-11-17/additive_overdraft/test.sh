#!/bin/sh
# Compiles a file of this folder at the pin against the sealed statements and the intake module `SectionsLevel`
# (from .lake/intake_build/, built by `/usr/bin/python3 scripts/intake_graph.py build`), saving Lean's output beside it
# as <file>.out. Usage (repository root): sh intake/raw/plans_2026-11-17/additive_overdraft/test.sh PoleWeight
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-17/additive_overdraft
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
