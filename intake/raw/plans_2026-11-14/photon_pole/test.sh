#!/bin/sh
# Compiles a file of this folder at the pin against the sealed statements (`lake build` first), saving Lean's output
# beside it as <file>.out. The file imports Mathlib and sealed modules only, no other intake file.
# Usage (repository root): sh intake/raw/plans_2026-11-14/photon_pole/test.sh PhotonPole
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-14/photon_pole
lake env lean $D/$1.lean > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
