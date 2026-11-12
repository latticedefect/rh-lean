#!/bin/sh
# Compiles BornPhoton.lean at the pin against the intake module BornFloor in .lake/intake_build/ (built by
# `/usr/bin/python3 scripts/intake_graph.py build`), saving the output as BornPhoton.out.
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/born_photon
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/BornPhoton.lean" > $D/BornPhoton.out 2>&1 || { cat $D/BornPhoton.out; exit 1; }
cat $D/BornPhoton.out
