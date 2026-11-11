#!/bin/sh
# Compiles HurwitzWilson.lean at the pin against the YM cluster (run ../ym_positivity/build_ym_cluster.sh first).
set -e
cd "$(dirname "$0")/../../../.."
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_ym lean intake/raw/plans_2026-11-11/hurwitz_wilson/HurwitzWilson.lean"
