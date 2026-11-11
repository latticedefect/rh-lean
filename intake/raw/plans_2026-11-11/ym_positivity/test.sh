#!/bin/sh
# Compiles WeilKernel.lean at the pin against the YM cluster built by build_ym_cluster.sh (.lake/intake_ym/).
set -e
cd "$(dirname "$0")/../../../.."
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_ym lean intake/raw/plans_2026-11-11/ym_positivity/WeilKernel.lean"
