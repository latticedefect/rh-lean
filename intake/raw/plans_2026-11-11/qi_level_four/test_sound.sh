#!/bin/sh
# Compiles CheckSound.lean at the pin against the CheckComp module built by build_check.sh (.lake/intake_build/).
set -e
cd "$(dirname "$0")/../../../.."
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean intake/raw/plans_2026-11-11/qi_level_four/CheckSound.lean"
