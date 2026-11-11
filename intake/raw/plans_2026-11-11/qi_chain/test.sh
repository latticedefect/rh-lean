#!/bin/sh
# Compiles QiChain.lean at the pin against the DedekindGaussian module built by build.sh (.lake/intake_build/).
set -e
cd "$(dirname "$0")/../../../.."
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean intake/raw/plans_2026-11-11/qi_chain/QiChain.lean"
