#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
sage_bin="${SAGE_BIN:-sage}"
command -v "$sage_bin" >/dev/null
export DOT_SAGE="${DOT_SAGE:-${TMPDIR:-/tmp}/codex-section2-sage}"
mkdir -p "$DOT_SAGE" _out/section2_verified

for stem in \
  165_section2_exact_signature \
  166_section2_ghost_observable \
  167_section2_generators_cpt_kinetic
do
  printf '\n== %s ==\n' "$stem"
  "$sage_bin" "$stem.sage" 2>&1 | tee "_out/section2_verified/$stem.out.txt"
done

printf '\nAll section 2 checks passed.\n'
