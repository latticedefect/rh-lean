#!/bin/sh
# Compiles Lean at the pin, saving Lean's output in this folder as a .out file.
# Usage (repository root):
#   sh intake/raw/plans_2026-11-12/tower_limit/test.sh <File>          compile <File>.lean of this folder against the intake
#                                                                       modules in .lake/intake_build/ and this folder's
#                                                                       modules in .lake/intake_build_tower/ (<File>.out)
#   sh intake/raw/plans_2026-11-12/tower_limit/test.sh <File> build    the same, also writing the module <File> into
#                                                                       .lake/intake_build_tower/
#   sh intake/raw/plans_2026-11-12/tower_limit/test.sh recheck <path>  compile an intake file in place, as it stands
#                                                                       (recheck_<name>.out)
# One Lean process at a time.
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/tower_limit
O=.lake/intake_build_tower
mkdir -p $O
if [ "$1" = recheck ]; then
  N=$(basename "$2" .lean)
  lake env lean "$2" > $D/recheck_$N.out 2>&1 || { cat $D/recheck_$N.out; exit 1; }
  cat $D/recheck_$N.out
  exit 0
fi
if [ "$2" = build ]; then
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/$O lean --root=$D -o $O/$1.olean -i $O/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
else
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/$O lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
fi
cat $D/$1.out
