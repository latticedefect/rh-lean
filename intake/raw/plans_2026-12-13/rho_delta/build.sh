#!/bin/sh
# Compiles AdmissibleFields.lean against the glued genus's modules in .lake/glued_genus_scratch/ (IndexTwo, Cyclotomic16 and
# what they import; made by intake/raw/plans_2026-12-12/glued_genus/build.sh, run first when they are missing).
# Output: AdmissibleFields.out (13 #print axioms lines).
# The grh-compact port (grh_port/, 423 modules into .lake/rho_delta_scratch/) is not built here: it needs
# glued_genus/grh_port built, about an hour of compiling and its drift repairs (grh_port/NOTES in ../NOTES.md). Run it alone,
# at 2 jobs, with nothing else compiling (6 jobs beside other builds ran the machine out of memory):
#   lake env /usr/bin/python3 -I intake/raw/plans_2026-12-13/rho_delta/grh_port/build.py 2
# Usage (repository root): sh intake/raw/plans_2026-12-13/rho_delta/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/rho_delta
O=.lake/glued_genus_scratch
if [ ! -f $O/IndexTwo.olean ] || [ ! -f $O/Cyclotomic16.olean ]; then
  sh intake/raw/plans_2026-12-12/glued_genus/build.sh > /dev/null
fi
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean $D/AdmissibleFields.lean" > $D/AdmissibleFields.out 2>&1 || { cat $D/AdmissibleFields.out; exit 1; }
echo "== AdmissibleFields: $(( $(date +%s) - t0 )) s"
cat $D/AdmissibleFields.out
