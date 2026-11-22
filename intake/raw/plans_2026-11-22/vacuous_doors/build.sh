#!/bin/sh
# Regenerate and check VacuousDoors.lean; its output VacuousDoors.out is what scripts/routes.py reads. Run from the repo root.
set -e
/usr/bin/python3 -I intake/raw/plans_2026-11-22/vacuous_doors/gen.py
lake env lean intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.lean > intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.out 2>&1
grep -c 'VACUOUS' intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.out
