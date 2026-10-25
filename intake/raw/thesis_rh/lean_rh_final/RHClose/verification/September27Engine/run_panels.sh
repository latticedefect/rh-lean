#!/bin/zsh
# run_panels.sh (2026-09-27): compile the 120 band-panel data modules (1 lane), then the 120 check modules (2 lanes),
# each under the footprint watchdog (6 GB cap per job); records in panels_all_runs.jsonl.
cd "/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final"
D=RHClose/verification/September27Engine
RUN="/Users/tbids/Projects/New Physics/thesis_final/scripts/run_capped.py"
DMODS=(); CMODS=()
for p in $(seq -f "%03g" 0 119); do DMODS+=("RHClose.BandPanels.D$p"); CMODS+=("RHClose.BandPanels.C$p"); done
python3 "$RUN" --cwd "$PWD" --record $D/panels_all_runs.jsonl --log-prefix $D/panelsD_ --lanes 1 -- python3 RHClose/verification/September26Zeta5/check_selected.py --memory 6144 {} "${DMODS[@]}"
python3 "$RUN" --cwd "$PWD" --record $D/panels_all_runs.jsonl --log-prefix $D/panelsC_ --lanes 2 -- python3 RHClose/verification/September26Zeta5/check_selected.py --memory 6144 {} "${CMODS[@]}"
echo ALL_DONE
