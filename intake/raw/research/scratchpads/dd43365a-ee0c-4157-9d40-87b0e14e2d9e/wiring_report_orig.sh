#!/bin/zsh
# Lean wiring report: for every Bridge theorem concluding RH / ζ(s) ≠ 0 / β ≤ θ, its sorry leaves and Prop hypotheses.
# Usage (from lean/): scripts/wiring_report.sh   (builds Bridge first if needed; writes scripts/wiring_report.txt)
cd "$(dirname "$0")/.."
OUT=.lake/build/WiringReportRun.lean
{ for f in $(find OAI/Bridge -name "*.lean" | sort); do echo "import ${${f%.lean}//\//.}"; done; cat scripts/WiringReport.lean; } > $OUT
lake env lean $OUT 2>&1 | grep -v "local changes" > scripts/wiring_report.txt
cat scripts/wiring_report.txt
