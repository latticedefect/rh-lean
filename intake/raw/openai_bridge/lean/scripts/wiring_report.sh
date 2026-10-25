#!/bin/zsh
# Lean wiring report: for every Bridge or thesis (OAI/Thesis/RHProof) theorem concluding RH / ζ(s) ≠ 0 / β ≤ θ, its sorry
# leaves, Prop hypotheses and non-standard axioms.
# Usage (from lean/): scripts/wiring_report.sh   (build Bridge and OAI.Thesis.RHProof first; writes scripts/wiring_report.txt)
cd "$(dirname "$0")/.."
OUT=.lake/build/WiringReportRun.lean
{ for f in $(find OAI/Bridge OAI/Thesis/RHProof -name "*.lean" | sort); do echo "import ${${f%.lean}//\//.}"; done; cat scripts/WiringReport.lean; } > $OUT
lake env lean $OUT 2>&1 | grep -v "local changes" > scripts/wiring_report.txt
cat scripts/wiring_report.txt
