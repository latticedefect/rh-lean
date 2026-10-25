#!/bin/sh
# PostToolUse hook (Bash): after every shell command, re-check the lock and the forbidden list, so a write that went
# around the Edit hook (shell redirection, cp, mv, sed -i) is caught at once. Exit 2 = surface the failure.
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
cd "$ROOT" || exit 0
msg=""
out=$(sh scripts/lock-check.sh 2>&1) || msg="$msg
$out"
out=$(sh scripts/forbidden-scan.sh 2>&1) || msg="$msg
$out"
if [ -n "$msg" ]; then echo "POST-BASH CHECK FAILED:$msg" >&2; exit 2; fi
exit 0
