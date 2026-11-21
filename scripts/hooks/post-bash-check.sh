#!/bin/sh
# PostToolUse hook (Bash): after every shell command, re-check the forbidden list, so a write that went around the Edit
# hook (shell redirection, cp, mv, sed -i) is caught at once. Exit 2 = surface the failure. The statement lock and its
# check are removed (Tom 2026-11-21: "get rid of all this lock bullshit", "its too slow").
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
cd "$ROOT" || exit 0
msg=""
out=$(sh scripts/forbidden-scan.sh 2>&1) || msg="$msg
$out"
if [ -n "$msg" ]; then echo "POST-BASH CHECK FAILED:$msg" >&2; exit 2; fi
exit 0
