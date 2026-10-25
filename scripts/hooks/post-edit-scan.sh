#!/bin/sh
# PostToolUse hook (Edit/Write/MultiEdit): after a .lean write, run the forbidden-construct scan.
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
FILE=$(/usr/bin/python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("tool_input",{}).get("file_path",""))' 2>/dev/null)
case "$FILE" in *.lean) sh "$ROOT/scripts/forbidden-scan.sh" >/dev/null 2>&1 || { echo "forbidden construct introduced; see scripts/forbidden-scan.sh" >&2; exit 2; } ;; esac
exit 0
