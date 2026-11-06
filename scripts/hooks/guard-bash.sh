#!/bin/sh
# PreToolUse hook (Bash): block pushes to main, force pushes, and machine-level changes. Commits on main are the workflow
# (Tom 2026-11-06: "should be main and just saving it"; "YES change the rules").
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
CMD=$(/usr/bin/python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("tool_input",{}).get("command",""))' 2>/dev/null)
[ -z "$CMD" ] && exit 0
block() { echo "BLOCKED: $1" >&2; exit 2; }
echo "$CMD" | grep -qE '(^|[;&|[:space:]])git[[:space:]]+push[^;&|]*(--force|-f([[:space:]]|$)|\+)' && block "force push"
echo "$CMD" | grep -qE '(^|[;&|[:space:]])git[[:space:]]+push[^;&|]*([[:space:]]main([[:space:]]|$)|:main)' && block "push to main (open a PR from a branch)"
echo "$CMD" | grep -qE '(^|[;&|[:space:]])(sudo|brew|pip|pip3|pipx)([[:space:]]|$)' && block "machine-level change ($CMD) — ask Tom, he runs it"
echo "$CMD" | grep -qE '(^|[;&|[:space:]])uv[[:space:]]+tool([[:space:]]|$)' && block "uv tool install/uninstall — ask Tom"
echo "$CMD" | grep -qE '(^|[;&|[:space:]])elan[[:space:]]+(toolchain|default|install)' && block "toolchain change — ask Tom"
exit 0
