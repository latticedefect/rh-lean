#!/bin/sh
# PreToolUse hook (Edit/Write/MultiEdit): block writes outside the repository. Exit 2 = block, message on stderr.
# The frozen-path block and the block on committed statements are removed (Tom 2026-11-21: "remove the frozen bullshit",
# "remove all the fucking lock and frozen shit").
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
INPUT=$(cat)
FILE=$(printf '%s' "$INPUT" | /usr/bin/python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("tool_input",{}).get("file_path",""))' 2>/dev/null)
[ -z "$FILE" ] && exit 0
case "$FILE" in /*) ABS="$FILE" ;; *) ABS="$ROOT/$FILE" ;; esac
# resolve .. without requiring the file to exist
ABS=$(/usr/bin/python3 -c 'import os,sys; print(os.path.normpath(sys.argv[1]))' "$ABS")
# The one place outside the repository that may be written (Tom 2026-11-20: "change the memory note blocker"):
# this project's Claude Code memory notes, `~/.claude/projects/<project slug>/memory/*.md`.
MEM="$HOME/.claude/projects/$(printf '%s' "$ROOT" | sed 's/[^A-Za-z0-9]/-/g')/memory"
case "$ABS" in
  "$MEM"/*.md) exit 0 ;;
esac
case "$ABS" in
  "$ROOT"/*) REL="${ABS#$ROOT/}" ;;
  *) echo "BLOCKED: write outside the repository ($ABS). Lean and notes are written only inside rh-lean." >&2; exit 2 ;;
esac
exit 0
