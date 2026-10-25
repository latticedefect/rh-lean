#!/bin/sh
# PreToolUse hook (Edit/Write/MultiEdit): block edits to frozen paths and writes outside the repository.
# Exit 2 = block, message on stderr.
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
FILE=$(/usr/bin/python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("tool_input",{}).get("file_path",""))' 2>/dev/null)
[ -z "$FILE" ] && exit 0
case "$FILE" in /*) ABS="$FILE" ;; *) ABS="$ROOT/$FILE" ;; esac
# resolve .. without requiring the file to exist
ABS=$(/usr/bin/python3 -c 'import os,sys; print(os.path.normpath(sys.argv[1]))' "$ABS")
case "$ABS" in
  "$ROOT"/*) REL="${ABS#$ROOT/}" ;;
  *) echo "BLOCKED: write outside the repository ($ABS). Lean and notes are written only inside rh-lean." >&2; exit 2 ;;
esac
case "$REL" in
  lean-toolchain|lakefile.lean|lake-manifest.json|P2M/Util.lean|statements.lock|verification/*|.github/CODEOWNERS)
    echo "BLOCKED: $REL is frozen (pin, FLT tooling, lock, verification, CODEOWNERS). Change it only on a bump/ or replan/ branch with Tom's explicit yes." >&2; exit 2 ;;
  Theorems/*.lean|Definitions/*.lean)
    if git -C "$ROOT" ls-files --error-unmatch "$REL" >/dev/null 2>&1; then
      echo "BLOCKED: $REL is a committed statement/definition; those are frozen. Add a new node or bundle instead (replan/ branch, Tom's yes)." >&2; exit 2
    fi ;;
esac
exit 0
