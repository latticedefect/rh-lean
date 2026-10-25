#!/bin/sh
# PreToolUse hook (Edit/Write/MultiEdit): block edits to frozen paths. Exit 2 = block, message on stderr.
ROOT="${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/../.." && pwd)}"
FILE=$(python3 -c 'import json,sys; d=json.load(sys.stdin); print(d.get("tool_input",{}).get("file_path",""))' 2>/dev/null)
[ -z "$FILE" ] && exit 0
case "$FILE" in /*) REL="${FILE#$ROOT/}" ;; *) REL="$FILE" ;; esac
case "$REL" in
  lean-toolchain|lakefile.lean|lake-manifest.json|P2M/Util.lean|statements.lock|verification/*|.github/CODEOWNERS)
    echo "BLOCKED: $REL is frozen (pin, FLT tooling, lock, verification, CODEOWNERS). Change it only on a bump/ or replan/ branch with Tom's explicit yes." >&2; exit 2 ;;
  Theorems/*.lean)
    if git -C "$ROOT" ls-files --error-unmatch "$REL" >/dev/null 2>&1; then
      echo "BLOCKED: $REL is a committed statement; statements are frozen. Add a new node instead (replan/ branch, Tom's yes)." >&2; exit 2
    fi ;;
esac
exit 0
