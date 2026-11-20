#!/bin/sh
# PreToolUse hook (Edit/Write/MultiEdit): block edits to frozen paths and writes outside the repository.
# Exit 2 = block, message on stderr.
# One permitted edit to a committed statement (ARCHITECTURE principle 2, Gate B): its closing line, `by sorry` ->
# `by p2m_exact_reverting @P2MW.S_<id>.solution`, and the two imports that line needs (`P2M.Util`, `Solutions.S_<id>`),
# where <id> is the file's own slug. Checked on the Edit tool's old/new strings; whole-file writes stay blocked.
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
case "$REL" in
  lean-toolchain|lakefile.lean|lake-manifest.json|P2M/Util.lean|statements.lock|verification/*|.github/CODEOWNERS)
    echo "BLOCKED: $REL is frozen (pin, FLT tooling, lock, verification, CODEOWNERS). Change it only on a bump/ or replan/ branch with Tom's explicit yes." >&2; exit 2 ;;
  Theorems/*.lean|Definitions/*.lean)
    if git -C "$ROOT" ls-files --error-unmatch "$REL" >/dev/null 2>&1; then
      if printf '%s' "$INPUT" | REL="$REL" /usr/bin/python3 -c '
import json,sys,os,re
d=json.load(sys.stdin); ti=d.get("tool_input",{}); rel=os.environ["REL"]
m=re.fullmatch(r"Theorems/Thm_([A-Za-z0-9_]+)\.lean",rel)
if not m or d.get("tool_name") not in ("Edit",None) or "content" in ti: sys.exit(1)
slug=m.group(1); old=ti.get("old_string",""); new=ti.get("new_string","")
close=re.fullmatch(r"by\s+p2m_exact_reverting @P2MW\.S_%s\.solution"%re.escape(slug),new.strip())
if old.strip()=="by sorry" and close: sys.exit(0)
if re.fullmatch(r"import [A-Za-z0-9_.]+",old.strip()):
    extra=new.split("\n")
    if len(extra)>1 and extra[0]==old.strip() and all(x in ("import P2M.Util","import Solutions.S_"+slug) for x in extra[1:]): sys.exit(0)
sys.exit(1)'; then exit 0; fi
      echo "BLOCKED: $REL is a committed statement/definition; those are frozen. The only permitted edit is the closing line (by sorry -> by p2m_exact_reverting @P2MW.S_<id>.solution) and its two imports; anything else needs a new node (replan/ branch, Tom's yes)." >&2; exit 2
    fi ;;
esac
exit 0
