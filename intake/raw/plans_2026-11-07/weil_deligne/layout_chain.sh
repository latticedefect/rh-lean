# layout_chain.sh <out> <file1> <file2> ...: the imports of all files, then each body in order (`#print` lines dropped
# except the last file's). No proof is changed.
O="$1"; shift; LAST=""; for f in "$@"; do LAST="$f"; done
{ for f in "$@"; do grep -E '^import ' "$f"; done
  for f in "$@"; do if [ "$f" = "$LAST" ]; then grep -vE '^import ' "$f"; else grep -vE '^import |^#print' "$f"; fi; done
} > "$O"
