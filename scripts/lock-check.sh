#!/bin/sh
# Fail if any committed statement file differs from statements.lock, or if a locked statement is missing.
set -e; cd "$(dirname "$0")/.."
[ -f statements.lock ] || { echo "statements.lock missing" >&2; exit 1; }
fail=0
grep '\.lean$' statements.lock | while read -r sum f; do
  if [ ! -f "$f" ]; then echo "LOCK: $f is locked but missing" >&2; exit 1; fi
  cur=$(shasum -a 256 "$f" | cut -d' ' -f1)
  [ "$cur" = "$sum" ] || { echo "LOCK: $f changed since it was locked" >&2; exit 1; }
done || fail=1
for f in $({ find Theorems -name '*.lean'; if [ -d Vendor/Whole ]; then find Vendor/Whole -name '*.lean'; fi; } | sort); do
  grep -q " $f\$" statements.lock || { echo "LOCK: $f is not in statements.lock (run scripts/lock-update.sh in a statement-change commit)" >&2; fail=1; }
done
[ $fail -eq 0 ] && echo "lock-check: ok"
exit $fail
