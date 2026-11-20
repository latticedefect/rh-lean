#!/bin/sh
# Compile independent level-4 kernel-block modules (KernelBlock4/*.lean) in parallel, J at a time (build_one.sh each), into
# .lake/block4_scratch (gitignored), on top of the built Vendor modules and the KernelBlock4 modules already built. Run from the
# repository root:
#   J=8 sh intake/raw/plans_2026-11-19/block4_kernel/build_par.sh Mod1 Mod2 ...
R=intake/raw/plans_2026-11-19/block4_kernel
O=.lake/block4_scratch
set -- $*   # a zsh caller passes an unquoted list as one argument
mkdir -p $O/KernelBlock4 $O/logs
for m in "$@"; do rm -f $O/logs/$m.log; done
printf '%s\n' "$@" | xargs -n 1 -P "${J:-8}" sh $R/build_one.sh
st=0
for m in "$@"; do
  if [ ! -f $O/logs/$m.log ] || ! grep -q "^exit 0$" $O/logs/$m.log || grep -q "error" $O/logs/$m.log; then
    echo "FAILED: $m"; grep -A8 "error" $O/logs/$m.log 2>/dev/null | head -40; st=1
  fi
done
[ $st = 0 ] && echo "ALL OK"
exit $st
