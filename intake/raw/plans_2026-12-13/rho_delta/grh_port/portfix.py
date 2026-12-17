"""portfix.py FILE OLD NEW REASON [count]: replace OLD by NEW in FILE (OLD must occur `count` times, default 1);
every line containing a replaced part gets ' -- PORT: REASON' appended (once). OLD/NEW may span lines."""
import sys
f, old, new, reason = sys.argv[1:5]
cnt = int(sys.argv[5]) if len(sys.argv) > 5 else 1
s = open(f, encoding='utf-8').read()
n = s.count(old)
if n != cnt:
    sys.exit(f"{f}: expected {cnt} occurrence(s), found {n}")
out, pos, marked = [], 0, set()
lines_before = 0
res = ''
i = 0
while True:
    j = s.find(old, i)
    if j < 0:
        res += s[i:]; break
    res += s[i:j]
    start_line = res.count('\n')
    res += new
    end_line = res.count('\n')
    marked.update(range(start_line, end_line + 1))
    i = j + len(old)
L = res.split('\n')
tag = f' -- PORT: {reason}'
for k in sorted(marked):
    if '-- PORT:' not in L[k]:
        L[k] = L[k] + tag
open(f, 'w', encoding='utf-8').write('\n'.join(L))
print(f"{f}: {n} replaced, {len(marked)} line(s) tagged")
