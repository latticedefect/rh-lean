"""Add `import Lib.PortShimNew -- PORT: <reason>` after a file's first import line."""
import sys
p, reason = sys.argv[1], sys.argv[2]
s = open(p).read()
if 'import Lib.PortShimNew' in s:
    print('already imports the shim'); sys.exit()
i = s.index('\n') + 1
assert s.startswith('import ')
s = s[:i] + f"import Lib.PortShimNew -- PORT: {reason} (their name; ours spells it differently, see PortShimNew)\n" + s[i:]
open(p, 'w').write(s)
print('added')
