"""Add `import <mod> -- PORT: <reason>` after a file's first import line, once."""
import sys
mod, reason = sys.argv[1], sys.argv[2]
for p in sys.argv[3:]:
    s = open(p).read()
    if f'import {mod}\n' in s or f'import {mod} ' in s:
        print('has', p); continue
    assert s.startswith('import ')
    i = s.index('\n') + 1
    open(p, 'w').write(s[:i] + f"import {mod} -- PORT: {reason}\n" + s[i:])
    print('added', p)
