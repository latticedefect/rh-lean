"""Writes src/Alpoge/<File>.lean from upstream/<File>.lean (Levent Alpöge's statements_only release).
Each copy is the upstream text with three changes, each marked `-- PORT:`:
1. the declarations are wrapped in `namespace Alpoge` (after the imports, or after `@[expose] public section` in the one
   module-system file) and `end Alpoge` at the end, so every name is `Alpoge.<...>`; an anonymous section the file
   leaves open to its end is closed first;
2. `theorem statement : Statement := sorry` is left out: the statements are open claims, used as hypotheses;
3. EDITS: (file, upstream text, ours) repairs for the difference between Alpöge's Mathlib and ours (0df444a).
Usage (repository root): python3 -I intake/raw/plans_2026-12-13/alpoge_statements/prepare.py
"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
UP = os.path.join(HERE, 'upstream'); SRC = os.path.join(HERE, 'src', 'Alpoge')
EDITS = []
SORRY = 'theorem statement : Statement := sorry'
os.makedirs(SRC, exist_ok=True)
for f in sorted(os.listdir(UP)):
    if not f.endswith('.lean'): continue
    t = open(os.path.join(UP, f), encoding='utf-8').read()
    assert t.count(SORRY) == 1, f
    t = t.replace(SORRY, '-- PORT: their `theorem statement : Statement` is left out, proof absent upstream (an open claim, used as a hypothesis)')
    lines = t.split('\n')
    if lines[0].strip() == 'module':
        k = next(i for i, l in enumerate(lines) if l.startswith('@[expose] public section'))
    else:
        k = max(i for i, l in enumerate(lines) if re.match(r'^(public\s+)?import\s', l))
    lines.insert(k + 1, '\nnamespace Alpoge  -- PORT: every name of this file is under `Alpoge`')
    body = lines[k + 1:]
    opened = sum(1 for l in body if re.match(r'^\s*(noncomputable\s+)?(public\s+)?section\s*$', l))
    closed = sum(1 for l in body if re.match(r'^\s*end\s*$', l))
    tail = ''.join('end  -- PORT: closes their anonymous section, left open to the end of the file\n'
                   for _ in range(opened - closed))
    t = '\n'.join(lines).rstrip('\n') + '\n\n' + tail + 'end Alpoge  -- PORT: see the namespace line\n'
    for (ef, a, b) in EDITS:
        if ef == f:
            assert t.count(a) == 1, (f, a)
            t = t.replace(a, b)
    open(os.path.join(SRC, f), 'w', encoding='utf-8').write(t)
print('written', len([f for f in os.listdir(SRC) if f.endswith('.lean')]))
