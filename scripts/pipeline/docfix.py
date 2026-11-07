"""Docstring repair for frozen statements (Tom 2026-11-06: "no poison or garbage in the doc strings", "clean this up").

  /usr/bin/python3 scripts/pipeline/docfix.py <table.tsv> <unitNN> [<unitNN> ...] [--write]

Units 34-39 pasted the triage's route/role columns ("NEW-door ...", "proved; d≥3 open", "sealed", file names) after
" Proof path: " in their statement docstrings. <table.tsv> (raw, clean; reviewed) maps each raw text to a clean phrase;
an empty clean removes the proof-path sentence. A raw text with no row stops the run. Only docstrings change: each file
with its docstrings removed must be byte-identical before and after. Without --write nothing is written.
"""
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
args = [a for a in sys.argv[1:] if a != '--write']; WRITE = '--write' in sys.argv
T = {}
for l in open(os.path.join(REPO, args[0]), encoding='utf-8').read().rstrip('\n').split('\n')[1:]:
    k, v = l.split('\t'); T[k] = v.strip()
DOC = re.compile(r'/--(.*?)-/', re.S)
def strip_docs(t): return DOC.sub('', t)
changed = 0; missing = set()
for u in args[1:]:
    for n in json.load(open(os.path.join(REPO, 'scripts/pipeline/units', u + '.json')))['nodes']:
        p = os.path.join(REPO, 'Theorems', f"Thm_{n.get('id', n['rh'].replace('.', '_'))}.lean")
        t = open(p, encoding='utf-8').read()
        def fix(m):
            d = m.group(1); i = d.find(' Proof path: ')
            if i < 0: return m.group(0)
            raw = d[i + len(' Proof path: '):].strip().rstrip()
            if raw not in T: missing.add(raw); return m.group(0)
            c = T[raw]
            return '/--' + d[:i] + ((' Proof path: ' + c.rstrip('.') + '.') if c else '') + ' -/'
        nt = DOC.sub(fix, t)
        assert strip_docs(nt) == strip_docs(t), ('a change outside a docstring', p)
        if nt != t:
            changed += 1
            if WRITE: open(p, 'w', encoding='utf-8').write(nt)
assert not missing, ('raw proof-path texts with no reviewed row', len(missing), sorted(missing)[:3])
print(f"{changed} statement files {'rewritten' if WRITE else 'would change'}")
