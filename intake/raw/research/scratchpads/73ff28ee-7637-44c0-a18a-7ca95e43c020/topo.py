import re, os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'deps.py')).read().split("target = sys.argv[1]")[0])
top = sys.argv[1]
cl = closure(top)
pat = re.compile(r'(?<![\d])(23 ?/ ?48|3 ?/ ?16)(?!\d)|5 ?/ ?6 ?- ?2 ?\* ?d|\(5 ?/ ?6 ?: ?ℝ\)|1 ?/ ?8\b')
hit = {m for m in cl if pat.search(open(path(m)).read())}
# topological order restricted to hit files (by depth in import DAG)
memo = {}
def depth(m):
    if m in memo: return memo[m]
    memo[m] = 0
    d = 1 + max([depth(i) for i in imports.get(m, []) if i in cl] or [0])
    memo[m] = d; return d
for m in sorted(hit, key=depth):
    txt = open(path(m)).read()
    print(depth(m), len(re.findall(pat, txt)), m.replace('OAI.NumberTheory.DirichletL.', ''))
