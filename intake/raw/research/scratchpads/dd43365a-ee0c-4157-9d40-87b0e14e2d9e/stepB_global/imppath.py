import os, sys
ROOT='/Users/tomblackburn/Developer/new-physics/openai-math/lean'
def imps(m):
    p=os.path.join(ROOT, m.replace('.','/')+'.lean')
    if not os.path.exists(p): return []
    return [l.split()[1] for l in open(p) if l.startswith('import ')]
def path(src, dst):
    from collections import deque
    prev={src:None}; q=deque([src])
    while q:
        m=q.popleft()
        if m==dst:
            out=[]
            while m: out.append(m); m=prev[m]
            return out[::-1]
        for i in imps(m):
            if i.startswith('OAI') and i not in prev:
                prev[i]=m; q.append(i)
    return None
for src in sys.argv[2:]:
    print(src, '->', path(src, sys.argv[1]))
