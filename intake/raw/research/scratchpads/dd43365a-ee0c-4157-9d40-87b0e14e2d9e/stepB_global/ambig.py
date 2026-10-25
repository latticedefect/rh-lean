import os, re
ROOT='/Users/tomblackburn/Developer/new-physics/openai-math/lean'
cache={}
def imps(m):
    if m in cache: return cache[m]
    p=os.path.join(ROOT, m.replace('.','/')+'.lean')
    r=[l.split()[1] for l in open(p) if l.startswith('import ')] if os.path.exists(p) else []
    cache[m]=r; return r
def closure(m):
    seen=set(); st=[m]
    while st:
        x=st.pop()
        for i in imps(x):
            if i.startswith('OAI') and i not in seen: seen.add(i); st.append(i)
    return seen
IA='OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate'
IF='OAI.NumberTheory.DirichletL.Detector.IdealFactorization'
D=os.path.join(ROOT,'OAI/Bridge/DescentB')
for dp,_,fs in os.walk(D):
    for f in fs:
        p=os.path.join(dp,f); t=open(p).read()
        opens=' '.join(l for l in t.split('\n') if l.startswith('open '))
        if not re.search(r'\bHeckeInverseAmplification\b', opens): continue
        uses=len(re.findall(r"(?<![\w.'])PrimeIdeal(?![\w'])", t))
        if uses==0: continue
        rel=os.path.relpath(p,D)[:-5]
        trunk='OAI.NumberTheory.DirichletL.'+rel.replace('/','.')
        cl=closure(trunk)
        print(rel, 'uses',uses,'trunkIA',IA in cl,'trunkIF',IF in cl, 'opensPP', bool(re.search(r'\bProbePhysical\b',opens)))
