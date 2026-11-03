import re,os,sys,json
R='/Users/tomblackburn/Developer/rh-lean'
SRC=R+'/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port'
mods={}
for dp,_,fs in os.walk(SRC+'/SpherePacking'):
    for f in fs:
        if f.endswith('.lean'):
            m=os.path.relpath(dp+'/'+f,SRC)[:-5].replace('/','.')
            mods[m]=dp+'/'+f
def deps(m):
    import re
    t=open(mods[m]).read()
    t=re.sub(r'/-.*?-/','',t,flags=re.S)
    out=re.findall(r'^(?:public\s+|meta\s+)*import\s+(?:all\s+)?(SpherePacking[\w.]*)',t,flags=re.M)
    ext=re.findall(r'^(?:public\s+|meta\s+)*import\s+(?:all\s+)?(?!SpherePacking)([\w.]+)',t,flags=re.M)
    return out,ext
G={m:deps(m)[0] for m in mods}
def closure(roots):
    seen=set();st=list(roots)
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); st+=G[x]
    return seen
def topo(S):
    order=[];vis=set()
    def v(x):
        if x in vis: return
        vis.add(x)
        for d in sorted(G[x]): v(d)
        order.append(x)
    for x in sorted(S): v(x)
    return order
if __name__=='__main__' and False:
    json.dump(G,open('graph.json','w'))
    d8=closure(['SpherePacking.Dim8.MainTheorem'])
    print(len(mods),'modules; Dim8.MainTheorem closure',len(d8))
    open('order_d8.txt','w').write('\n'.join(topo(d8))+'\n')
    open('order_all.txt','w').write('\n'.join(topo(set(mods)-{'SpherePacking'}))+'\n')
    for r in ['SpherePacking.Dim24.MainTheorem','SpherePacking.Dim8.UpperBound','SpherePacking.Dim8.ScaledMagic']:
        print(r,len(closure([r])))
    print(sorted(m for m in mods if m.startswith('SpherePacking.Dim8') and m not in d8))
    # ext imports
    ex=set()
    for m in mods: ex|=set(deps(m)[1])
    print(len(ex))
    json.dump(sorted(ex),open('ext_imports.json','w'))
