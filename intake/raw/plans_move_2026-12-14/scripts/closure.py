import os, re, sys
R='/Users/tomblackburn/Developer/rh-lean'
os.chdir(R)
B='.lake/build/lib/lean/'
def path(m): return m.replace('.','/')+'.lean'
def imports(p):
    out=[]
    for line in open(p,errors='replace'):
        s=line.strip()
        if s.startswith('import '):
            out+= [t for t in s.split()[1:] if t!='import']
        elif s and not s.startswith('--') and not s.startswith('/-') and not s.startswith('module') and not s.startswith('prelude') and not s.startswith('public import'):
            if not s.startswith('import'): 
                # stop at first non-import, non-comment line (approx)
                if not s.startswith('-') and not s.startswith('*'): break
    return out
def unbuilt(mods):
    seen=set(); un=[]
    st=list(mods)
    while st:
        m=st.pop()
        if m in seen: continue
        seen.add(m)
        if m.split('.')[0] in ('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq','Plausible','ProofWidgets','LeanSearchClient','ImportGraph','Architect','LeanArchitect','Checkdecls'): continue
        p=path(m)
        if not os.path.exists(p): un.append(('MISSING',m)); continue
        if not os.path.exists(B+m.replace('.','/')+'.olean'):
            un.append(('UNBUILT',m))
            st+=imports(p)
    return un
if __name__=='__main__':
    for x in unbuilt(sys.argv[1:]): print(*x)
