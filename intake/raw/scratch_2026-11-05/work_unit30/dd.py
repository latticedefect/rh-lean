# dedup analysis: chunks of each intake file, owner/later pairs, closure rule (ii)
import re,sys,json,hashlib,collections
sys.path.insert(0,'/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad')
import chunks as C
ORDER=['BK','OP','TH','PL','DE','BD','MO','HE','LM','LP']
def norm(t):
    t=C.strip(t)
    for q in ['RH.Thesis.Throat.','HurwitzZeta.','RH.Thesis.']: t=t.replace(q,'')
    return t
CH={}
for k in ORDER:
    L,ch=C.chunks(C.FILES[k])
    CH[k]=[(s,e,kind,name,norm('\n'.join(L[s-1:e])),'\n'.join(L[s-1:e])) for s,e,kind,name in ch]
def toks(t): return set(re.findall(r"[A-Za-z_][\w'ℝ.]*",t))
def analyse(later,owners):
    mine={name:(s,e,n) for s,e,k,name,n,raw in CH[later]}
    same={}
    for name,(s,e,n) in mine.items():
        for o in owners:
            for s2,e2,k2,n2,nn,raw in CH[o]:
                if n2==name and nn==n: same[name]=o
    ch=True
    while ch:
        ch=False
        for name in list(same):
            s,e,n=mine[name]
            T={x.split('.')[-1] for x in toks(n)}
            bad=[m for m in mine if m!=name and m in T and m not in same]
            if bad: print('  drop',later,name,'because mentions',bad); del same[name]; ch=True
    return same
if __name__=='__main__':
    spec={'OP':[],'TH':['BK'],'PL':['BK'],'DE':[],'BD':['BK','OP','TH','PL','DE'],'MO':['BK','TH','PL','DE','BD'],'HE':['BK','TH','PL','DE','BD','MO'],'LM':[],'LP':['BK','TH','PL','DE','BD','MO','HE']}
    out={}
    for l,o in spec.items():
        s=analyse(l,o); out[l]=s
        print(l,len(s),s)
