import os,re
P='/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/'
bad=[]
tot=0
for dp,_,fs in os.walk(P):
    for f in fs:
        if not f.endswith('.lean'): continue
        L=open(dp+'/'+f).read().split('\n')
        for i,l in enumerate(L):
            if 'using!' in l:
                tot+=1
                ctx='\n'.join(L[max(0,i-8):i+1])
                # nearest preceding tactic keyword
                idx=max(ctx.rfind('simpa'),-1)
                other=[ctx.rfind(k) for k in ('choose ','obtain ','induction ','filter_upwards','rcases ','cases ','convert ','refine ')]
                if idx<0 or max(other)>idx: bad.append((os.path.relpath(dp+'/'+f,P),i+1,l.strip()))
print(tot,'total using!;',len(bad),'suspicious')
for b in bad: print(b)
