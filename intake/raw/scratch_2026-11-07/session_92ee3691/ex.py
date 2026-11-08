import json,re,sys
R='/Users/tomblackburn/Developer/rh-lean/'
spec=json.load(open(R+'scripts/pipeline/units/unit41.spec.json'))
files={f['module']:f for f in spec['files']}
rows=[l.rstrip('\n').split('\t') for l in open(R+'work_unit41/review_batch4.tsv')][1:]
cache={}
def load(m):
    if m in cache: return cache[m]
    f=files[m]; L=open(R+'intake/raw/'+f['file']).read().split('\n')
    if f.get('spans'):
        keep=[]
        for a,b in f['spans']: keep+=L[a-1:b]
        L=keep
    cache[m]=L; return L
for m,n in rows:
    L=load(m); last=n.split('.')[-1]
    pat=re.compile(r'\b(theorem|lemma|def|abbrev|noncomputable def|instance|structure)\s+'+re.escape(last)+r'\b')
    idx=[i for i,l in enumerate(L) if pat.search(l)]
    print('=====',m,n)
    if not idx: print('NOTFOUND'); continue
    i=idx[0]
    s=i
    # include preceding docstring
    j=i-1
    while j>=0 and (L[j].strip().startswith('@[') or L[j].strip()=='' ): j-=1
    if j>=0 and L[j].rstrip().endswith('-/'):
        k=j
        while k>=0 and '/--' not in L[k] and '/-!' not in L[k]: k-=1
        if k>=0 and '/--' in L[k]: s=k
    e=i
    while e<len(L)-1 and ':= by' not in L[e] and not L[e].rstrip().endswith(':=') and ':=' not in L[e] and e-i<40: e+=1
    print('\n'.join(L[s:e+1]))
    if len(idx)>1: print('MULTI',len(idx))
