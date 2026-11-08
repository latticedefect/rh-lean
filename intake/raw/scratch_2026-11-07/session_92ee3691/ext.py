import json,re,sys
spec=json.load(open('scripts/pipeline/units/unit41.spec.json'))
fm={f['module']:f for f in spec['files']}
rows=[l.rstrip('\n').split('\t') for l in open('work_unit41/review_batch1.tsv')][1:]
cache={}
def lines(m):
    if m not in cache:
        f=fm[m]; L=open('intake/raw/'+f['file']).read().split('\n')
        cache[m]=L
    return cache[m]
start=int(sys.argv[1]);end=int(sys.argv[2])
for i,(m,n) in enumerate(rows):
    if not(start<=i<end): continue
    L=lines(m); last=n.split('.')[-1]
    pat=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|instance)\s+(?:\S*\.)?'+re.escape(last)+r'(?=[\s:({\[]|$)')
    hits=[j for j,l in enumerate(L) if pat.match(l)]
    print(f'### {i} {n} hits={hits}')
    if not hits: continue
    j=hits[0]
    # docstring above
    k=j-1
    while k>=0 and (L[k].strip().startswith('@[') or L[k].strip()=='' ): k-=1
    doc=''
    if k>=0 and L[k].rstrip().endswith('-/'):
        e=k
        while k>=0 and '/--' not in L[k]: k-=1
        doc=' '.join(x.strip() for x in L[k:e+1])
    print('DOC:',doc[:500])
    out=[]
    for x in L[j:j+14]:
        out.append(x)
        if ':=' in x or x.rstrip().endswith('by'): break
    print('\n'.join(out))
