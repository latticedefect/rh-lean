import json,re,collections,glob
R='/Users/tomblackburn/Developer/rh-lean/'
b=json.load(open(R+'dag/triage/batches.json'))['B6_triangle_horn']
st=json.load(open(R+'work_scan/status.json'))
dup={}
for l in open(R+'dag/dupscan.tsv').read().split('\n')[1:]:
    r=l.split('\t')
    if len(r)>=4 and r[0] in b: dup.setdefault(r[0],{})[r[1]]=(r[2],r[3])
def parse(path):
    """return {fullname: (line, kind)}; handles namespace/section/end and `namespace A.B`"""
    src=open(R+path).read().split('\n')
    stack=[];res={}
    incomment=False
    for i,l in enumerate(src,1):
        s=l.strip()
        m=re.match(r'namespace\s+(\S+)',s)
        if m: stack.append(('ns',m.group(1))); continue
        m=re.match(r'section\b\s*(\S*)',s)
        if m and not s.startswith('section ') or s=='section': stack.append(('sec','')); continue
        if s.startswith('section '): stack.append(('sec',s.split()[1])); continue
        m=re.match(r'end\b\s*(\S*)',s)
        if m and (s=='end' or s.startswith('end ')):
            if stack: stack.pop()
            continue
        m=re.match(r'(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+)*(theorem|lemma|def|abbrev|instance|structure)\s+([^\s:({\[]+)',s)
        if m:
            ns='.'.join(x[1] for x in stack if x[0]=='ns')
            nm=m.group(2)
            res.setdefault((ns+'.'+nm).strip('.'),(i,m.group(1)))
    return res
data=[]
for f in b:
    dumpkey=None
    if st[f][1]!='ok': continue
    d=f.split('/')[-2]; n=f.split('/')[-1][:-5]
    dumpf=f'v2/out_{d}_{n}.tsv'
    dumprows={}
    for l in open(dumpf).read().split('\n'):
        p=l.split('\t')
        if len(p)>=5: dumprows[p[1]]=p
    pr=parse(f)
    names=list(dup.get(f,{}).keys())
    miss=0
    for nm in names:
        line=pr.get(nm,(None,None))[0]
        if line is None:
            # try without leading root
            cands=[k for k in pr if k.endswith('.'+nm.split('.')[-1])]
            if len(cands)==1: line=pr[cands[0]][0]
            else: miss+=1
        d_=dumprows.get(nm)
        data.append(dict(file=f,name=nm,line=line,verdict=dup[f][nm][0],match=dup[f][nm][1],kind=d_[0] if d_ else None,
              ax=d_[2] if d_ else None,type=re.sub(r'\s+',' ',d_[3]) if d_ else None,ext=d_[4] if d_ else None))
    print(f.split('/')[-1],len(names),'unlined',miss,'nodump',sum(1 for nm in names if nm not in dumprows))
json.dump(data,open('data.json','w'))
