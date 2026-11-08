import json,re,csv,glob,os,sys
root='/Users/tomblackburn/Developer/rh-lean/'
S='/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/'
st=json.load(open(root+'work_scan/status.json'))
b=json.load(open(root+'dag/triage/batches.json'))['B8_doors_misc']
files=b+['intake/raw/plans_2026-10-30/window_doors/PhotonFree.lean']
def audit(mod):
    p=root+'work_scan/agent_B8/aud_%s.out'%mod
    d={}
    if not os.path.exists(p): return d
    for l in open(p):
        if not l.startswith('ROW\t'): continue
        x=l.rstrip('\n').split('\t')
        d[x[1]]=x[2:]
    return d
def ext(f):
    t=open(S+f.split('/')[-1]+'.ext').read()
    out=[]
    for blk in re.split(r'\n(?=L\d+ )',t):
        m=re.match(r'L(\d+) \[(\w+)\] (\S+)( SORRY)?(?: \|\| (.*))?',blk)
        if not m or m.group(2) not in('theorem','lemma','axiom'): continue
        stmt=re.search(r'\n   (.*)',blk).group(1)
        doc=re.search(r'DOC:(.*)',blk).group(1)
        out.append(dict(line=int(m.group(1)),name=m.group(3),sorry=bool(m.group(4)),dup=m.group(5) or '',stmt=stmt,doc=doc))
    return out
if __name__=='__main__':
    tot=0
    for f in files:
        mod=st.get(f,[None])[0]
        if f.endswith('Door3Gas.lean'): mod='Door3Gas'
        a=audit(mod) if mod else {}
        e=ext(f)
        names=[x['name'] for x in e]
        unmatched=[n for n in names if a and n not in a]
        extra=[n for n,v in a.items() if v[0]=='thm' and n not in names and not re.search(r'\.(eq_\d+|eq_def)$',n)]
        tot+=len(e)
        print(f.split('/')[-1],len(e),'audit',len([1 for v in a.values() if v[0]=='thm']),'unmatched',unmatched[:6],'extra',extra[:6])
    print(tot)
