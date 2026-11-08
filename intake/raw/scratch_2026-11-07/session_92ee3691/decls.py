import re,sys,json
S='/Users/tomblackburn/Developer/rh-lean/'
files=json.load(open(S+'dag/triage/batches.json'))['B3_linecount_ef']
out={}
for f in files:
    L=open(S+f).read().split('\n')
    decls=[]
    ns=[]
    for i,l in enumerate(L):
        m=re.match(r'^namespace (\S+)',l)
        if m: ns.append(m.group(1))
        m=re.match(r'^end (\S+)',l)
        if m and ns and ns[-1]==m.group(1): ns.pop()
        m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|instance)\s+(\S+)',l)
        if m:
            # statement: collect until ':=' or ':= by'
            j=i;s=l
            while ':=' not in L[j] and j<i+40 and not L[j].rstrip().endswith('where'):
                j+=1;s+= '\n'+L[j]
            decls.append((i+1,m.group(1),'.'.join(ns)+'::'+m.group(2),s))
    out[f]=decls
json.dump(out,open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/decls.json','w'))
for f,d in out.items(): print(f,len(d))
