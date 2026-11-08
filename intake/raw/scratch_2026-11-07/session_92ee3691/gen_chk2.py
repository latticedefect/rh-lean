import json,csv,re,sys,os
root='/Users/tomblackburn/Developer/rh-lean/'
st=json.load(open(root+'work_scan/status.json'))
b=json.load(open(root+'dag/triage/batches.json'))['B8_doors_misc']
rows={}
for r in csv.reader(open(root+'dag/dupscan.tsv'),delimiter='\t'):
    rows.setdefault(r[0],[]).append(r)
failing=sys.argv[1:]
hdr=open(root+'work_scan/agent_B8/chk_Scan.plans_2026_11_01.doors.door1.Door1.lean').read()
helper=hdr[hdr.index('open Lean Meta'):hdr.index('run_meta do')]
cnt=0
for f in b:
    if st[f][0] not in failing: continue
    groups={}
    for r in rows.get(f,[]):
        if r[2]=='NEW' or len(r)<4: continue
        for mt in r[3].split('; '):
            m=re.match(r'(\S+) \[(.*)\]$',mt.strip())
            if not m: continue
            nm,path=m.groups()
            if path.startswith('intake/'):
                if path==f: continue
                s=st.get(path)
                if not s or s[1]!='ok': continue
                mod=s[0]
            else: mod=path
            groups.setdefault(mod,[]).append((r[1],nm))
    for i,(mod,pairs) in enumerate(groups.items()):
        # same full name => clash; skip those pairs (hash method)
        pp=[(a,b2) for a,b2 in pairs if a!=b2]
        sam=[(a,b2) for a,b2 in pairs if a==b2]
        if sam: open(root+'work_scan/agent_B8/same_%s.txt'%st[f][0],'a').write('\n'.join(f'{a}\t{mod}' for a,_ in sam)+'\n')
        if not pp: continue
        out=['import '+st[f][0],'import '+mod,helper,'run_meta do']+[f'  chk `{a} `{b2}' for a,b2 in pp]
        fn=f'chk2_{st[f][0]}__{i}'
        open(root+'work_scan/agent_B8/'+fn+'.lean','w').write('\n'.join(out)+'\n'); cnt+=1
        print(fn)
