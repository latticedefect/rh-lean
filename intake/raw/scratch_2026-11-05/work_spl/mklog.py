import re,os
R='/Users/tomblackburn/Developer/rh-lean'
rows=[]
for l in open(R+'/work_spl/drive.out'):
    m=re.match(r'(\S+) exit (\d+) errors (\d+) warnings (\d+)',l)
    if not m: continue
    mod=m.group(1); log=open(R+'/work_spl/log/'+mod+'.txt').read()
    sorry=len(re.findall(r'declaration uses .sorry.',log))
    t=re.search(r'real ([\d.]+)',log)
    rows.append((mod,int(m.group(2)),int(m.group(3)),int(m.group(4)),sorry,t.group(1) if t else '?'))
out=['| module | exit | errors | warnings | decls using `sorry` | seconds |','|---|---|---|---|---|---|']
for r in rows: out.append('| `%s` | %d | %d | %d | %d | %s |'%r)
print('\n'.join(out))
print()
print('modules',len(rows),'exit0',sum(1 for r in rows if r[1]==0),'errors',sum(r[2] for r in rows),'warnings',sum(r[3] for r in rows),'sorry-decls',sum(r[4] for r in rows),'modules-with-sorry',sum(1 for r in rows if r[4]))
