import re,os,sys,json
R='/Users/tomblackburn/Developer/rh-lean'
W=R+'/work_spl_mi'
D=R+'/intake/raw/plans_2026-11-02/sphere_packing_mathinc'
order=open(W+'/order_closure.txt').read().split()
st={}
for l in open(W+'/status.txt'):
    a=l.split(); st[a[0]]=a[1]
rows=[];cnt={'ok':0,'fail':0,'blocked':0}
for m in order:
    s=st.get(m,'blocked')
    lg=W+'/log/'+m+'.txt'
    txt=open(lg).read() if os.path.exists(lg) else ''
    if s=='ok':
        cnt['ok']+=1
        w=len(re.findall(r'warning',txt)); sr=len(re.findall(r"declaration uses",txt))
        t=re.search(r'real ([\d.]+)',txt)
        rows.append(f"| `{m}` | ok | {w} | {sr} | {t.group(1) if t else ''} |")
    elif s=='fail':
        cnt['fail']+=1
        e=len(re.findall(r'error',txt))
        rows.append(f"| `{m}` | FAIL | {e} errors | | |")
    else:
        cnt['blocked']+=1
        rows.append(f"| `{m}` | blocked by a failing dependency | | | |")
open(W+'/table.md','w').write('\n'.join(rows)+'\n')
print(cnt)
