import os,sys,re,json
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/scr')
from cands import C
from leanparse import decls
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
SHA=sys.argv[1]; mode=sys.argv[2]  # try | place
only=sys.argv[3:] 
I=json.load(open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/scr/index.json'))
TREE=('Vendor/','Definitions/','Theorems/','Solutions/','Ports/','Certificates/','ForMathlib/','P2M/')
treenames={}
for p,ds in I['decls'].items():
    if p.startswith(TREE):
        for k,n in ds: treenames.setdefault(n,[]).append(p)
def rewrite(txt,imap):
    out=[]
    for line in txt.split('\n'):
        m=re.match(r'^(\s*import\s+)(\S+)\s*$',line)
        if m and m.group(2) in imap:
            if imap[m.group(2)] is None: continue
            out.append(m.group(1)+imap[m.group(2)]); continue
        out.append(line)
    return '\n'.join(out)
for src,tdir,imap in C:
    base=os.path.basename(src)
    if only and base not in only: continue
    txt=open('intake/raw/'+src).read()
    new='-- MOVED from intake/raw/%s@%s (whole file, raw; scratch-only result).\n'%(src,SHA)+rewrite(txt,imap)
    ds=[n for k,n in decls(txt) if n]
    clash=[(n,treenames[n][:2]) for n in ds if n in treenames and not any(x.startswith(tdir) for x in treenames[n])]
    if mode=='try':
        out='/private/tmp/claude-501/s/824713970963/scratchpad/intake/scr/try/'+tdir.replace('/','_')+'__'+base
        open(out,'w').write(new); print(out, 'CLASH' if clash else 'noclash', clash[:5])
    else:
        os.makedirs(tdir,exist_ok=True)
        tgt=os.path.join(tdir,base)
        import subprocess
        if os.path.exists(tgt) or subprocess.run(['git','ls-files',tgt],capture_output=True,text=True).stdout.strip(): print('EXISTS',tgt); continue
        open(tgt,'w').write(new); print('placed',tgt)
