import os,sys,json,hashlib,re
sys.path.insert(0,os.path.dirname(__file__))
from leanparse import *
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
files=[]
for d in ['Vendor','Definitions','Theorems','Solutions','Ports','Certificates','ForMathlib','P2M']:
    for root,_,fs in os.walk(d):
        for f in fs:
            if f.endswith('.lean'): files.append(('tree',os.path.join(root,f)))
for root,_,fs in os.walk('intake/raw'):
    if '/plans_' not in root+'/' and not os.path.basename(root).startswith('plans_') and '/plans_' not in '/'+root: continue
    if not re.search(r'intake/raw/plans_[^/]+',root): continue
    if re.search(r'/scratch(/|$)',root): continue
    for f in fs:
        if f.endswith('.lean'): files.append(('plans',os.path.join(root,f)))
idx={'decls':{}, 'hash':{}, 'bhash':{}}
for src,p in files:
    try: txt=open(p,errors='replace').read()
    except Exception as e: continue
    s=strip_comments(txt)
    ds=decls(txt,s)
    idx['decls'][p]=[(k,n) for k,n in ds if n]
    h=hashlib.sha1(header_norm(txt).encode()).hexdigest()
    idx['hash'].setdefault(h,[]).append(p)
    b=body_norm(txt)
    if len(b)>200: idx['bhash'].setdefault(hashlib.sha1(b.encode()).hexdigest(),[]).append(p)
json.dump(idx,open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/scr/index.json','w'))
print(len(files), sum(len(v) for v in idx['decls'].values()))
