import sys
# usage: sub.py relfile old new [count]   (relfile relative to port/SpherePacking/)
P='/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/'
f=P+sys.argv[1]; a=sys.argv[2]; b=sys.argv[3]
s=open(f).read()
n=s.count(a)
if n==0: print('NOT FOUND'); sys.exit(1)
if n>1 and len(sys.argv)<5: print('MULTIPLE',n); sys.exit(1)
open(f,'w').write(s.replace(a,b))
print('ok',n)
