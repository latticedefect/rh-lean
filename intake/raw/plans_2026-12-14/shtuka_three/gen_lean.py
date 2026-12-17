import json, sys
from sage.all import matrix, ZZ, identity_matrix, gcd
rows=[json.loads(l) for l in open(sys.argv[1]) if l.strip()]
M=[[0]*24 for _ in range(24)]
for q,i,j,n in rows:
    if q==2: M[i-1][j-1]=n
A=matrix(ZZ,M)
nv=[8390655, 4192830, 2098332, 1049832, 533160, 519120, 268560, 244800, 145152, 126000, 99792, 91152, 89640, 69552,
    51552, 45792, 35640, 21600, 17280, 5040, -7920, -16128, -48528, -98280]
E=[]
for l in nv:
    K=(A-l*identity_matrix(ZZ,24)).right_kernel_matrix()
    v=K.row(0); g=gcd(list(v)); v=v/g
    nz=[x for x in v if x!=0][0]
    if nz<0: v=-v
    assert A*v==l*v
    E.append([int(x) for x in v])
def fmt(L, ind='    '):
    return '[' + (',\n'+ind).join('[' + ', '.join(str(x) for x in r) + ']' for r in L) + ']'
open(sys.argv[2],'w').write('NBR\n'+fmt(M)+'\nVEC\n'+fmt(E)+'\n')
