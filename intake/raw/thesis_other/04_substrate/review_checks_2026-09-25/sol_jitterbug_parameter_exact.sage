from sage.all import *
from collections import Counter

K.<a> = NumberField(x^2-x-1)
phi = a                         # a satisfies a^2=a+1; positive real embedding is phi
R = matrix(K, [
    [1,a,0,-1,a,0,0,0],
    [a,0,1,a,0,-1,0,0],
    [0,1,a,0,-1,a,0,0],
    [0,0,0,0,0,0,a^2,1/a],
])
R3 = R[:, :3]
phi_float = (1+sqrt(RDF(5)))/2

def real(z):
    c = z.list()
    return float(c[0] + (c[1] if len(c)>1 else 0)*phi_float)

def vertices(t):
    out = []
    for perm in [(0,1,2),(1,2,0),(2,0,1)]:
        for s in [1,-1]:
            for u in [1,-1]:
                v = [K(0)]*3
                v[perm[0]] = s
                v[perm[1]] = u*t
                out.append(vector(K,v))
    return out

assert phi^2 == phi+1
assert phi+1 == phi^2
G = R3.transpose()*R3
assert G == matrix(K,3,3,lambda i,j: phi+2 if i==j else phi)
print('generator_minpoly', a.minpoly())
print('receipt28_phi_golden', phi+1, '= phi^2, numeric', real(phi+1))
print('R3_Gram', G)
print('formula', '(phi+2)*(1+t^2) +/- 2*phi*t')

states = [('t0',K(0)),('t1',K(1)),('true_phi',phi),('receipt_phi_golden',phi+1)]
for name,t in states:
    V = vertices(t)
    vals = [sum(z*z for z in R3*v) for v in V]
    low = (phi+2)*(1+t*t)-2*phi*t
    high = (phi+2)*(1+t*t)+2*phi*t
    assert Counter(vals) == Counter({low:6,high:6}) if low!=high else Counter(vals)==Counter({low:12})
    print('\nstate', name, 't=', t, 't_numeric=', real(t), 'raw_labels=',len(V), 'distinct_vertices=',len(set(tuple(v) for v in V)))
    for value,count in sorted(Counter(vals).items(),key=lambda item: real(item[0])):
        print(' projected_norm_squared=', value, 'numeric=', real(value), 'count=', count)
    if name in ('true_phi','receipt_phi_golden'):
        unique = list({tuple(v) for v in V})
        ds = Counter(sum((unique[i][k]-unique[j][k])^2 for k in range(3))
                     for i in range(len(unique)) for j in range(i+1,len(unique)))
        print(' distinct_pair_distance_squared=', [(str(d),n) for d,n in sorted(ds.items(),key=lambda item:real(item[0]))])

assert (phi+2)*(1+phi^2)-2*phi^2 == 3*phi^2
assert (phi+2)*(1+phi^2)+2*phi^2 == 7*phi^2
assert (phi+2)*(1+(phi+1)^2)-2*phi*(phi+1) == 7+8*phi
assert (phi+2)*(1+(phi+1)^2)+2*phi*(phi+1) == 11+16*phi
assert real(3*phi^2) < real(4*phi^2) < real(7*phi^2)
print('\nall_exact_assertions_passed')
