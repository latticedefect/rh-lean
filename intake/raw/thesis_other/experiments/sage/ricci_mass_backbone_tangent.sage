"""Exact first variation of the Ch7 proton backbone, 2026-09-06."""
from sage.all import *
from pathlib import Path
import json
import hashlib

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'):
    src = src.with_suffix('')
inp = src.parent / '_out' / 'chemical_ricci_relationship.json'
data = json.loads(inp.read_text())
B = matrix(QQ, data['brandt'])
V = matrix(QQ, data['initial']['Tdot'])
n = B.nrows()
R = PolynomialRing(QQ, 'z')
z = R.gen()
g = z**2 + z - 1
gd = -QQ(2)/9*z - QQ(2)/3
chi = R(B.charpoly())
qb, rem = chi.quo_rem((z-3)*g)
assert rem == 0
assert (B**3).trace() == 34 and qb.derivative()(1) == 54
assert V*vector(QQ, [1]*n) == 0
p = [0] + [(B**j).trace() for j in range(1,n+1)]
pd = [0] + [j*(B**(j-1)*V).trace() for j in range(1,n+1)]
c, cd = [QQ(1)], [QQ(0)]
for k in range(1,n+1):
    c.append(-sum(c[k-j]*p[j] for j in range(1,k+1))/k)
    cd.append(-sum(cd[k-j]*p[j]+c[k-j]*pd[j] for j in range(1,k+1))/k)
assert sum(c[k]*z**(n-k) for k in range(n+1)) == chi
chid = sum(cd[k]*z**(n-k) for k in range(n+1))
qbd, rem = (chid-(z-3)*gd*qb).quo_rem((z-3)*g)
assert rem == 0
massdot = pd[3]*qb.derivative()(1) + p[3]*qbd.derivative()(1)

def backbone(h):
    T = B+h*V
    gg = matrix(QQ, [[0,1+2*h/9],[1+4*h/9,-1+2*h/9]])
    q, remainder = R(T.charpoly()).quo_rem((z-3)*R(gg.charpoly()))
    assert remainder == 0
    return (T**3).trace()*q.derivative()(1)

samples = []
for h in [QQ(1)/10000, QQ(1)/100000]:
    fd = (backbone(h)-backbone(-h))/(2*h)
    samples.append({'h':str(h),'derivative':str(RR(fd)), 'error':str(RR(abs(fd-massdot)))})
assert abs(fd-massdot) < QQ(1)/100000
out = {'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
       'input_sha256':hashlib.sha256(inp.read_bytes()).hexdigest(),
       'sigma3':str(p[3]),'sigma3_dot':str(pd[3]),
       'Qb_prime_at_1':str(qb.derivative()(1)),
       'Qb_prime_at_1_dot':str(qbd.derivative()(1)),
       'proton_backbone':str(p[3]*qb.derivative()(1)),
       'proton_backbone_dot':str(massdot),
       'proton_backbone_dot_decimal':str(RR(massdot)),
       'golden_polynomial_dot':str(gd), 'finite_differences':samples,
       'scope':'First variation of a declared continuation of the Ch7 backbone; fixed electron anchor; no vacuum digits or physical time identification.',
       'all_assertions_passed':True}
(src.parent/'_out'/'ricci_mass_backbone_tangent.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
