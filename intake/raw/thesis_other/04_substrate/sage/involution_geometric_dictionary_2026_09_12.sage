"""Exact golden-mode data for the involution representation test, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib
import json

checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({'name': name, 'passed': ok})
    print(('PASS ' if ok else 'FAIL ') + name, flush=True)
    assert ok, name

F = QuadraticField(5, 'q', embedding=AA(5).sqrt())
q = F.gen()
phi = (1 + q)/2
module = BrandtModule(167)
B = matrix(F, module.hecke_matrix(2))
W = matrix(F, module.hecke_matrix(167))
V = matrix(F, 15, 2)
V[4,0] = 1; V[6,0] = -1
V[7,1] = 1; V[8,1] = -1
p = V*vector(F, [1, -1/phi])
m = V*vector(F, [1, phi])
check('positive_golden_mode', B*p == p/phi)
check('negative_golden_mode', B*m == -phi*m)
check('coordinate_four_uniquely_distinguished_by_p',
      [j for j in range(15) if p[j] == p[4]] == [4])
check('m_nonzero_at_distinguished_coordinate', m[4] != 0)
check('Atkin_Lehner_is_a_vertex_permutation',
      all(sum(1 for j in range(15) if W[i,j] == 1) == 1 for i in range(15))
      and all(W[i,j] in [0,1] for i in range(15) for j in range(15))
      and W*W == identity_matrix(F,15))
check('Atkin_Lehner_reverses_both_modes', W*p == -p and W*m == -m)

src = Path(__file__).resolve()
if src.name.endswith('.sage.py'): src = src.with_suffix('')
out = src.parent/'_out'/'involution_geometric_dictionary_2026_09_12.json'
payload = {'checks': checks, 'all_pass': all(c['passed'] for c in checks),
           'exact_checks': len(checks), 'p': list(map(str,p)), 'm': list(map(str,m)),
           'distinguished_index_zero_based': int(4),
           'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
           'scope': 'No vertex reindexing can fix p and negate m, by the general Lean theorem. Internal rotations and non-permutation representations are not excluded.'}
out.write_text(json.dumps(payload, indent=2)+'\n')
print(json.dumps({'checks': len(checks), 'all_pass': payload['all_pass'], 'output': str(out)}))
