# db_brandt_eigs.py p ell OUT.npz : eigenvalues of the Brandt matrix B(ell) at prime level p (Sage BrandtModule),
# d-symmetrised (d_i B_ij = d_j B_ji, d = 1/w), plus the convention checks. Run: sage -python db_brandt_eigs.py ...
import sys, time, json
import numpy as np
from sage.all import BrandtModule, Gamma0
p = int(sys.argv[1]); ell = int(sys.argv[2]); out = sys.argv[3]
t0 = time.time()
Br = BrandtModule(p)
B = np.array(Br.hecke_matrix(ell).numpy(dtype=float))
w = np.array([float(x) for x in Br.monodromy_weights()]); d = 1.0 / w
H = B.shape[0]
rows = B.sum(axis=1)
rev = np.abs(d[:, None] * B - (d[:, None] * B).T).max()
Ms = np.sqrt(d)[:, None] * B / np.sqrt(d)[None, :]
ev = np.sort(np.linalg.eigvalsh((Ms + Ms.T) / 2))
dimS = int(Gamma0(p).dimension_cusp_forms(2))
chk = dict(p=p, ell=ell, H=H, dimS2=dimS, rowsum_min=float(rows.min()), rowsum_max=float(rows.max()),
           reversibility_defect=float(rev), top_eig=float(ev[-1]), second_eig=float(ev[-2]), min_eig=float(ev[0]),
           ramanujan_2sqrt_ell=2 * ell ** 0.5, seconds=time.time() - t0)
np.savez(out, ev=ev, w=w)
print(json.dumps(chk))
