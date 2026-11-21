"""Data for the torus and Kerr-cell pictures (quick test, not a receipt). Tom 2026-11-21: "on the torus and the kerr cell",
"Yes, draw it".

For each of the 58 prime levels certified in Lean (the certificates c<q> of Definitions/Def_RH_Tower_FillM8.lean, parsed by
scripts/cuspview.levels), the Brandt matrices B(l) of Sage's BrandtModule(q) for l = 2, 3, 5, 7, 11, 13 (l != q; Tom 2026-11-21:
"more prime more dimesions"), made symmetric with the Eichler weights and diagonalised together; for every common eigenvector off the photon, the Satake angle theta_l in [0, pi] with
lambda_l = 2 sqrt(l) cos theta_l (the record's RH.KerrModeMap.hecke_eq_cos). Checks: Sage's B(2) has the same spectrum as the
Lean certificate's matrix at every level; every |lambda_l| <= 2 sqrt(l) (FLT's ramanujan_every_level says so at every level);
the joint diagonalisation leaves off-diagonal entries below 1e-8. Also the first zeros of zeta (PARI lfunzeros).
Run (repository root): sage -python intake/raw/plans_2026-11-21/exponent_torus/scratch/torus_data.py"""
import json, math, os, subprocess, sys
import numpy as np
sys.path.insert(0, 'scripts')
from cuspview import levels
from sage.all import BrandtModule

HERE = os.path.dirname(os.path.abspath(__file__))
L, bad, _ = levels()
assert not bad, bad
out = {'levels': [], 'zeros': [], 'primes': [2, 3, 5, 7, 11, 13]}
worst_spec = worst_off = 0.0; worst_ram = -1.0
for lv in L:
    q = lv['q']
    M = BrandtModule(q)
    PRS = (2, 3, 5, 7, 11, 13)
    LS = [l for l in PRS if l != q]
    B = {l: np.array(M.hecke_matrix(l).numpy(dtype=float)) for l in LS}
    n = B[2].shape[0]
    # Eichler weights of Sage's basis from its own B(2) (B_ij w_j = w_i B_ji along the T_2 graph)
    w = np.full(n, np.nan); w[0] = 1.0; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if np.isnan(w[j]) and B[2][i, j] != 0:
                w[j] = w[i] * B[2][j, i] / B[2][i, j]; st.append(j)
    sw = np.sqrt(w)
    S = {l: (B[l] * sw[None, :]) / sw[:, None] for l in B}
    S = {l: (S[l] + S[l].T) / 2 for l in S}
    cert = np.array(lv['B'], dtype=float); cm = np.array(lv['m'], dtype=float)
    Sc = (cert * np.sqrt(cm)[:, None]) / np.sqrt(cm)[None, :]
    spec_sage = np.sort(np.linalg.eigvalsh(S[2])); spec_cert = np.sort(np.linalg.eigvalsh((Sc + Sc.T) / 2))
    worst_spec = max(worst_spec, float(np.max(np.abs(spec_sage - spec_cert))))
    ev, V = np.linalg.eigh(sum(c * S[l] for l, c in zip(LS, (1.0, 0.3711, 0.1173, 0.0541, 0.0233, 0.0107))))
    forms = []
    for k in range(n):
        v = V[:, k]
        lam = {l: float(v @ S[l] @ v) for l in LS}
        off = max(float(np.linalg.norm(S[l] @ v - lam[l] * v)) for l in LS)
        worst_off = max(worst_off, off)
        if all(abs(lam[l] - (l + 1)) < 1e-6 for l in LS):
            continue   # the photon: eigenvalues l + 1
        th = {}
        for l in LS:
            c = lam[l] / (2 * math.sqrt(l))
            worst_ram = max(worst_ram, abs(c) - 1)
            th[l] = math.acos(max(-1.0, min(1.0, c)))
        forms.append([round(th[l], 6) if l in th else None for l in PRS])
    out['levels'].append({'q': q, 'n': n, 'forms': forms})
r = subprocess.run(['/opt/homebrew/bin/gp', '-q', '-D', 'parisize=100000000'], input='z=lfunzeros(lfuncreate(1),300);for(i=1,#z,print(z[i]))\n',
                   capture_output=True, text=True)
out['zeros'] = [round(float(s), 8) for s in r.stdout.split()]
out['checks'] = {'levels': len(L), 'forms': sum(len(x['forms']) for x in out['levels']),
                 'max |spectrum(Sage B2) - spectrum(Lean certificate)|': worst_spec,
                 'max |B_l v - lambda v| after joint diagonalisation': worst_off,
                 'max over forms of |lambda_l| / 2 sqrt l': 1 + worst_ram, 'primes': '2, 3, 5, 7, 11, 13 (l != q)', 'zeros up to 300': len(out['zeros'])}
json.dump(out, open(os.path.join(HERE, 'torus_data.json'), 'w'), separators=(',', ':'))
print(json.dumps(out['checks'], indent=1))
