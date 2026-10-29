"""brandt_sos (N2): the explicit-formula normalisation. Σ_γ ĝ(γ) over PARI lfunzeros of an elliptic curve E of prime
conductor N against A(g) − 2 P_f(g), P_f = Σ_{n ≤ e^{2a}} Λ_f(n) n^{-1/2} g(log n) (analytic normalisation; ℓ = N
included via a_N). Also checks P_f against the Brandt operator's cusp eigenvalue at level N (H = 2 or 3).
Usage: sage -python bs_norm.py out.json"""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bs_core import TestFn, arch_A, prime_powers
from sage.all import EllipticCurve, pari

T_ZEROS = 120


def brandt_level(N, X):
    import tempfile, subprocess
    from sage.all import BrandtModule, prime_range
    from bs_core import Level
    BM = BrandtModule(N)
    B = {}
    for l in prime_range(2, int(X) + 1):
        if l != N:
            B[l] = np.array(BM.hecke_matrix(l), dtype=np.int64)
    I = np.eye(BM.dimension(), dtype=np.int64)
    for l in list(B):
        k = 1
        while l ** (k + 1) <= X:
            B[l ** (k + 1)] = B[l] @ B[l ** k] - l * (I if k == 1 else B[l ** (k - 1)])
            k += 1
    f = tempfile.NamedTemporaryFile(suffix='.npz', delete=False, dir=os.environ.get('BS_SCRATCH', None))
    np.savez(f.name, p=N, w=np.array([int(x) for x in BM.monodromy_weights()]), **{f"B{n}": M for n, M in B.items()})
    return Level(f.name)
res = []
for label in ('11a1', '37a1'):
    E = EllipticCurve(label)
    N = int(E.conductor())
    an = E.anlist(200)
    L = pari.lfuncreate(E)
    zs = [float(z) for z in pari.lfunzeros(L, T_ZEROS)]
    for X in (8, 20, 50):
        T = TestFn('rcos', math.log(X) / 2)
        A = arch_A(T, N)
        Pf = 0.0
        for (l, k) in prime_powers(X):
            s1 = an[l] / math.sqrt(l)
            if l == N:
                sk = s1 ** k
            else:
                s = [2.0, s1]
                for j in range(2, k + 1):
                    s.append(s1 * s[-1] - s[-2])
                sk = s[k]
            Pf += math.log(l) * sk * l ** (-k / 2) * T.g(k * math.log(l))
        # Brandt check at level N: cusp eigenvalue of P(g) (ℓ = N excluded) vs P_f minus its ℓ = N part
        PfN = sum(math.log(N) * (an[N] / math.sqrt(N)) ** k * N ** (-k / 2) * T.g(k * math.log(N))
                  for (l, k) in prime_powers(X) if l == N)
        lev = brandt_level(N, X)
        ce = lev.cusp_eigs(lev.P(T))
        brandt_dev = float(min(abs(ce - (Pf - PfN))))
        zsum = sum((1 if abs(z) < 1e-8 else 2) * T.ghat(z) for z in zs)
        tail = T.ghat(T_ZEROS)
        res.append({'curve': label, 'N': N, 'X': X, 'a': T.a, 'n_zeros_0_to_T': len(zs), 'zero_sum': zsum,
                    'A': A, 'P_f': Pf, 'A_minus_2Pf': A - 2 * Pf, 'rel_err': abs(zsum - (A - 2 * Pf)) / abs(zsum),
                    'ghat_at_T': tail, 'brandt_cusp_eigs': [float(c) for c in ce],
                    'brandt_min_dev_from_Pf_without_N': brandt_dev})
        print(res[-1], flush=True)
json.dump(res, open(sys.argv[1], 'w'), indent=1)
