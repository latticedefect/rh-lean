# =============================================================================
# 60_design_strength_gegenbauer_index_krein_signature.sage
# Three independent computations on the cascade rungs d in {8,16,24}:
#
#  (A) Index identity.  For S^(n-1) the Gegenbauer parameter is lam=(n-2)/2.
#      The Myers-Perry independent-rotation-plane count at even d is S=(d-2)/2
#      (= rank of the Cartan subgroup of SO(d-1), mow2014 p.387).
#      Tabulate both; report equality/inequality. Also tabulate the leftover
#      axis (d-1)-2*floor((d-1)/2) and the shell sum identity
#      sum_{k=0..S}(2k+1) vs (S+1)^2.
#
#  (B) Spherical design strength, measured not assumed. For a finite X on
#      S^(n-1), X is a spherical k-design iff
#          T_k = sum_{x,y in X} C_k^(lam)(<x,y>) = 0,   lam=(n-2)/2.
#      T_k >= 0 always. Report normalized N_k = T_k/(|X|^2 * C_k^(lam)(1)).
#      Lattices (minimal vectors, all extremal even unimodular):
#          n=8 : E8            (240)
#          n=16: E8 + E8       (480)
#          n=16: D16+          (480)
#          n=24: Leech         (196560, built from the extended Golay code)
#      Venkov 1984 predicts t = 7 (n=8 mod 24), 3 (n=16), 11 (n=0).
#      Report first k with N_k != 0; do not assume it.
#
#  (C) Krein signature. Eigenvalue signs of the Brandt matrix B_q(167),
#      q in {2,3,5,7,11,13}. Independent recomputation of the (8,7)/(9,6)
#      table in 07_mass_spectrum/sage/_out/36_compression_ladder_all_q.txt.
#
# Raw -> _out/60_design_strength_gegenbauer_index_krein_signature.json
# DATE: 2026-08-29
# =============================================================================

from sage.all import *
from itertools import combinations
from collections import Counter
import json, os, numpy as np

raw = {}

# --- (A) index identity ------------------------------------------------------
print("="*78)
print("(A) GEGENBAUER INDEX vs MYERS-PERRY SPIN COUNT vs LEFTOVER AXIS")
print("="*78)
print("%5s %12s %13s %6s %9s %10s %8s %6s" % (
    "n", "lam=(n-2)/2", "S_MP=(n-2)/2", "equal",
    "leftover", "sum(2k+1)", "(S+1)^2", "equal"))
tabA = []
for n in [4,6,8,10,12,16,24,32,40,48]:
    lam = Rational((n-2))/2
    S   = (n-2)//2 if n % 2 == 0 else None
    left = (n-1) - 2*((n-1)//2)
    shell = sum(2*k+1 for k in range(S+1)) if S is not None else None
    sq    = (S+1)**2 if S is not None else None
    print(f"{n:>5} {str(lam):>12} {str(S):>13} {str(lam==S):>6} "
          f"{left:>9} {str(shell):>10} {str(sq):>8} {str(shell==sq):>6}")
    tabA.append(dict(n=int(n), lam=str(lam), S_MP=(int(S) if S is not None else None),
                     lam_eq_S=bool(lam==S), leftover=int(left),
                     shell_sum=(int(shell) if shell is not None else None),
                     S_plus_1_sq=(int(sq) if sq is not None else None),
                     shell_eq_sq=bool(shell==sq)))
raw["A_index_identity"] = tabA

# --- lattice minimal vectors -------------------------------------------------
def E8_min():
    # ambient-space E8 roots are half-integral (the 128 spinor roots); scale by
    # 2 to land in Z^8 -> norm^2 = 8. Design test normalizes by norm^2 anyway.
    return [tuple(ZZ(2*c) for c in r.to_vector())
            for r in RootSystem(['E',8]).ambient_space().roots()]

def E8xE8_min():
    E = E8_min(); z = (0,)*8
    return [tuple(list(v)+list(z)) for v in E] + [tuple(list(z)+list(v)) for v in E]

def D16plus_min():
    # minimal vectors of D16+ are the D16 roots (the glue (+-1/2)^16 has norm 4)
    out = []
    for i, j in combinations(range(16), 2):
        for si in (1,-1):
            for sj in (1,-1):
                v = [0]*16; v[i] = si; v[j] = sj
                out.append(tuple(v))
    return out

def leech_min():
    """Norm-32 integral Leech model. Self-validating: count must be 196560."""
    G = codes.GolayCode(GF(2), extended=True)
    words = [tuple(int(c) for c in w) for w in G]
    octads = [w for w in words if sum(w) == 8]
    out = []
    # shape (+-4^2, 0^22)
    for i, j in combinations(range(24), 2):
        for si in (4,-4):
            for sj in (4,-4):
                v = [0]*24; v[i] = si; v[j] = sj
                out.append(tuple(v))
    # shape (+-2^8, 0^16): support an octad, even number of minus signs
    for oc in octads:
        pos = [i for i in range(24) if oc[i] == 1]
        for mask in range(128):                      # 2^7, parity-completed
            bits = [(mask >> t) & 1 for t in range(7)]
            bits.append(sum(bits) % 2)               # force even # of minus
            v = [0]*24
            for t, i in enumerate(pos):
                v[i] = -2 if bits[t] else 2
            out.append(tuple(v))
    # shape (-+3, +-1^23): S={i: x_i = 1 mod 4} is a Golay codeword
    for w in words:
        base = [1 if w[i] == 1 else -1 for i in range(24)]
        for j in range(24):
            v = list(base)
            v[j] = -3 if w[j] == 1 else 3
            out.append(tuple(v))
    return out

# --- (B) design strength -----------------------------------------------------
def design_profile(X, n, kmax, use_transitivity=False, label=""):
    """N_k = sum_{x,y} C_k^(lam)(<x,y>) / (|X|^2 C_k^(lam)(1)), lam=(n-2)/2."""
    lam = Rational(n-2)/2
    A = np.array(X, dtype=np.int64)
    norm2 = int(A[0].dot(A[0]))
    assert all(int(r.dot(r)) == norm2 for r in A[:50]), "non-uniform norm"
    N = len(X)
    if use_transitivity:
        # verify the inner-product distribution is independent of the base point
        dists = []
        for idx in (0, N//3, 2*N//3):
            ip = A.dot(A[idx])
            dists.append(Counter(int(v) for v in ip))
        same = all(d == dists[0] for d in dists)
        print(f"   [{label}] base-point independence of <x0,y> distribution "
              f"over 3 probes: {same}")
        if not same:
            raise RuntimeError("not distance-transitive; cannot use shortcut")
        dist = {k: N*v for k, v in dists[0].items()}   # sum_{x,y} = N * sum_y
    else:
        ip = A.dot(A.T)
        dist = Counter(int(v) for v in ip.ravel())
    z = SR.var('z')
    prof = {}
    for k in range(1, kmax+1):
        Ck = gegenbauer(k, lam, z)
        c1 = Ck.subs(z=1)
        tot = sum(QQ(cnt) * Ck.subs(z=QQ(ipv)/QQ(norm2)) for ipv, cnt in dist.items())
        prof[k] = QQ(tot) / (QQ(N)**2 * QQ(c1))
    return prof, norm2, dist

# normalization self-test before any measurement is reported
_z = SR.var('z')
assert gegenbauer(2, 3, _z).expand() == 24*_z**2 - 3, "gegenbauer convention"
_d = {8:1, 4:56, 0:126, -4:56, -8:1}
_t = sum(QQ(c) * gegenbauer(2, 3, _z).subs(z=QQ(v)/QQ(8)) for v, c in _d.items())
assert _t == 0, f"E8 degree-2 harmonic moment should vanish, got {_t}"
print("normalization self-test (E8 degree-2 moment == 0): PASS")

print()
print("="*78)
print("(B) SPHERICAL DESIGN STRENGTH  (N_k = 0  <=>  k-design condition holds)")
print("="*78)

cases = [("E8",            8,  E8_min,     10, False),
         ("E8+E8",        16,  E8xE8_min,   8, False),
         ("D16+",         16,  D16plus_min, 8, False),
         ("Leech",        24,  leech_min,  14, True)]

tabB = {}
for name, n, gen, kmax, trans in cases:
    X = gen()
    print(f"\n-- {name}  (n={n}, |X|={len(X)}, n mod 24 = {n % 24})")
    if name == "Leech":
        assert len(X) == 196560, f"Leech count {len(X)} != 196560"
        print(f"   construction self-check: |minimal vectors| = {len(X)} = 196560  OK")
    prof, norm2, dist = design_profile(X, n, kmax, use_transitivity=trans, label=name)
    print(f"   norm^2 = {norm2};  inner-product values = {sorted(set(dist))}")
    first_fail = None
    for k in sorted(prof):
        ok = (prof[k] == 0)
        if not ok and first_fail is None:
            first_fail = k
        print(f"     k={k:>2}   N_k = {str(prof[k]):>28}   {'0' if ok else 'NONZERO'}")
    t = first_fail - 1 if first_fail else kmax
    venkov = {0:11, 8:7, 16:3}.get(n % 24)
    print(f"   measured design strength t = {t}   |   Venkov(n mod 24 = {n%24}) = {venkov}"
          f"   |   match: {t == venkov}")
    tabB[name] = dict(n=int(n), size=len(X), n_mod_24=int(n % 24),
                      norm2=int(norm2),
                      N_k={int(k): str(v) for k, v in prof.items()},
                      measured_t=int(t), venkov_t=(int(venkov) if venkov else None),
                      match=bool(t == venkov),
                      ip_distribution={int(a): int(b) for a, b in dist.items()})
raw["B_design_strength"] = tabB

# --- (C) Krein signature -----------------------------------------------------
print()
print("="*78)
print("(C) KREIN SIGNATURE OF B_q(167)  (signs of the eigenvalues)")
print("="*78)
Bm = BrandtModule(167)
print("%4s %4s %4s %4s %5s %6s %10s" % (
    "q", "dim", "pos", "neg", "zero", "index", "max|Im|"))
tabC = []
for q in [2,3,5,7,11,13]:
    M = matrix(ZZ, Bm.hecke_matrix(q))
    ev = M.change_ring(CDF).eigenvalues()
    maxim = max(abs(e.imag()) for e in ev)
    re = [e.real() for e in ev]
    tol = 1e-9
    pos = sum(1 for r in re if r >  tol)
    neg = sum(1 for r in re if r < -tol)
    zer = sum(1 for r in re if abs(r) <= tol)
    print(f"{q:>4} {M.nrows():>4} {pos:>4} {neg:>4} {zer:>5} {pos-neg:>6} {maxim:>10.2e}")
    tabC.append(dict(q=int(q), dim=int(M.nrows()), pos=int(pos), neg=int(neg),
                     zero=int(zer), index=int(pos-neg), max_abs_imag=float(maxim)))
raw["C_krein_signature"] = tabC

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "60_design_strength_gegenbauer_index_krein_signature.json"), "w") as f:
    json.dump(raw, f, indent=2, default=str)
print("\nsaved -> _out/60_design_strength_gegenbauer_index_krein_signature.json")
