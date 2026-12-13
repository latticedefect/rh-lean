# compute/sage/glued_genus_chirality/glued_genus_chirality.sage
# Usage (repository root): sage compute/sage/glued_genus_chirality/glued_genus_chirality.sage
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("The golden chirality on the icosian side (intake/raw/plans_2026-12-12/glued_genus, Chirality.lean): with "
            "sigma the conjugation sqrt5 -> -sqrt5 of K = Q(sqrt5), applied to coefficients, (a) does sigma preserve "
            "the 120 unit icosians and the icosian ring J; (b) which rational functionals f(a + b phi) = alpha a + "
            "beta b make sigma(J) an even unimodular lattice with 240 roots, in particular the one that does it for J; "
            "(c) does gluing three copies of sigma(J) by sigma(h), for the three twists h that give Leech on J, give "
            "Leech; (d) in the golden-twist Hilbert theta difference D over Q(sqrt5) (plain twist 1+i minus golden "
            "twist), are the normalized values at the two primes above 11 equal, and at the two above 19, and does "
            "the conjugate model give D(sigma I) at every ideal I?")
HYPOTHESIS = ("(a) sigma does not preserve the 120 unit icosians, and sigma(J) != J as a Z-lattice; (b) sigma(J) is E8 "
              "for the same family of forms (f o sigma^-1), and for the form alpha = 1, beta = 0 of J; (c) yes, "
              "sigma(h) on sigma(J) gives Leech (sigma is an isometry for the transported form); (d) a(p11) = a(p11') = "
              "252, a(p19) = a(p19') = -220, and D_sigma(I) = D(sigma(I)).")
REFUTES = "sigma(J) not E8 for any form of the family; no Leech from sigma(h); a(p) != a(p') at 11 or 19."
NODES = []   # intake only (RH.GluedGenus)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
from itertools import permutations, product
from sage.version import version as _sage_version
import numpy as np

NAME = "glued_genus_chirality"
DATE = datetime.date.today().isoformat()
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(OUT, exist_ok=True)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
TMAX = 24
params = {"TMAX": TMAX, "alpha_range": [1, 2, "1/2"], "beta_range": [0, 1, -1, 2, -2, "1/2", "-1/2"]}
results = {}; checks = {}

K.<r5> = QuadraticField(5)
phi = (1 + r5) / 2
psi = (1 - r5) / 2
tau = K.hom([-r5])
Q.<i, j, k> = QuaternionAlgebra(K, -1, -1)
def quat(c): return c[0] + c[1]*i + c[2]*j + c[3]*k
def sigma(x): return quat([tau(c) for c in list(x)])

# the 120 unit icosians (as in scratch/icosian_leech.sage)
base = []
for pos in range(4):
    for sg in (1, -1):
        c = [0]*4; c[pos] = sg; base.append(c)
for sg in product((1, -1), repeat=4):
    base.append([x/2 for x in sg])
even = [p for p in permutations(range(4)) if Permutation([x+1 for x in p]).sign() == 1]
for p in even:
    for sg in product((1, -1), repeat=3):
        vals = [0, sg[0]*1, sg[1]*psi, sg[2]*phi]
        c = [0]*4
        for a, b in zip(range(4), p): c[b] = vals[a]
        base.append([x/2 for x in c])
U = [quat(c) for c in base]
SU = set(U)
assert len(SU) == 120 and all(u.reduced_norm() == 1 for u in U)
sU = [sigma(u) for u in U]
results["unit icosians fixed by sigma (of 120)"] = sum(1 for u in sU if u in SU)
results["sigma(U) closed under multiplication, norm 1"] = all(u.reduced_norm() == 1 for u in sU) and \
    all(u*v in set(sU) for u in sU for v in sU)

def coords(x):
    out = []
    for c in list(x):
        v = c.vector(); a, b = v[0] - v[1], 2*v[1]
        out += [2*a, 2*b]
    return vector(QQ, out)
def from_coords(v):
    return quat([(v[2*t] + v[2*t+1]*phi) / 2 for t in range(4)])
def zbasis(gens):
    M = matrix(QQ, [coords(g) for g in gens])
    d = M.denominator(); B = (d*M).change_ring(ZZ).echelon_form(); B = B[:B.rank()] / d
    return B
BJ = zbasis(U + [phi*u for u in U]); J = [from_coords(b) for b in BJ.rows()]
BsJ = zbasis(sU + [phi*u for u in sU]); sJ = [from_coords(b) for b in BsJ.rows()]
assert BJ.nrows() == 8 and BsJ.nrows() == 8
results["sigma(J) = J as Z-lattices"] = (BJ == BsJ)

def bil(x, y): return (x*y.conjugate()).reduced_trace()
def ab(c):
    v = c.vector(); return (v[0] - v[1], 2*v[1])
def e8_forms(basis):
    found = []
    for alpha in [1, 2, QQ(1)/2]:
        for beta in [0, 1, -1, 2, -2, QQ(1)/2, -QQ(1)/2]:
            G = matrix(QQ, 8, 8, [alpha*ab(bil(x, y))[0] + beta*ab(bil(x, y))[1] for x in basis for y in basis])
            if G.is_positive_definite() and G.det() == 1 and G in MatrixSpace(ZZ, 8, 8) and \
                    all(G[t, t] % 2 == 0 for t in range(8)):
                n2 = pari(G.change_ring(ZZ)).qfminim(2, 0)[0]
                if n2 == 240: found.append((str(alpha), str(beta)))
    return found
FJ = e8_forms(J); FsJ = e8_forms(sJ)
results["E8 forms (alpha, beta) on J"] = FJ
results["E8 forms (alpha, beta) on sigma(J)"] = FsJ
print("E8 forms on J:", FJ, " on sigma(J):", FsJ)

def gram_ab(basis, alpha, beta):
    return matrix(QQ, 8, 8, [alpha*ab(bil(x, y))[0] + beta*ab(bil(x, y))[1] for x in basis for y in basis]).change_ring(ZZ)
F2 = GF(2)
def make_model(basis, B):
    Binv = B.inverse()
    def jc(x): return coords(x) * Binv
    def mod2(x): return vector(F2, [int(c) % 2 for c in jc(x)])
    def ideal_mod2(h, side):
        return matrix(F2, [mod2(b*h if side == 'left' else h*b) for b in basis]).row_space()
    return jc, ideal_mod2
def try_twist(basis, B, GJ, h, side):
    jc, ideal_mod2 = make_model(basis, B)
    A = ideal_mod2(h, side); Ab = ideal_mod2(h.conjugate(), side)
    annA = A.basis_matrix().right_kernel_matrix(); annAb = Ab.basis_matrix().right_kernel_matrix()
    rows = [list(r)+list(r)+[0]*8 for r in annA.rows()] + [[0]*8+list(r)+list(r) for r in annA.rows()] + \
           [list(r)*3 for r in annAb.rows()]
    W = matrix(F2, rows).right_kernel()
    gensL = [vector(ZZ, [int(c) for c in w]) for w in W.basis()] + [2*e for e in identity_matrix(ZZ, 24).rows()]
    L = matrix(ZZ, gensL).echelon_form()[:24]
    GL = L * block_diagonal_matrix([GJ, GJ, GJ]) * L.transpose() / 2
    if GL not in MatrixSpace(ZZ, 24, 24) or GL.det() != 1: return "not unimodular"
    GL = GL.change_ring(ZZ)
    if any(GL[t, t] % 2 for t in range(24)): return "odd"
    n2 = pari(GL).qfminim(2, 0)[0]
    if n2 != 0: return f"even unimodular with {n2} roots"
    return f"Leech ({pari(GL).qfminim(4, 0)[0]} vectors of norm 4)"

# the three twists h that gave Leech on J (scratch/icosian_leech.out), all with left ideals
H = [(-r5/4 + QQ(3)/4) + i/2 + (-r5/4 - QQ(3)/4)*k,
     (r5/4 - QQ(3)/4) - i/2 + (r5/4 + QQ(3)/4)*k,
     (-r5/4 + QQ(3)/4) + (r5/4 + QQ(3)/4)*i - j/2]
GJ10 = gram_ab(J, 1, 0)
res_J = [try_twist(J, BJ, GJ10, h, 'left') for h in H]
results["J with form (1,0), glued by h (left)"] = res_J
fs = FsJ[0] if FsJ else None
res_sJ = {}
if fs:
    al, be = QQ(fs[0]), QQ(fs[1])
    GsJ = gram_ab(sJ, al, be)
    res_sJ[str(fs)] = [try_twist(sJ, BsJ, GsJ, sigma(h), 'left') for h in H]
if ("1", "0") in FsJ:
    res_sJ["('1', '0')"] = [try_twist(sJ, BsJ, gram_ab(sJ, 1, 0), sigma(h), 'left') for h in H]
results["sigma(J) glued by sigma(h) (left), by form"] = res_sJ
print("Leech checks:", res_J, res_sJ)

# (d) the golden-twist Hilbert theta difference over Q(sqrt5) (as in scratch/hilbert_theta.sage, hilbert_analyse.sage)
from scipy.signal import convolve
FFT_DIST = []
def theta_tables(basis):
    Nst = [[bil(x, y)/2 for y in basis] for x in basis]
    G1 = matrix(QQ, 8, 8, [ab(Nst[s][t])[0] for s in range(8) for t in range(8)])
    G2 = matrix(QQ, 8, 8, [ab(Nst[s][t])[1] for s in range(8) for t in range(8)])
    TJ = 2*G1 + G2
    res = pari((2*TJ).change_ring(ZZ)).qfminim(2*TMAX, 10**8)
    V = matrix(ZZ, res[2]).transpose().rows() if res[0] > 0 else []
    vecs = [vector(ZZ, [0]*8)] + V + [-v for v in V]
    r = np.zeros((256, TMAX + 1, 6*TMAX + 1), dtype=np.int64)
    for v in vecs:
        a = v*G1*v; b = v*G2*v; c = int(sum((int(x) % 2) << t for t, x in enumerate(v)))
        r[c, int(a), int(b) + 3*TMAX] += 1
    return r
def theta(basis, B, r, h):
    jc, ideal_mod2 = make_model(basis, B)
    A = ideal_mod2(h, 'left'); Ab = ideal_mod2(h.conjugate(), 'left')
    annA = A.basis_matrix().right_kernel_matrix(); annAb = Ab.basis_matrix().right_kernel_matrix()
    rows = [list(q)+list(q)+[0]*8 for q in annA.rows()] + [[0]*8+list(q)+list(q) for q in annA.rows()] + \
           [list(q)*3 for q in annAb.rows()]
    W = []
    for w in matrix(F2, rows).right_kernel():
        bits = [int(x) for x in w]
        W.append(tuple(sum(bits[8*m + t] << t for t in range(8)) for m in range(3)))
    shape = (3*TMAX + 1, 3*(6*TMAX) + 1)
    FR = np.fft.rfft2(r, s=shape, axes=(1, 2))
    acc = np.zeros(FR.shape[1:], dtype=np.complex128)
    for (c1, c2, c3) in W: acc += FR[c1] * FR[c2] * FR[c3]
    total = np.fft.irfft2(acc, s=shape); rounded = np.rint(total)
    dist = float(np.max(np.abs(total - rounded)))
    FFT_DIST.append(dist)
    assert dist < 0.25
    out = {}
    for a in range(shape[0]):
        for bb in range(shape[1]):
            n = int(rounded[a, bb])
            if n:
                b = bb - 3*(3*TMAX)
                if 2*a + b <= TMAX: out[(a, b)] = n
    return out
def by_ideal(tg, tr):
    D = {key: tr.get(key, 0) - tg.get(key, 0) for key in set(tr) | set(tg)}
    val = {}
    for (a, b), v in D.items():
        if v == 0: continue
        I = K.ideal(K(a//2) + K(b//2)*phi)
        val.setdefault(I, set()).add(v)
    assert all(len(s) == 1 for s in val.values())
    return {I: s.pop() for I, s in val.items()}
hg = (phi**-2 + i - phi**2*k)/2; hr = 1 + i
rJ = theta_tables(J)
valJ = by_ideal(theta(J, BJ, rJ, hg), theta(J, BJ, rJ, hr))
rS = theta_tables(sJ)
valS = by_ideal(theta(sJ, BsJ, rS, sigma(hg)), theta(sJ, BsJ, rS, sigma(hr)))
D1 = valJ[K.ideal(1)]
P11 = [p for p, e in K.ideal(11).factor()]; P19 = [p for p, e in K.ideal(19).factor()]
a = {name: valJ.get(I, 0) / D1 for name, I in (("p11", P11[0]), ("p11'", P11[1]), ("p19", P19[0]), ("p19'", P19[1]))}
results["golden theta D(1)"] = int(D1)
results["FFT max distance from an integer (4 theta runs)"] = FFT_DIST
results["normalized a at p11, p11', p19, p19'"] = {k_: str(v) for k_, v in a.items()}
def sig_ideal(I): return K.ideal([tau(g) for g in I.gens()])
results["D_sigma(I) = D(sigma(I)) at every ideal within the trace bound"] = all(valS.get(sig_ideal(I), 0) == v for I, v in valJ.items())
print("a values:", a)

checks["(a) sigma does not preserve the 120 unit icosians"] = results["unit icosians fixed by sigma (of 120)"] < 120
checks["(a) sigma(J) != J as Z-lattices"] = not results["sigma(J) = J as Z-lattices"]
checks["(b) sigma(J) is E8 for some form of the family"] = len(FsJ) > 0
checks["(c) sigma(h) glues three sigma(J) to Leech (every h, some E8 form of sigma(J))"] = \
    any(all("Leech" in s for s in v) for v in res_sJ.values())
checks["(d) a(p11) = a(p11') = 252"] = a["p11"] == a["p11'"] == 252
checks["(d) a(p19) = a(p19') = -220"] = a["p19"] == a["p19'"] == -220
checks["(d) D_sigma(I) = D(sigma(I))"] = results["D_sigma(I) = D(sigma(I)) at every ideal within the trace bound"]
results["checks"] = checks
for k_, v in checks.items(): print(f"check {k_}: {v}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage {sys.argv[0]}`\n"
            f"- sage: {_sage_version}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params, default=str)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k_, v in results.items():
        if k_ != "checks": f.write(f"| {k_} | {v} |\n")
    f.write("\n| check | holds |\n|---|---|\n")
    for k_, v in checks.items(): f.write(f"| {k_} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
