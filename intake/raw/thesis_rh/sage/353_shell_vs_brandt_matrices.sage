r"""
Falsification test for the Lean shell definition (2026-09-15).

Lean's RHClose.BrandtShellMatrix defines  T_n[i][j] = shellCard n i j / (2 w_j),
shellCard = #{z in Z^4 : quadraticValue (hessian i j) z = 2n}.

Here the same object is built from the ideal lattices (receipt 68's construction)
and compared against Sage's own BrandtModule(167).hecke_matrix(n), n <= NMAX.
Also re-runs the Eichler symmetry w_j T[i][j] = w_i T[j][i] with monodromy_weights.
"""
import json, os, time

p = 167
NMAX = 24
OUT = os.path.join("_out", "353_shell_vs_brandt.jsonl")
os.makedirs("_out", exist_ok=True)

BM = BrandtModule(p)
n_cls = BM.dimension()
ideals = BM.right_ideals()
w = [Integer(x) for x in BM.monodromy_weights()]
Nrm = [QQ(I.norm()) for I in ideals]
print("classes = %d, weights = %s" % (n_cls, w))

t0 = time.time()
r = [[None] * n_cls for _ in range(n_cls)]
for i in range(n_cls):
    for j in range(n_cls):
        L = ideals[i].multiply_by_conjugate(ideals[j])
        b = L.basis()
        G = matrix(QQ, 4, 4, lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
        H = 2 * (G / (Nrm[i] * Nrm[j]))
        den = H.denominator()
        Q = QuadraticForm(ZZ, matrix(ZZ, den * H))
        rep = Q.representation_number_list(NMAX * den + 1)
        r[i][j] = [int(rep[n * den]) for n in range(NMAX + 1)]
print("shell counts built in %.1fs" % (time.time() - t0))

rows = []
mismatches = []
for n in range(1, NMAX + 1):
    if gcd(n, p) != 1:
        continue
    Tn = matrix(QQ, n_cls, n_cls, lambda i, j: QQ(r[i][j][n]) / (2 * w[j]))
    Hn = BM.hecke_matrix(n)
    agree = bool(Tn == Hn)
    integral = all(Tn[i][j] in ZZ for i in range(n_cls) for j in range(n_cls))
    sym = all(w[j] * Tn[i][j] == w[i] * Tn[j][i] for i in range(n_cls) for j in range(n_cls))
    rowsum = set(sum(Tn[i][j] for j in range(n_cls)) for i in range(n_cls))
    ward = bool(rowsum == {sigma(n, 1)})
    if not agree:
        bad = [(i, j, str(Tn[i][j]), str(Hn[i][j]))
               for i in range(n_cls) for j in range(n_cls) if Tn[i][j] != Hn[i][j]]
        mismatches.append((n, bad[:4]))
    rows.append(dict(n=int(n), agrees_with_sage=agree, integral=bool(integral),
                     eichler_symmetric=bool(sym), ward=ward, rowsums=str(sorted(rowsum))))

with open(OUT, "w") as fh:
    for row in rows:
        fh.write(json.dumps(row) + "\n")

print("indices tested : %d" % len(rows))
print("agree with Sage: %d / %d" % (sum(1 for x in rows if x["agrees_with_sage"]), len(rows)))
print("integral       : %d / %d" % (sum(1 for x in rows if x["integral"]), len(rows)))
print("eichler symm   : %d / %d" % (sum(1 for x in rows if x["eichler_symmetric"]), len(rows)))
print("ward row sums  : %d / %d" % (sum(1 for x in rows if x["ward"]), len(rows)))
if mismatches:
    print("MISMATCHES:", mismatches[:3])
else:
    print("no mismatches")
