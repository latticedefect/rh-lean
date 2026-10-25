"""
97 -- The spectrum of H = (q+1)I - B_2(167) in Hartnoll-Yang's variables.
On the (q+1)-regular tree the adjacency eigenvalue is lambda(s) = q^s + q^{1-s}: real s in (1/2, 1]
is the complementary series (|lambda| > 2 sqrt q), s = 1/2 + i t the principal series (|lambda| <= 2 sqrt q),
s in {0, 1} the trivial representation (lambda = q + 1). Hartnoll-Yang's WDW states have conformal weight
Delta = 1/2 + i eps (their eq. 29), the principal series of SL(2,R); Turok's near-de-Sitter modes have index
nu = (1/2) sqrt(1 - 4 mu^2/H^2) (2021, eq. 17): real nu = complementary (light, mu < H/2), imaginary = principal.
 (a) map each eigenvalue of B_2(167) to s: photon -> {0, 1}; every cuspidal mode -> 1/2 + i t_k with
     t_k = theta_k / log q, the framework's "end-of-time energies" at the place q = 2; the gap at s = 1/2.
 (b) the golden pair's two energies; Turok's threshold restated.
 (c) the order of vanishing of the golden newform's L-function at the centre (Hartnoll's Hagedorn exponent
     for the odd sector): L(f,1), L'(f,1) via Dokchitser on both real embeddings.
2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
q = 2
R = RealField(60); C = ComplexField(60)
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); U = Bm.hecke_matrix(167)
lam = sorted(B.change_ring(RDF).eigenvalues(), reverse=True)
phi = (1+sqrt(R(5)))/2
Pm = (identity_matrix(QQ,15) - U)/2
def s_of(lamv):
    lamv = R(lamv)
    if abs(lamv - 3) < 1e-9: return ("trivial", [R(0), R(1)], None)
    if abs(lamv) <= 2*sqrt(R(q)):
        th = acos(lamv/(2*sqrt(R(q))))          # lambda = 2 sqrt q cos(theta), theta = t log q
        return ("principal", R(1)/2, th/log(R(q)))
    # complementary: q^s + q^{1-s} = lambda, s real in (1/2,1]
    x = var('x'); sol = find_root(q^x + q^(1-x) - lamv, 0.5, 1.0)
    return ("complementary", R(sol), None)
P("=== (a) the 15 eigenvalues of B_2(167) in the tree parameter lambda = q^s + q^{1-s}, q = 2 ===")
P("  %10s  %-14s %8s %12s  %s" % ("lambda", "series", "Re s", "t = Im s", "sector"))
rows = []
for lv in lam:
    kind, sv, t = s_of(lv)
    if abs(lv-3) < 1e-9: sec = "photon (Eisenstein)"
    elif abs(abs(lv)-float(phi)) < 1e-6 or abs(abs(lv)-float(1/phi)) < 1e-6: sec = "GOLDEN (odd, arrow)"
    else: sec = "wild (even)"
    if kind == "trivial":
        P("  %10.6f  %-14s %8s %12s  %s" % (lv, kind, "0 and 1", "-", sec)); rows.append((float(lv), kind, "0,1", None, sec))
    else:
        P("  %10.6f  %-14s %8.3f %12.6f  %s" % (lv, kind, sv, t, sec)); rows.append((float(lv), kind, float(sv), float(t), sec))
    # verify lambda = q^s + q^{1-s}
    if kind == "principal":
        s_ = C(R(1)/2, t); assert abs(C(q)^s_ + C(q)^(1-s_) - lv) < 1e-12
res["rows"] = rows
ncomp = sum(1 for r in rows if r[1] == "complementary")
P("  complementary-series (non-tempered) cuspidal modes: %d   (Deligne: none; Selberg's 1/4 would be the weight-0 analogue)" % ncomp)
P("  the gap: (q+1) - lambda at s = 1/2 (t = 0) is (sqrt q - 1)^2 = %.6f ; at s in {0,1} it is 0 (the photon, Ward identity)" % ((sqrt(R(q))-1)^2))
P("  H = (q+1) - lambda(s) = (sqrt q - 1)^2 + 2 sqrt q (1 - cos(t log q)) on the principal line:")
P("     a lattice dispersion with mass (sqrt q - 1) and momentum t log q; Hartnoll's Laplacian is 1/4 + eps^2 on his line.")
P("  the photon's Ihara roots u = 1, 1/q are s = 0, 1: the two ENDPOINTS of the complementary series = the trivial rep;")
P("  Turok 2021: only massless fields reach the de Sitter boundary (nu = 1/2 exactly at mu = 0); here only the photon")
P("  sits at s in {0,1}, every massive mode is on the principal line (mu > H/2 in his variables): no light massive field.")
res["gap_at_half"] = float((sqrt(R(q))-1)^2); res["n_complementary_cuspidal"] = int(ncomp)

P()
P("=== (b) the golden pair's end-of-time energies at q = 2 ===")
for lv, nm in [(1/phi, "1/phi"), (-phi, "-phi")]:
    th = acos(R(lv)/(2*sqrt(R(q)))); t = th/log(R(q))
    P("  lambda = %-6s : theta = %.6f rad = %.4f deg ; t = theta/log 2 = %.6f ; Delta = 1/2 + i t" % (nm, th, th*180/pi, t))
    res["golden_t_%s" % nm] = float(t)
P("  their sum is the Frobenius angle pair of X^2 + X + 2 at q = 2: arg = 110.7048 deg (receipt 55) -- the sector's,")
P("  not the modes'; the two mode energies are the two places of Q(sqrt5) read at the 2-adic frequency.")

P()
P("=== (c) order of the central zero of L(f_6, s) -- Hartnoll's Hagedorn exponent for the odd sector ===")
N = Newforms(Gamma0(167), 2, names='a')
gold = [f for f in N if f.hecke_eigenvalue_field().degree() == 2 and f.hecke_eigenvalue_field().discriminant() == 5]
assert len(gold) == 1
f = gold[0]
P("  golden newform: a_2 = %s, field %s" % (f[2], f.hecke_eigenvalue_field()))
for emb in (0, 1):
    L = f.lseries(embedding=emb, prec=53)
    v0 = L(1); ts = L.taylor_series(1, 4)
    P("  embedding %d : L(1) = %s ; Taylor at s=1: %s" % (emb, v0, ts))
    res["L_emb%d" % emb] = dict(L1=str(v0), taylor=str(ts))
P("  if L(1) = 0 and L'(1) != 0 on both embeddings: analytic rank exactly 1 per place, i.e. the odd sector's")
P("  central zero is SIMPLE -- Hartnoll's <E> ~ 1/(2(s - 1/2)) divergence is a simple pole for the arrow state;")
P("  and by Gross-Zagier / Kolyvagin for the RM surface A_f, rank A_f(Q) = 2: a Heegner point of infinite order.")
os.makedirs("_out", exist_ok=True)
open("_out/97_end_of_time_energies_and_the_series_threshold.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/97_end_of_time_energies_and_the_series_threshold.json", "w"), indent=1, default=str)
print("wrote _out/97_*")
