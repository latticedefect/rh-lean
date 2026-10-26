# ss_control.sage -- random photon-free control vectors at level p (part D).  Usage: sage ss_control.sage p NCPU NMAX NSEED
# For each seed: support = 6 random non-CM classes, P real Gaussian, photon removed (sum_b P_b = 0, the Eichler pairing with
# the Eisenstein vector in the P-coordinates of rows_identities.sage), x = U P.  Rows S_v(n) = P^T M(n) P, D_v(n) = P^T M(n) (W P).
# "raw": the vector as drawn.  "bal": P' = P+/|P+| + P-/|P-| (Eichler norms), P+- = (P +- WP)/2, so that D(1) = 0 (equal mass
# in the two W-sectors, as for the eta row) but no window identity beyond n = 1.  W from exp_hecke_generator (Wperm).
import sys, json, time, math
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]); NMAX = int(sys.argv[3]); NSEED = int(sys.argv[4])
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
lev = np.load("../exp_hecke_generator/level_%d.npz" % p)
Wp = [int(a) for a in lev["Wperm"]]; xs = [int(a) for a in lev["CM"]]; uu = [int(round(x)) for x in lev["u"]]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
assert H == len(Wp)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
assert u == uu, "unit counts differ from the cache"
log("H = %d, right ideals done" % H)
rng = np.random.default_rng(int(20261026 + p))
nonCM = [a for a in range(H) if a not in xs]
vecs = []
for s in range(NSEED):
    supp = sorted(int(a) for a in rng.choice(nonCM, size=6, replace=False))
    c = rng.normal(size=6)
    P = {a: float(ci) for a, ci in zip(supp, c)}
    m = sum(P.values()) / 6.0
    P = {a: v - m for a, v in P.items()}
    WP = {Wp[a]: v for a, v in P.items()}
    Pp = {}; Pm = {}
    for a, v in P.items(): Pp[a] = Pp.get(a, 0) + v / 2; Pm[a] = Pm.get(a, 0) + v / 2
    for a, v in WP.items(): Pp[a] = Pp.get(a, 0) + v / 2; Pm[a] = Pm.get(a, 0) - v / 2
    nrm = lambda Q: math.sqrt(sum(u[a] * v * v for a, v in Q.items()))
    npp, npm = nrm(Pp), nrm(Pm)
    Pb = {}
    for a, v in Pp.items(): Pb[a] = Pb.get(a, 0) + v / npp
    for a, v in Pm.items(): Pb[a] = Pb.get(a, 0) + v / npm
    vecs.append(dict(seed=s, supp=supp, P=P, Pb=Pb, mass_plus=npp ** 2, mass_minus=npm ** 2, nfixed=sum(1 for a in supp if Wp[a] == a)))
    log("seed %d: support %s (W-fixed %d), sector masses %.4f / %.4f" % (s, supp, vecs[-1]["nfixed"], npp ** 2, npm ** 2))
cls = sorted(set(a for v in vecs for a in v["supp"]) | set(Wp[a] for v in vecs for a in v["supp"]))
pairs = sorted(set((max(a, b), min(a, b)) for v in vecs for A in [sorted(set(v["supp"]) | set(Wp[a] for a in v["supp"]))] for a in A for b in A))
log("theta pairs: %d to n = %d" % (len(pairs), NMAX))
@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
th = {}
for (args, kw), val in theta_pair([(a, b, NMAX) for (a, b) in pairs]): th[(args[0], args[1])] = np.array(val, dtype=float)
log("theta done")
def Mrow(Q1, Q2):
    r = np.zeros(NMAX + 1)
    for a, c1 in Q1.items():
        for b, c2 in Q2.items():
            r += c1 * c2 * th[(max(a, b), min(a, b))]
    return r
out = {}
for v in vecs:
    for kind in ("raw", "bal"):
        Q = v["P"] if kind == "raw" else v["Pb"]
        WQ = {Wp[a]: c for a, c in Q.items()}
        S = Mrow(Q, Q); D = Mrow(Q, WQ); S[0] = 0; D[0] = 0
        out["s%d_%s_S" % (v["seed"], kind)] = S; out["s%d_%s_D" % (v["seed"], kind)] = D
        log("seed %d %s: S(1) = %.4f, D(1) = %.4e, S(2..4) = %s, D(2..4) = %s" % (v["seed"], kind, S[1], D[1], np.round(S[2:5], 4), np.round(D[2:5], 4)))
np.savez("ctrl_%d.npz" % p, **out)
json.dump([dict(seed=v["seed"], supp=v["supp"], nfixed=int(v["nfixed"]), mass_plus=float(v["mass_plus"]), mass_minus=float(v["mass_minus"])) for v in vecs], open("ctrl_%d.json" % p, "w"), indent=1)
log("done")
