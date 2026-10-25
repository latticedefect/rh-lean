# Does Tom's complex-time / 6pi construction predict the cubic Gauss sum sheets?
# Target (115 split primes p = 1 mod 3 below 1500): Gauss phase phi_p = arg gamma(pi), sheet k_p in {0,1,2}
#   with gamma^3 = angle(pi), phi_p = arg(angle)/3 + 2 pi k_p / 3.
# Model 1 (time phases, KISSING/SIGNED-COMPLEX-WAVE): theta_p(t) = t log p wound on 6pi:
#   sheet_hat = floor(theta / 2pi) mod 3 ; phase_hat = (theta mod 6pi) / 3.   Scan t in (0, 300].
# Model 2 (FrobeniusTrace e^{-iBt}): Sato-Tate angle of each level-167 eigenform (14 embeddings,
#   incl. the golden Q(sqrt5) doublet) at p; sheet_hat = floor(3 theta/pi) mod 3 (theta tripled on 6pi).
# Scores: sheet matches (best of 6 relabelings: k -> +-k + c) and circular correlation mean cos(phi - phi_hat).
# Null: identical search on shuffled targets (200 shuffles); report the fraction of shuffles >= observed.
import numpy as np, cmath, math
K.<w> = NumberField(x^2 + x + 1)
sqrtm3 = 1 + 2*w
emb = [e for e in K.embeddings(CC) if e(w).imag() > 0][0]
def primary(pi):
    for u in [1, -1, w, -w, w^2, -w^2]:
        q = u * pi
        if q[0] % 3 == 2 and q[1] % 3 == 0: return q
P, PHI, KS = [], [], []
for p in prime_range(7, 1500):
    if p % 3 != 1: continue
    pi = primary(K.ideal(p).factor()[0][0].gens_reduced()[0])
    F = K.residue_field(K.ideal(pi)); wF = F(w)
    tr = float((1 / (pi * sqrtm3)).trace()); z = [1, complex(emb(w)), complex(emb(w))**2]
    g = 0j
    for xi in range(1, p):
        r = F(xi) ** ((p - 1) // 3)
        g += z[0 if r == 1 else (1 if r == wF else 2)] * cmath.exp(2j * math.pi * tr * xi)
    gam = g / math.sqrt(p); a = complex(emb(pi)); a /= abs(a)
    k = int(round(float((cmath.phase(gam) - cmath.phase(a) / 3) / (2 * math.pi / 3)))) % 3
    P.append(int(p)); PHI.append(cmath.phase(gam) % (2 * math.pi)); KS.append(k)
P = np.array(P, float); PHI = np.array(PHI); KS = np.array(KS)
n = len(P); rng = np.random.default_rng(1)
SHUF = [rng.permutation(n) for _ in range(200)]

def best_sheet(pred):           # pred: (models, n) ints; best match fraction over 6 relabelings
    out = np.zeros(pred.shape[0])
    for s in (1, -1):
        for c in range(3):
            out = np.maximum(out, ((s * pred + c) % 3 == KS_cur[None, :]).mean(1))
    return out.max()
def best_phase(phat):           # phat: (models, n) radians
    return np.cos(PHI_cur[None, :] - phat).mean(1).max()

def report(name, pred, phat=None):
    global KS_cur, PHI_cur
    KS_cur, PHI_cur = KS, PHI
    obs_s = best_sheet(pred); obs_p = best_phase(phat) if phat is not None else None
    ns, npz = [], []
    for perm in SHUF:
        KS_cur, PHI_cur = KS[perm], PHI[perm]
        ns.append(best_sheet(pred))
        if phat is not None: npz.append(best_phase(phat))
    line = f"{name}: sheet match {obs_s:.3f} (null max median {np.median(ns):.3f}, p = {np.mean(np.array(ns) >= obs_s):.2f})"
    if phat is not None:
        line += f" | phase corr {obs_p:+.3f} (null median {np.median(npz):+.3f}, p = {np.mean(np.array(npz) >= obs_p):.2f})"
    print(line)

# Model 1: time phases t log p on the 6pi cover
T = np.arange(0.01, 300.0, 0.01)
theta = T[:, None] * np.log(P)[None, :]
report("Model 1  time phase t*log p, t in (0,300]", np.floor(theta / (2 * np.pi)).astype(int) % 3,
       (theta % (6 * np.pi)) / 3)

# Model 2: Frobenius angles of the level-167 eigenforms
fams = []
for f in Newforms(167, names='c'):
    Kf = f.base_ring(); qe = f.q_expansion(int(P.max()) + 1)
    for e in (Kf.embeddings(RR) if Kf != QQ else [lambda v: RR(v)]):
        ap = np.array([float(e(qe[int(p)])) for p in P])
        th = np.arccos(np.clip(ap / (2 * np.sqrt(P)), -1, 1))
        fams.append((f"deg{Kf.degree() if Kf != QQ else 1}", th))
print("level-167 eigenforms (embeddings):", len(fams), "| coefficient-field degrees:", sorted({n for n, _ in fams}))
TH = np.array([th for _, th in fams])
report("Model 2  Frobenius angle (all 14 forms)", np.floor(3 * TH / np.pi).astype(int) % 3, 3 * TH % (2 * np.pi))
gold = np.array([th for nme, th in fams if nme == "deg2"])
if len(gold):
    report("Model 2g golden doublet only        ", np.floor(3 * gold / np.pi).astype(int) % 3, 3 * gold % (2 * np.pi))
