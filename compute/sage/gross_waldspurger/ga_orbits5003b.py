# ga_orbits5003b.py -- (c3) at 5003: assign eigenforms to the exact T2 factors (1, 3, 194, 220) by Newton power sums,
# masses by factor and W, and the cubic orbit's components on every CM-type cell.
import json, numpy as np
lev = np.load("../exp_hecke_generator/level_5003.npz"); u = lev["u"]; H = int(lev["H"]); CM = [int(a) for a in lev["CM"]]
Wp = [int(a) for a in lev["Wperm"]]; prq = [int(q) for q in lev["primes"]]
sq = np.sqrt(u)
A = {q: (lev["B%d" % q] * sq[None, :]) / sq[:, None] for q in prq}
rng = np.random.default_rng(20261026); cq = rng.normal(size=len(prq))
Ag = sum(c * A[q] for c, q in zip(cq, prq)); Ag = (Ag + Ag.T) / 2
ev, E = np.linalg.eigh(Ag)
lam2 = np.einsum("if,ij,jf->f", E, A[2], E)
Wm = np.zeros((H, H))
for a in range(H): Wm[Wp[a], a] = 1
eps = np.einsum("if,ij,jf->f", E, Wm, E)
w3 = np.exp(2j * np.pi / 3)
P = np.zeros(H, complex)
for k, a in enumerate(CM): P[a] += w3 ** k
z = P * sq; weta = np.abs(E.T @ z) ** 2
P0 = np.zeros(H); P0[CM] = 1; w0 = np.abs(E.T @ (P0 * sq)) ** 2
j0 = [i for i in range(H) if u[i] == 6]; x1 = np.zeros(H); x1[j0] = 1; w1 = np.abs(E.T @ (x1 * sq)) ** 2
eis = int(np.argmin(np.abs(lam2 - 3)))
cub = [int(np.argmin(np.abs(lam2 - r) + 10 * (np.abs(eps - 1) > 0.5))) for r in np.roots([1, 1, -2, -1])]
rest = [j for j in range(H) if j != eis and j not in cub]
minus = [j for j in rest if eps[j] < 0]; plus = [j for j in rest if eps[j] > 0]
print("j=0 cell(s):", j0, " sizes: Eis 1, cubic", len(cub), " W=-1 rest", len(minus), " W=+1 rest", len(plus))
# exact power sums of the degree-194 / 220 factors from Sage output: recompute via integer charpoly is in ga_orbits5003.log;
# here compare the float power sums of the W=-1 block with the trace of B2 restricted to the W=-1 eigenspace (exact integer).
Bm = (lev["B2"] - lev["B2"] @ Wm) / 2   # B2 (1 - W)/2: trace = sum over W=-1 of lambda2
for k in (1, 2, 3):
    tr_minus_exact = np.trace(np.linalg.matrix_power(lev["B2"], k) @ (np.eye(H) - Wm) / 2)
    print("power sum k=%d over W=-1 forms: float %.6f  trace(B2^k (1-W)/2) %.6f" % (k, (lam2[minus] ** k).sum(), tr_minus_exact))
out = dict(mass_eta=dict(eis=float(weta[eis]), cubic=float(weta[cub].sum()), W_minus_194=float(weta[minus].sum()), W_plus_220=float(weta[plus].sum())),
           mass_P0=dict(cubic=float(w0[cub].sum()), W_minus=float(w0[minus].sum()), W_plus=float(w0[plus].sum())),
           mass_x1=dict(cubic=float(w1[cub].sum()), W_minus=float(w1[minus].sum()), W_plus=float(w1[plus].sum())),
           cubic_lambda2=[float(lam2[j]) for j in cub], cubic_eps=[float(eps[j]) for j in cub],
           cubic_max_abs_component_on_CM_cells=float(np.abs(E[np.ix_(CM, cub)]).max()),
           cubic_max_abs_component_on_j0=float(np.abs(E[np.ix_(j0, cub)]).max()),
           cubic_max_abs_component_anywhere=float(np.abs(E[:, cub]).max()),
           W_minus_count=len(minus), W_plus_count=len(plus))
print(json.dumps(out, indent=1))
json.dump(out, open("ga_orbits5003b.json", "w"), indent=1)
# identity I2 per form at 5003 (float): w_f(P0) = (1/9) a2^2 (a3 - 1)^2 w_f(x1)
lam3 = np.einsum("if,ij,jf->f", E, A[3], E)
pred = lam2 ** 2 * (lam3 - 1) ** 2 * w1 / 9
cusp = [j for j in range(H) if j != eis]
err = np.max(np.abs(w0[cusp] - pred[cusp])); scale = np.max(w0[cusp])
print("I2 at 5003: max_f |w(P0) - a2^2(a3-1)^2 w(x1)/9| = %.2e (max w(P0) = %.3f)" % (err, scale))
# vector identity: U P0 vs (B3 - 1) B2 (U x1) / 3
x0v = u * P0; x1v = u * x1
print("I2 vector identity at 5003: max |x0 - (B3-1)B2 x1/3| = %.2e" % np.max(np.abs(x0v - (lev["B3"] - np.eye(H)) @ lev["B2"] @ x1v / 3)))
json.dump(dict(out, I2_max_err=float(err), I2_scale=float(scale)), open("ga_orbits5003b.json", "w"), indent=1)
