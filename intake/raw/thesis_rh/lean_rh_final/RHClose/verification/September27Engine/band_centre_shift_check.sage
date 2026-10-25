"""
band_centre_shift_check.sage (2026-09-27)
lambda_min of the certificate centre M/2^100 (band_certificate.json), and of the same centre with the diagonal mu term
moved from the certified window's midpoint to mu = Re psi(1/4 + 45i/2) - log pi - sqrt2 log2 (60 digits).
Writes band_centre_shift_check.json.
"""
import json, os, sys
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine_mirror as e
mp.mp.dps = int(120)
J = int(45)
d = json.load(open(os.path.join(HERE, "band_certificate.json")))
M = mp.matrix(J, J)
for a in range(J):
    for b in range(J):
        M[a, b] = mp.ldexp(mp.mpf(int(d["M"][a][b])), int(-100))
ev, Q = mp.eigsy(M)
k0 = min(range(J), key=lambda k: ev[k])
mu_true = mp.re(mp.digamma(mp.mpf(1) / 4 + mp.mpc(0, 45) / 2)) - mp.log(mp.pi) - mp.sqrt(2) * mp.log(2)
mu_mid = (mp.mpf(988506701981765) + mp.mpf(988506701982093)) / 2 / mp.mpf(10) ** 15
aw = mp.log(mp.mpf(299) / 100) / 2
dmu = mu_true - mu_mid
M2 = M.copy()
for i in range(J):
    M2[i, i] += dmu * 2 * aw / (4 * i + 1)
ev2, Q2 = mp.eigsy(M2)
lam2 = min(ev2[k] for k in range(J))
first_order = dmu * sum(Q[i, k0] ** 2 * 2 * aw / (4 * i + 1) for i in range(J))
out = {"lambda_min_centre": mp.nstr(ev[k0], 25), "mu_true": mp.nstr(mu_true, 25), "mu_mid": mp.nstr(mu_mid, 25),
       "mu_true_minus_mid": mp.nstr(dmu, 10), "first_order_shift": mp.nstr(first_order, 10),
       "lambda_min_centre_mu_true": mp.nstr(lam2, 25), "receipt_299_lambda_min": "1.8918460e-10"}
for k, v in out.items():
    print(k, v, flush=True)
json.dump(out, open(os.path.join(HERE, "band_centre_shift_check.json"), "w"), indent=1)
