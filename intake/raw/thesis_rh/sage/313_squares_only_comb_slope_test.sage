"""
313_squares_only_comb_slope_test.sage — 2026-09-11

NUMERICAL TEST of BRS 2020 §4.4's "the prime side survives only at SQUARES", in the
framework's own objects, extended past receipt 93's n <= 9.

BRS §4.4:  W.U_n = pi^{-1} Lambda(n)/sqrt(n) if n is a SQUARE, else 0.
The note records "93's blind b_4/b_9 ~ 1/12 square-detection", where b_n is the slope
in the LEVEL p of the cuspidal Hecke trace:

    t_cusp(n,p) = tr B_n(p) - sigma_1(n)        (Brandt = Eisenstein (+) cuspidal)
    least-squares fit  t_cusp(n,p) = a_n + b_n * p   over a tower of prime levels.

PREDICTION REGISTERED BEFORE THE RUN (Eichler-Selberg identity term, weight 2:
(k-1)/12 * psi(N) * n^{k/2-1} * [n square], psi(p) = p+1):

    b_n = 1/12 = 0.0833333...   exactly when n is a perfect square
    b_n = 0                     otherwise
    and the intercept a_n should pick up the +1 of psi(p) = p+1, i.e. a_n ~ 1/12 too
    at squares.

FALSIFIER: a nonzero slope at a non-square n, or a slope away from 1/12 at a square.

Outputs: _out/313_squares_only_comb_slope_test.jsonl  (one row per n, appended)
"""
import json, os, time
import numpy as np

OUT = "_out/313_squares_only_comb_slope_test.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

NMAX = 30
LEVELS = [int(p) for p in prime_range(23, 260)]
say("levels: %d primes from %d to %d ; n = 2..%d" % (len(LEVELS), LEVELS[0], LEVELS[-1], NMAX))
say("ETA: one BrandtModule per level, Hecke matrices n = 2..%d each. Progress per level." % NMAX)

T0 = time.time()
# t[n][i] = t_cusp(n, LEVELS[i])
tvals = {n: [] for n in range(2, NMAX + 1)}
used = {n: [] for n in range(2, NMAX + 1)}
for i, p in enumerate(LEVELS):
    Bm = BrandtModule(p)
    for n in range(2, NMAX + 1):
        if gcd(n, p) != 1:
            continue
        T = Bm.hecke_matrix(n)
        t = ZZ(T.trace()) - ZZ(sigma(n, 1))
        tvals[n].append(float(t))
        used[n].append(float(p))
    if i % 8 == 0 or i == len(LEVELS) - 1:
        say("   level %d/%d  p=%d   elapsed %.1fs" % (i + 1, len(LEVELS), p, time.time() - T0))

say("")
say("%-5s %-8s %-16s %-16s %-14s %-12s %-10s" %
    ("n", "square?", "b_n (slope)", "b_n - 1/12", "a_n (intercept)", "resid rms", "Lambda(n)"))
ONE12 = float(1) / float(12)
bad = []
for n in range(2, NMAX + 1):
    ps = np.array(used[n]); ts = np.array(tvals[n])
    if len(ps) < 5:
        continue
    A = np.vstack([np.ones_like(ps), ps]).T
    sol, *_ = np.linalg.lstsq(A, ts, rcond=None)
    a_n, b_n = float(sol[0]), float(sol[1])
    resid = float(np.sqrt(np.mean((A @ sol - ts) ** 2)))
    sq = ZZ(n).is_square()
    F = ZZ(n).factor()
    lam = float(log(F[0][0])) if len(F) == 1 else 0.0
    # flag a violation of the prediction
    if sq and abs(b_n - ONE12) > 1e-6: bad.append((n, "square slope != 1/12", b_n))
    if (not sq) and abs(b_n) > 1e-6:   bad.append((n, "nonsquare slope != 0", b_n))
    say("%-5d %-8s %-16.10f %-16.3e %-14.6f %-12.3e %-10.6f"
        % (n, "YES" if sq else "-", b_n, b_n - ONE12, a_n, resid, lam))
    row({"n": n, "is_square": bool(sq), "b_n": b_n, "b_minus_1_12": b_n - ONE12,
         "a_n": a_n, "resid_rms": resid, "vonMangoldt": lam,
         "n_levels": len(ps),
         "prediction_ok": bool((sq and abs(b_n - ONE12) <= 1e-6) or
                               ((not sq) and abs(b_n) <= 1e-6))})
say("")
if bad:
    say("PREDICTION VIOLATIONS (%d):" % len(bad))
    for z in bad: say("   n=%d  %s  b=%.10f" % z)
else:
    say("PREDICTION HOLDS at every n tested: b_n = 1/12 exactly at squares, 0 otherwise.")
row({"summary": True, "violations": len(bad), "bad": [[int(z[0]), z[1], z[2]] for z in bad],
     "NMAX": NMAX, "n_levels": len(LEVELS)})
fh.close()
say("wrote " + OUT)
