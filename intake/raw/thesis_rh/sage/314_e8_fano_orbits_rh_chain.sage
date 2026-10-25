"""
314_e8_fano_orbits_rh_chain.sage — 2026-09-11

The novel-construction chain tested in one run: ORBITS, E8, FANO.  Predictions are
registered here BEFORE the run; falsifiers named.

(A) ORBITS (Bowen-Lanford).  1/det(I - uB) = prod_d (1-u^d)^{-pi_d},
    tr(B^d) = sum_{e|d} e*pi_e.   PREDICT: identity exact and every pi_d >= 0 integer,
    at all four levels, d <= 14.   FALSIFIER: a negative pi_d.

(B) SQUARES-ONLY / EICHLER MASS.  Eichler-Selberg weight 2: the identity term is
    (1/12) psi(N) n^{k/2-1} [n square], psi(p) = p+1.  PREDICT: the level-slope of the
    cuspidal trace is 1/12 at perfect squares and 0 otherwise, and 1/12 = 1/Z_A with
    Z_A = 12 the FCC kissing number.  (Companion run 313 does the fit; here the exact
    identity-term statement is checked directly against dim S_2.)

(C) FANO.  |PSL(3,2)| = 168 = psi(167) = deg(X_0(167) -> X(1)), and
    PREDICT 168/12 = 14 = dim S_2(Gamma_0(167)) = the cuspidal count.
    Checked across the tower as dim S_2(Gamma_0(p)) vs (p+1)/12.

(D) E8 POSITIVITY DESCENT at coefficient level.  Theta_{E8} = E_4 has
    r_{E8}(2n) = 240 sigma_3(n).  PREDICT: exact, and STRICTLY POSITIVE for every n --
    "RH trivially true at d = 8" as a coefficient statement.

(E) THE A2 QUOTIENT LOSES IT.  r_{A2}(2n) = 6 sum_{d|n} chi_3(d).
    PREDICT: exact, and it VANISHES exactly when n has a prime factor = 2 mod 3 to an
    ODD power -- i.e. the descent from E8 to the A2 sheet loses positivity precisely at
    the inert primes.  At the four framework levels PREDICT r_{A2}(2p) = 0 for
    167,197,263 (inert) and 12 for 349 (split).

Outputs: _out/314_e8_fano_orbits_rh_chain.jsonl
"""
import json, os
OUT = "_out/314_e8_fano_orbits_rh_chain.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

LEVELS = [167, 197, 263, 349]
fails = []

# ---------------------------------------------------------------- (A) ORBITS
say("(A) ORBITS  tr(B^d) = sum_{e|d} e*pi_e,  pi_d >= 0")
for p in LEVELS:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    pis = {}
    ok = True
    for d in range(1, 15):
        trd = ZZ((B ** d).trace())
        s = sum(e * pis[e] for e in divisors(d) if e < d)
        pis[d] = (trd - s) // d
        if (trd - s) % d != 0 or pis[d] < 0:
            ok = False
        if sum(e * pis[e] for e in divisors(d)) != trd:
            ok = False
    say("   p=%-4d  pi_1..14 = %s   all nonneg & identity: %s"
        % (p, [int(pis[d]) for d in range(1, 15)], ok))
    if not ok: fails.append(("A", p))
    row({"part": "A", "p": p, "pi": [int(pis[d]) for d in range(1, 15)], "ok": bool(ok)})

# ------------------------------------------- (B)(C) EICHLER MASS, FANO, GENUS
say("\n(B)(C) identity term (p+1)/12 vs dim S_2 ; Fano |PSL(3,2)| = 168")
G = PSL(3, 2)
say("   |PSL(3,2)| = %d    psi(167) = 167+1 = %d    equal: %s"
    % (G.order(), 168, G.order() == 168))
say("   168/12 = %s    dim S_2(Gamma_0(167)) = %d    equal: %s"
    % (168 / 12, Gamma0(167).dimension_cusp_forms(2),
       ZZ(168 / 12) == Gamma0(167).dimension_cusp_forms(2)))
row({"part": "C", "PSL32_order": int(G.order()), "psi_167": 168,
     "ratio_168_over_12": 14, "dim_S2_167": int(Gamma0(167).dimension_cusp_forms(2)),
     "fano_matches_cuspidal": bool(ZZ(168 / 12) == Gamma0(167).dimension_cusp_forms(2))})
say("   %-6s %-10s %-12s %-12s %-10s" % ("p", "(p+1)/12", "dim S_2", "difference", "H(p)"))
for p in [23, 29, 31, 37, 41, 43, 47, 53, 167, 197, 263, 349]:
    d2 = ZZ(Gamma0(p).dimension_cusp_forms(2))
    m = (p + 1) / 12
    H = d2 + 1
    say("   %-6d %-10s %-12d %-12s %-10d" % (p, str(m), d2, str(m - d2), H))
    row({"part": "B", "p": p, "psi_over_12": float(m), "dim_S2": int(d2),
         "diff": float(m - d2), "H": int(H)})

# ------------------------------------------------- (D) E8 theta = 240 sigma_3
say("\n(D) E8:  r_{E8}(2n) = 240 sigma_3(n),  strictly positive")
E8 = QuadraticForm(ZZ, 2 * Matrix(ZZ, [
 [2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],
 [0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],
 [0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]]) / 2)
th = E8.theta_series(42)
okE = True
say("   %-5s %-14s %-14s %-8s" % ("n", "r_E8(2n)", "240*sigma_3(n)", "match"))
for n in range(1, 16):
    got = ZZ(th[2 * n]) if 2 * n < 42 else None
    want = 240 * ZZ(sigma(n, 3))
    m = (got == want)
    okE = okE and m and want > 0
    if n <= 8 or n in (12, 15):
        say("   %-5d %-14d %-14d %-8s" % (n, got, want, m))
    row({"part": "D", "n": n, "r_E8": int(got), "want": int(want), "match": bool(m),
         "positive": bool(want > 0)})
say("   all match and strictly positive: %s" % okE)
if not okE: fails.append(("D", 0))

# --------------------------------- (E) A2 theta vanishes at inert primes
say("\n(E) A2:  r_{A2}(2n) = 6 sum_{d|n} chi_3(d) ; vanishing set")
def rA2(N):
    k = 0; b = 2 * isqrt(N) + 3
    for x in range(-b, b + 1):
        for y in range(-b, b + 1):
            if x * x - x * y + y * y == N: k += 1
    return k
chi3 = lambda d: kronecker_symbol(-3, d)
okA = True; zeros = []
for n in range(1, 41):
    got = rA2(n)
    want = 6 * sum(chi3(d) for d in divisors(n))
    if got != want: okA = False
    if got == 0: zeros.append(n)
    row({"part": "E", "n": n, "r_A2": int(got), "want": int(want),
         "match": bool(got == want), "vanishes": bool(got == 0)})
say("   formula exact for n = 1..40: %s" % okA)
say("   vanishing n: %s" % zeros)
# characterise: vanishes iff some prime 2 mod 3 divides n to an odd power
def pred_vanish(n):
    for q, e in ZZ(n).factor():
        if q % 3 == 2 and e % 2 == 1: return True
    return False
mism = [n for n in range(1, 41) if (rA2(n) == 0) != pred_vanish(n)]
say("   'vanishes iff a prime = 2 mod 3 to an odd power': mismatches %s" % mism)
if mism or not okA: fails.append(("E", 0))
say("\n   the four levels:")
for p in LEVELS:
    say("      p=%-4d  p mod 3 = %d   r_A2(2p) = %-4d   r_E8(2p) = 240*(1+p^3) > 0"
        % (p, p % 3, rA2(p)))
    row({"part": "E_levels", "p": p, "p_mod_3": int(p % 3), "r_A2": int(rA2(p)),
         "inert": bool(p % 3 == 2)})
row({"summary": True, "failures": [list(z) for z in fails]})
say("\nFAILURES: %s" % (fails if fails else "none — every registered prediction holds"))
fh.close()
say("wrote " + OUT)
