# multi_tag (2026-12-14). Tom: "Yes, multi-tag".
# Proposal (written before the run; the same text, with OpenAI's rules by paper line, is in
# compute/receipts/2026-12-14_multi_tag/RUN.md):
#   QUESTION: (1) for n = 1..4 tags, does the separated product (n factors, each its own Dwork phase, locked to the same
#   power, coefficient lambda_k^n) keep its local pressure below G(a + n mu_p) at every grid point (p in {2,3,5,7,1009,
#   10007}, a in {0.5,1,2}, lambda in {0.1,1}), with effective chemical potential n times the one-tag value? (2) does the
#   shared phase theta^n = exp(n pi (t - t^p)) give only one tag when p does not divide n (local pressure above G(a + n mu_p)
#   for n >= 2, below G(a + mu_p)), and at least n tags when p | n? (3) exact slopes min_k v/k of theta^n against d_p and
#   n d_p (p <= 13, K = 20 p^2)? (4) does the cap m d_p < 1 hold at every band prime, X = 10^4 ... 10^8 (q = 3)?
#   HYPOTHESIS: (1) yes everywhere, mu_eff(n) = n mu_eff(1) exactly; (2) p not dividing n: slope ~ d_p, pressure between
#   G(a + n mu_p) and G(a + mu_p) (one tag); p | n: slope >= 1 > n d_p, n tags hold; (3) shared slope ~ d_p (p not | n),
#   >= 1 (p | n), separated slope exactly n times the one-factor slope; (4) m d_p <= m/X < 1, about X^(-1/2).
#   REFUTES: (1) any separated L > G(a + n mu_p) (a stop); (2) a shared theta^n, p not | n, n >= 2, below G(a + n mu_p) at
#   every point; (4) any band prime with m d_p >= 1.
#   NODES: (none)
#
# theta^n = exp(n pi (t - t^p)), pi^(p-1) = -p: coefficient lambda^(n)_k = pi^k C_k with (k+1) C_(k+1) = n (C_k + C_(k-p+1))
# (from (theta^n)' = n pi (1 - p t^(p-1)) theta^n); E_k = k! C_k integers, E_(k+1) = n (E_k + k (k-1) ... (k-p+2) E_(k-p+1)),
# v(lambda^(n)_k) = k/(p-1) + v_p(E_k) - v_p(k!). n = 1 is Dwork's theta (tag_pressure).
#
# Run: sage compute/sage/multi_tag/multi_tag.sage > compute/receipts/2026-12-14_multi_tag/log.txt 2>&1

import math, time, subprocess

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"multi_tag  sage {version()}  commit {COMMIT}")
out()

def phase_vals(p, n, K):
    """v(lambda^(n)_k), k = 0..K, for theta(t)^n = exp(n pi (t - t^p)); exact rationals, v_p(p) = 1."""
    E = [Integer(1)]
    for k in range(K):
        nxt = E[k]
        j = k - p + 1
        if j >= 0:
            ff = Integer(1)
            for i in range(p - 1):
                ff *= (k - i)
            nxt = nxt + ff * E[j]
        E.append(n * nxt)
    vals, fv = [], 0
    for k in range(K + 1):
        if k > 0:
            fv += Integer(k).valuation(p)
        vals.append(QQ(k) / (p - 1) + E[k].valuation(p) - fv)
    return vals

# (3) slopes
out("(3) Slopes min_{1<=k<=K} v/k: shared phase theta^n against the separated product (n times one factor), K = 20 p^2")
out(f"{'p':>3} {'d_p':>9} | " + " | ".join(f"n={n}: shared  separated  n*d_p" for n in [1, 2, 3, 4]))
ONE = {}
for p in [2, 3, 5, 7, 11, 13]:
    K = 20 * p * p
    dp = QQ(p - 1) / p ^ 2
    v1 = phase_vals(p, 1, K)
    ONE[p] = v1
    s1 = min(v1[k] / k for k in range(1, K + 1))
    cells = []
    for n in [1, 2, 3, 4]:
        vn = phase_vals(p, n, K)
        sn = min(vn[k] / k for k in range(1, K + 1))
        cells.append(f"{float(sn):>10.6f} {float(n * s1):>10.6f} {float(n * dp):>7.4f}")
    out(f"{p:>3} {float(dp):>9.6f} | " + " | ".join(cells))
out(f"[{time.time() - T0:.1f}s]")
out()

# (1)-(2) pressures
RF = RealField(200)
def G(a, T):
    return -T * log(1 - exp(-a / T))
def Lsum(a, lam, T, v, scale, lp, D):
    return T * log(sum((-(a * d + lam * scale * RF(v[d]) * lp) / T).exp() for d in range(D + 1)))
def mu_of(L, a, T):
    return -T * log(1 - exp(-L / T)) - a

out("(1)-(2) Local pressures with n tags, T = 1: separated product (valuation n v(lambda_k)) and shared phase theta^n,")
out("        against G(a + n mu_p) (n tags) and G(a + mu_p) (one tag)")
out(f"{'p':>6} {'n':>2} {'a':>4} {'lam':>4} {'G(a+mu)':>11} {'G(a+n mu)':>11} {'L_sep':>11} {'L_shared':>11} "
    f"{'sep<=Gn':>7} {'sh<=Gn':>6} {'sh<=G1':>6} {'mu_sep/(n mu_1)':>15} {'mu_sh/mu_p':>10} {'mu_sh/(n mu_p)':>14}")
T = RF(1)
okSep = True
shared_rows = []
for p in [2, 3, 5, 7, 1009, 10007]:
    lp = RF(p).log()
    for n in [1, 2, 3, 4]:
        for a in [RF('0.5'), RF(1), RF(2)]:
            D = int(math.ceil(70 / float(a))) + 10
            v1 = phase_vals(p, 1, D)
            vn = phase_vals(p, n, D)
            for lam in [RF('0.1'), RF(1)]:
                mu = lam * RF(p - 1) / RF(p) ^ 2 * lp
                G1, Gn = G(a + mu, T), G(a + n * mu, T)
                L1 = Lsum(a, lam, T, v1, 1, lp, D)
                Lsep = Lsum(a, lam, T, v1, n, lp, D)
                Lsh = Lsum(a, lam, T, vn, 1, lp, D)
                sep_ok = Lsep <= Gn + RF('1e-40')
                okSep = okSep and sep_ok
                sh_n = Lsh <= Gn + RF('1e-40')
                sh_1 = Lsh <= G1 + RF('1e-40')
                mu1, musep, mush = mu_of(L1, a, T), mu_of(Lsep, a, T), mu_of(Lsh, a, T)
                shared_rows.append((p, n, sh_n, sh_1))
                out(f"{p:>6} {n:>2} {float(a):>4.1f} {float(lam):>4.1f} {float(G1):>11.8f} {float(Gn):>11.8f} "
                    f"{float(Lsep):>11.8f} {float(Lsh):>11.8f} {str(bool(sep_ok)):>7} {str(bool(sh_n)):>6} {str(bool(sh_1)):>6} "
                    f"{float(musep / (n * mu1)):>15.12f} {float(mush / mu):>10.5f} {float(mush / (n * mu)):>14.5f}")
out(f"check: separated L <= G(a + n mu_p) at every point: {okSep}")
for p in [2, 3, 5, 7, 1009, 10007]:
    for n in [2, 3, 4]:
        r = [(sn, s1) for (pp, nn, sn, s1) in shared_rows if pp == p and nn == n]
        out(f"  shared theta^{n} at p = {p:>5} ({'p | n' if n % p == 0 else 'p does not divide n'}): "
            f"below G(a + n mu) at {sum(1 for x in r if x[0])}/{len(r)} points, below G(a + mu) at {sum(1 for x in r if x[1])}/{len(r)}")
out(f"[{time.time() - T0:.1f}s]")
out()

# (4) the cap m d_p < 1
out("(4) The cap m d_p < 1 (multiples of p give every tag; tags truncate at m), largest at the bottom of the band")
out(f"{'X':>10} {'m':>6} {'p = next_prime(X)':>18} {'m d_p':>12} {'1/sqrt X':>10} {'m d_p < 1':>9}")
for X in [10 ^ 4, 10 ^ 5, 10 ^ 6, 10 ^ 7, 10 ^ 8]:
    m = 1
    while (3 * m) ^ 2 <= X:
        m *= 3
    p = next_prime(X)
    md = QQ(m) * (p - 1) / p ^ 2
    out(f"{X:>10} {m:>6} {p:>18} {float(md):>12.4e} {float(1 / sqrt(RF(X))):>10.4e} {str(md < 1):>9}")
out(f"[{time.time() - T0:.1f}s]")
out()
out(f"total wall time {time.time() - T0:.1f}s")
