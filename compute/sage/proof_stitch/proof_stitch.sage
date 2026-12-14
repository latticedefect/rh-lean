# proof_stitch (2026-12-14). Tom: "can you explore way to stitch the two togethr e.g. a stuhuka and links my new physics
# thesis". The p-adic side of one meeting point of OpenAI's ERH proof and Alpoge's GRH proof (grh-compact).
# Proposal (written before the run; the same text, with the objects, is in compute/receipts/2026-12-14_proof_stitch/RUN.md):
#   QUESTION: (1) p in {3,5,7,11,13}: is OpenAI's tag value zeta = theta(1) (theta(X) = exp(pi(X - X^p)), pi^(p-1) = -p,
#   their LocalData.pi) a primitive p-th root of unity with zeta = 1 + pi mod pi^2? (2) does every Gauss sum
#   G_a = sum_{x in F_p^*} omega(x)^(-a) zeta^x (1 <= a <= p-2, omega Teichmueller) equal -pi^a Gamma_p(a/(p-1))
#   (Gross-Koblitz with OpenAI's pi), with v_p(G_a) = a/(p-1) (Stickelberger), so the quadratic a = (p-1)/2 sits at 1/2;
#   and is Gamma_p(1/2)^2 = (-1)^((p+1)/2)? (3) archimedean, psi(x) = e^(2 pi i x/p): is g(Legendre)/sqrt(p) = 1 for
#   p = 1 mod 4 and i for p = 3 mod 4 (p <= 1000; the sign grh-compact's eq_one_of_orbits fixes), and |g(chi)|^2 = p for
#   every nontrivial chi mod p, p <= 60 (RH.ProofStitch.norm_gaussSum_sq, checked numerically)?
#   HYPOTHESIS: (1) yes at every p; (2) G_a + pi^a Gamma_p(a/(p-1)) = 0 to working precision at every (p, a),
#   v_p(G_a) = a/(p-1) exactly, Gamma_p(1/2)^2 = (-1)^((p+1)/2); (3) yes, residual below 1e-9.
#   REFUTES: (1) theta(1)^p != 1 or theta(1) = 1 (stops the p-adic stitch); (2) any (p, a) with a nonzero difference
#   beyond precision under both conventions omega^(-a) and omega^(a) (the one that fits is recorded); (3) any sign or
#   norm off.
#   NODES: (none)
#
# Dwork coefficients as in tag_pressure: theta(X) = sum lambda_k X^k, lambda_k = pi^k e_k/k!,
# e_0 = 1, e_(k+1) = e_k + k(k-1)...(k-p+2) e_(k-p+1) (e_j = 0 for j < 0), v_p(lambda_k) >= k (p-1)/p^2.
#
# Run: sage compute/sage/proof_stitch/proof_stitch.sage > compute/receipts/2026-12-14_proof_stitch/log.txt 2>&1

import time, subprocess, cmath, math

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out("proof_stitch  sage %s  commit %s" % (version(), COMMIT))
out()

M = 20  # p-adic working precision, in powers of p

def dwork_e(p, K):
    e = [ZZ(1)]
    for k in range(K):
        nxt = e[k]
        j = k - p + 1
        if j >= 0:
            nxt += prod(range(k - p + 2, k + 1)) * e[j]
        e.append(nxt)
    return e

out("(1)-(2) OpenAI's tag value theta(1) and the Gauss sums, in L = Q_p(pi), pi^(p-1) = -p, precision p^%d" % M)
out("valuations: v_pi (v_pi(pi) = 1); v_p = v_pi/(p-1); 'cap' = the precision cap of the difference's ring")
summary = []
for p in [3, 5, 7, 11, 13]:
    Kp = Qp(p, prec=M + 12)
    R = PolynomialRing(Kp, 'x'); x = R.gen()
    L = Kp.extension(x ^ (p - 1) + p, names='pi'); pi = L.gen()
    # terms needed: v_p(lambda_k) >= k (p-1)/p^2 >= M + 2
    Kterms = int(ceil((M + 4) * p ^ 2 / (p - 1))) + p
    e = dwork_e(p, Kterms)
    zeta = L(0)
    fact = ZZ(1)
    minslack = None
    for k in range(Kterms + 1):
        if k > 0:
            fact *= k
        lam = L(Kp(QQ(e[k]) / fact)) * pi ^ k
        zeta += lam
    tail_v = (QQ(Kterms + 1) * (p - 1) / p ^ 2)
    out()
    out("p = %d: terms k <= %d (tail v_p >= %s); L precision cap of 1: %s" % (p, Kterms, tail_v, L(1).precision_absolute()))
    d1 = zeta - 1
    out("  v_pi(zeta - 1) = %s   (zeta - 1)/pi mod pi = %s" % (d1.valuation(), (d1 / pi).residue() if d1.valuation() == 1 else "n/a"))
    zp = zeta ^ p - 1
    out("  v_pi(zeta^p - 1) = %s   (cap %s)" % (zp.valuation(), zp.precision_absolute()))
    zpow = [L(1)]
    for _ in range(p - 1):
        zpow.append(zpow[-1] * zeta)
    omega = {xx: Kp.teichmuller(xx) for xx in range(1, p)}
    rows = []
    for a in range(1, p - 1):
        Gm = sum(L(omega[xx] ^ (-a)) * zpow[xx] for xx in range(1, p))
        Gp = sum(L(omega[xx] ^ a) * zpow[xx] for xx in range(1, p))
        gam = L(Kp(QQ(a) / (p - 1)).gamma())
        target = -pi ^ a * gam
        dm, dp_ = Gm - target, Gp - target
        rows.append((a, Gm.valuation(), dm.valuation(), dm.precision_absolute(), dp_.valuation()))
        out("  a = %2d: v_pi(G_a) = %3s (v_p = %s, a/(p-1) = %s)  v_pi(G_a + pi^a Gamma_p) = %4s [cap %4s]   with omega^(+a): %4s"
            % (a, Gm.valuation(), QQ(Gm.valuation()) / (p - 1), QQ(a) / (p - 1), dm.valuation(), dm.precision_absolute(),
               dp_.valuation()))
    g12 = Kp(1 / 2).gamma() ^ 2
    sgn = (-1) ^ ((p + 1) // 2)
    out("  Gamma_p(1/2)^2 - (-1)^((p+1)/2) : v_p = %s [cap %s]   (-1)^((p+1)/2) = %d" % ((g12 - sgn).valuation(), (g12 - sgn).precision_absolute(), sgn))
    aq = (p - 1) // 2
    Gq = [r for r in rows if r[0] == aq][0]
    out("  quadratic a = %d: v_p(G) = %s" % (aq, QQ(Gq[1]) / (p - 1)))
    acc = floor((p - 1) * tail_v)  # a-priori accuracy of theta(1) in v_pi: the truncated tail has v_pi >= acc
    summary.append((p, d1.valuation(), zp.valuation(), acc,
                    all(r[1] == r[0] for r in rows), min(r[2] for r in rows), min(r[2] for r in rows) >= acc,
                    max([r[4] for r in rows if r[0] != aq], default=None)))
    out("  [%.1fs]" % (time.time() - T0))

out()
out("summary (p, v_pi(zeta-1), v_pi(zeta^p-1), accuracy of theta(1) in v_pi, all v_pi(G_a) = a, min v_pi of the GK differences,")
out("         min >= accuracy, max v_pi of the difference with omega^(+a) at the non-quadratic a):")
for s in summary:
    out("  %s" % (s,))
out()

out("(3) Archimedean: psi(x) = e^(2 pi i x/p)")
worst_sign = 0.0
bad = []
for p in prime_range(3, 1001):
    g = sum(kronecker_symbol(xx, p) * cmath.exp(2j * math.pi * xx / p) for xx in range(1, p))
    want = 1 if p % 4 == 1 else 1j
    r = abs(g / math.sqrt(p) - want)
    worst_sign = max(worst_sign, r)
    if r > 1e-9:
        bad.append(p)
out("  Legendre g/sqrt(p) vs 1 (p = 1 mod 4), i (p = 3 mod 4), 3 <= p <= 1000: %d primes, worst residual %.3e, off: %s"
    % (len(prime_range(3, 1001)), worst_sign, bad))
worst_norm = 0.0
count = 0
for p in prime_range(3, 61):
    gen = primitive_root(p)
    logt = {}
    y = 1
    for k in range(p - 1):
        logt[y] = k
        y = (y * gen) % p
    for j in range(1, p - 1):
        g = sum(cmath.exp(2j * math.pi * j * logt[xx] / (p - 1)) * cmath.exp(2j * math.pi * xx / p) for xx in range(1, p))
        worst_norm = max(worst_norm, abs(abs(g) ^ 2 - p) / p)
        count += 1
out("  |g(chi)|^2 = p, every nontrivial chi mod p, 3 <= p <= 60: %d characters, worst relative residual %.3e" % (count, worst_norm))
out()
out("total wall time %.1fs" % (time.time() - T0))
