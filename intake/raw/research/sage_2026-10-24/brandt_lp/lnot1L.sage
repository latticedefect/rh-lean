# The "L, not 1/L" factor, exactly. On the window the operator Moebius inverse paired with P_eta has local factor
#   N_q = 1 - a X + q X^2   (weight-2 Hecke polynomial, unnormalized: mu_T(q^2) = q)
# whereas 1/L(eta) has D_q = 1 - a X + chi(q) X^2, X = q^{-s}, |a| <= 2, |chi| = 1.  G_q = N_q / D_q (the task's factor).
# Absolute convergence of sum_q (coefficient of a^i q^j chi^k X^n) needs Re s > (j+1)/n.  We expand G, G*(1 - qX^2)
# (= G / zeta-factor of zeta(2s-1)), and E = G/(1 + qX^2) (= G * zeta(4s-2)/zeta(2s-1) locally) and report the threshold.
import json, time
t0 = time.time()
R.<a, q, chi> = QQ[]
S.<X> = PowerSeriesRing(R, default_prec=16)
N = 1 - a*X + q*X^2
D = 1 - a*X + chi*X^2
G = N/D
out = {}
for name, F in [('G = N/D', G), ('G*(1-qX^2)  [zeta(2s-1) removed]', G*(1 - q*X^2)), ('E = G/(1+qX^2)  [zeta(2s-1)/zeta(4s-2) removed]', G/(1 + q*X^2))]:
    F = F.truncate(15)
    worst = (QQ(0), None)
    for n in range(1, 15):
        c = F[n]
        if c == 0: continue
        for mon in c.monomials():
            j = mon.degree(q)
            th = QQ(j + 1)/n
            if th > worst[0]: worst = (th, '%s * X^%d' % (mon, n))
    lead = [(n, str(F[n])) for n in range(1, 6)]
    out[name] = {'threshold': str(worst[0]), 'worst_term': worst[1], 'first_coefficients': lead}
    print('%-50s abs. convergence for Re s > %s  (worst term %s)' % (name, worst[0], worst[1]))
    for n, c in lead: print('     X^%d: %s' % (n, c))
# the exact identity prod_q (1 + q^{1-2s}) = zeta(2s-1)/zeta(4s-2): local check
T.<Y> = PowerSeriesRing(QQ, default_prec=10)
qq = 7
lhs = 1 + qq*Y^2                              # Y = q^{-s}
rhs = (1 - qq^2*Y^4)/(1 - qq*Y^2)             # (1 - q^{2-4s}) / (1 - q^{1-2s})
print('local identity 1 + q^{1-2s} = (1-q^{2-4s})/(1-q^{1-2s}) at q=7:', lhs == rhs.truncate(10))
# numerics for D = -108 (eta = cubic character of Q(cbrt 2)): a(q) = 0, chi = -1 for q = 2 mod 3; a = 2 or -1, chi = +1
# for q = 1 mod 3 (2 a cube mod q or not). Tail sum_{Q0 < q <= Q1} |log E_q(sigma)| for sigma around 2/3.
def aq(p):
    if p % 3 == 2: return 0, -1
    if p % 3 == 0: return 0, 0
    return (2 if power_mod(2, (p - 1)//3, p) == 1 else -1), 1
num = {}
for sigma in [RDF(0.80), RDF(0.70), RDF(0.68), RDF(2/3), RDF(0.65), RDF(0.60)]:
    row = []
    for (Q0, Q1) in [(10**3, 10**4), (10**4, 10**5), (10**5, 10**6)]:
        tot = RDF(0)
        for p in prime_range(Q0, Q1):
            A, C = aq(p); x = RDF(p)^(-sigma)
            Gq = (1 - A*x + p*x^2)/(1 - A*x + C*x^2); Eq = Gq/(1 + p*x^2)
            tot += abs(log(abs(Eq)))
        row.append(float(tot))
    num[str(sigma)] = row
    print('sigma=%.4f  sum |log E_q| over q in (1e3,1e4], (1e4,1e5], (1e5,1e6]: %s' % (sigma, ', '.join('%.3e' % t for t in row)))
json.dump({'algebra': out, 'tails_E': num}, open('lnot1L.json', 'w'), indent=1)
print('runtime %.1fs' % (time.time() - t0))
