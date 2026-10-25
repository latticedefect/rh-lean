"""
prime_ratios_pi_extended.sage — 2026-09-07. Extends fresh_derivation/50_hy_bridge/36, 37 (best found there: 833719/265381, 11.06 digits).
 (1) convergents of pi to depth 3000 (3500-digit pi): every p_n/q_n with p_n and q_n both (pseudo)prime; expected count
     sum_n 1/(ln p_n ln q_n) reported beside the observed count;
 (2) semiconvergents (p_{n-1} + j p_n)/(q_{n-1} + j q_n), 1 <= j < a_{n+1}, to depth 400, both prime;
 (3) brute force over primes q < 2*10^7: p = round(pi q), p prime; score = -log10|p/q - pi|, Legendre score |p/q - pi| q^2;
     top pairs by precision and the best "precision minus 2 log10 q" (convergent-quality).
Outputs: _out/prime_ratios_pi_extended.txt / .json
"""
import json, os, math
os.makedirs('_out', exist_ok=True)
out = open('_out/prime_ratios_pi_extended.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
R = RealField(3500*3.33); PI = R.pi()
cf = continued_fraction(PI)
depth = 3000
P('== (1) convergents of pi to depth', depth)
found = []; expected = 0.0
for n in range(1, depth+1):
    c = cf.convergent(n); p, q = c.numerator(), c.denominator()
    expected += 1.0/(math.log(p)*math.log(q))
    if is_pseudoprime(p) and is_pseudoprime(q):
        prec = -log(abs(R(p)/R(q) - PI), 10)
        found.append((n, str(p), str(q), float(prec)))
        P(f'   convergent #{n}: p ({len(str(p))} digits), q ({len(str(q))} digits) both prime; precision {float(prec):.2f} digits')
P(f'   observed prime/prime convergents: {len(found)}; expected (sum 1/(ln p ln q)): {expected:.2f}')
J['convergents'] = found; J['expected'] = expected
P('== (2) semiconvergents to depth 400, both prime')
semi = []
terms = [cf.quotient(i) for i in range(402)]
for n in range(1, 400):
    cn, cm = cf.convergent(n), cf.convergent(n-1)
    a_next = terms[n+1]
    for j in range(1, a_next):
        p = cm.numerator() + j*cn.numerator(); q = cm.denominator() + j*cn.denominator()
        if is_pseudoprime(p) and is_pseudoprime(q):
            prec = float(-log(abs(R(p)/R(q) - PI), 10))
            semi.append((n, j, str(p), str(q), prec))
            if len(str(q)) <= 40: P(f'   semiconvergent #{n}.{j}: p = {p}, q = {q}, precision {prec:.2f} digits')
            else: P(f'   semiconvergent #{n}.{j}: p ({len(str(p))} digits), q ({len(str(q))} digits), precision {prec:.2f} digits')
P(f'   total prime/prime semiconvergents to depth 400: {len(semi)}')
J['semiconvergents'] = semi
P('== (3) brute force: primes q < 2e7, p = round(pi q) prime')
Rd = RealField(100); PId = Rd.pi()
best_prec = []; best_leg = []
cnt = 0
for q in prime_range(3, 2*10**7):
    p = (PId*q).round()
    if not is_pseudoprime(p): continue
    cnt += 1
    err = abs(Rd(p)/q - PId); prec = float(-log(err, 10)); leg = float(err*q*q)
    best_prec.append((prec, int(p), int(q))); best_leg.append((leg, int(p), int(q)))
    if len(best_prec) > 4000:
        best_prec.sort(reverse=True); best_prec = best_prec[:20]; best_leg.sort(); best_leg = best_leg[:20]
best_prec.sort(reverse=True); best_leg.sort()
P(f'   prime/prime pairs with p = round(pi q), q < 2e7: {cnt}')
P('   top 10 by precision (digits):')
for prec, p, q in best_prec[:10]: P(f'      {p}/{q}  precision {prec:.2f}  Legendre |p/q-pi| q^2 = {float(abs(Rd(p)/q-PId)*q*q):.4f}')
P('   top 10 by Legendre score (convergent-quality when < 1):')
for leg, p, q in best_leg[:10]: P(f'      {p}/{q}  Legendre {leg:.5f}  precision {float(-log(abs(Rd(p)/q-PId),10)):.2f}')
J['brute_top_precision'] = best_prec[:10]; J['brute_top_legendre'] = best_leg[:10]; J['brute_count'] = cnt
json.dump(J, open('_out/prime_ratios_pi_extended.json', 'w'), indent=1, default=lambda o: float(o)); out.close()
