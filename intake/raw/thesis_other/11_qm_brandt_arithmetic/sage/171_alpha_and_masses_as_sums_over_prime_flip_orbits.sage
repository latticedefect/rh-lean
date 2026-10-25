# 171_alpha_and_masses_as_sums_over_prime_flip_orbits.sage (2026-09-07)
# Resolvent Tr[B(xI-B)^-1] = sum_k tr(B^k)/x^k = sum_d d pi_d/(x^d - 1), pi_d = prime directed flip-orbit counts (receipt 170).
# Evaluated at x = alpha^-1 (level 167) and at the muon/tau roots (levels 263, 349); per-orbit-length contributions.
# output: _out/171_*.txt / .json
import json, os
RF = RealField(200); lines = []; out = {}
def P(s=""):
    print(s); lines.append(str(s))
def pi_counts(B, N):
    tr = [0] + [(B**k).trace() for k in range(1, N+1)]
    return {d: sum(moebius(d//e) * tr[e] for e in divisors(d)) / d for d in range(1, N+1)}, tr
phi = (1 + RF(5).sqrt())/2
targets = {167: ("alpha^-1", RF("137.03599908399999785001934596268")),
           263: ("muon x", phi**RF("11.07952565046654")), 349: ("tau x", phi**RF("16.94470160162334"))}
N = 40
for p, (name, x) in targets.items():
    B = matrix(ZZ, BrandtModule(p).hecke_matrix(2)); H = B.nrows()
    pi, tr = pi_counts(B, N)
    resolvent = (B.change_ring(RF) * (x*identity_matrix(RF, H) - B.change_ring(RF)).inverse()).trace()
    terms = [RF(d*pi[d])/(x**d - 1) for d in range(1, N+1)]
    partial = sum(terms)
    P("level %d  %s = %.15f  H = %d" % (p, name, x, H))
    P("  pi_d (d=1..8): %s" % [int(pi[d]) for d in range(1, 9)])
    P("  Tr[B(xI-B)^-1] = %.20f   sum_{d<=%d} d pi_d/(x^d-1) = %.20f   |diff| = %.2e" % (resolvent, N, partial, abs(resolvent - partial)))
    for d in range(1, 6):
        P("    d = %d: %d orbits, contribution %.12e (%.4f%% of the sum)" % (d, int(pi[d]), terms[d-1], 100*terms[d-1]/partial))
    out[str(p)] = {"x": float(x), "resolvent": float(resolvent), "pi": [int(pi[d]) for d in range(1, 13)], "terms": [float(t) for t in terms[:8]]}
    if p == 167:
        P("  137 + delta + resolvent check: 137 + 0.004133099319359346 + %.15f = %.15f" % (resolvent, 137 + RF("0.004133099319359346") + resolvent))
        # backbone as a hop count: N_{B_6} = Tr p_6(B), p_k = B p_{k-1} - 2 p_{k-2}
        I = identity_matrix(ZZ, H); pk = [I, B]
        for k in range(2, 7): pk.append(B*pk[-1] - 2*pk[-2])
        P("  non-backtracking walk counts Tr p_k(B), k=1..6: %s ; 137 = Tr p_6(B) - 7 = %d" % ([pk[k].trace() for k in range(1, 7)], pk[6].trace() - 7))
    else:
        c = {263: QQ(3)/13, 349: QQ(33)/46}[p]; b = {263: QQ(144)/13, 349: QQ(305)/18}[p]
        digits = {263: [0,-1,-22,35,9,-85,-53,116], 349: [0,-21,-34,-49,89,-103,-116,86]}[p]
        delta = sum(QQ(digits[k])/240**(k+1) for k in range(8))
        n = x.log()/phi.log()
        P("  n* - b - delta = %.15e ;  c * sum_d d pi_d/(x^d-1) = %.15e ; |diff| = %.2e" % (n - RF(b) - RF(delta), RF(c)*partial, abs(n - RF(b) - RF(delta) - RF(c)*partial)))
os.makedirs("_out", exist_ok=True)
open("_out/171_alpha_and_masses_as_sums_over_prime_flip_orbits.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/171_alpha_and_masses_as_sums_over_prime_flip_orbits.json", "w"), indent=1)
