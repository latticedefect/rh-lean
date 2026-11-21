# Quick test (Tom 2026-11-21: "okay so if we take the golden primes tto it go to 0.5 the hgiher you go"). Strict golden levels
# (the record's phi_spiral definition): primes p where T_2 on the Brandt module has the factor x^2 + x - 1 (a newform with
# a_2 = (-1 +- sqrt 5)/2). At each golden p = 3 mod 4, the share of the CM vector of discriminant -p left after the photon is
# cancelled (as in gross_points.sage), and 1 - lit/classes beside it; controls: the primes p = 3 mod 4 just above each.
import sys
load('intake/raw/plans_2026-11-21/light_167/scratch/gross_lib.sage')
R = PolynomialRing(QQ, 'x'); x = R.gen()
P = int(sys.argv[1]) if len(sys.argv) > 1 else 1600
golden = [p for p in prime_range(11, P) if (x**2 + x - 1).divides(BrandtModule(p).hecke_matrix(2).charpoly(x))]
print('strict golden primes <', P, ':', golden, flush=True)
print('kind p p%4 h(-p) classes lit share 1-lit/classes', flush=True)
done = set()
for g in golden:
    ctrl = next(q for q in prime_range(g + 1, g + 200) if q % 4 == 3 and q not in golden)
    for kind, p in (('golden', g), ('control', ctrl)):
        if p % 4 != 3 or p in done: continue
        done.add(p)
        h, n, lit, share = cm_share(p)
        print(kind, p, p % 4, h, n, lit, round(share, 4), round(1 - lit / n, 4), flush=True)
