"""
82 — Condition 1 of §5.5 and the vanishing of the Selberg elliptic term are the
same Legendre-symbol condition.

Deuring: the CM curve of discriminant -D is supersingular mod p  iff  (-D/p) != 1.
Elliptic points: for N squarefree, nu_2(Gamma_0(N)) = prod_{p|N} (1 + (-1/p)) and
nu_3(Gamma_0(N)) = prod_{p|N} (1 + (-3/p)).

Both are governed by the splitting of the same CM field at p. This checks the
equivalence level by level, in both directions, rather than asserting it.

2026-09-04.
"""
import json

LEVELS = [23, 67, 101, 107, 163, 167, 173, 181, 197, 227, 263, 349]
out, rows = [], []
def P(s):
    print(s); out.append(str(s))

P("=== Deuring vs elliptic points: the same Legendre symbol ===")
P("")
P("%6s %10s %10s %8s %8s %10s %10s %6s" % (
    "p", "(-1/p)", "(-3/p)", "nu_2", "nu_3", "1728 ss?", "j=0 ss?", "agree"))

for p in LEVELS:
    p = Integer(p)
    l1 = kronecker_symbol(-1, p)
    l3 = kronecker_symbol(-3, p)
    G  = Gamma0(p)
    nu2, nu3 = G.nu2(), G.nu3()

    # Deuring, computed independently: reduce j=1728 and j=0 mod p and ask
    # supersingular, via the supersingular j-invariant list at p.
    F  = GF(p)
    ss = set(EllipticCurve(j=F(0)).is_supersingular() and [F(0)] or [])
    ss_1728 = EllipticCurve(GF(p), j=F(1728)).is_supersingular() if p not in (2,3) else None
    ss_0    = EllipticCurve(GF(p), j=F(0)).is_supersingular()    if p not in (2,3) else None

    # the equivalence, both directions
    ok2 = (nu2 == 0) == bool(ss_1728)
    ok3 = (nu3 == 0) == bool(ss_0)
    P("%6d %10d %10d %8d %8d %10s %10s %6s" % (
        p, l1, l3, nu2, nu3, ss_1728, ss_0, "yes" if (ok2 and ok3) else "NO"))
    rows.append(dict(p=int(p), leg_m1=int(l1), leg_m3=int(l3), nu2=int(nu2),
                     nu3=int(nu3), ss_1728=bool(ss_1728), ss_0=bool(ss_0),
                     agree=bool(ok2 and ok3), p_mod_12=int(p % 12)))

P("")
allok = all(r["agree"] for r in rows)
P("  equivalence holds at every level tested : %s   (%d levels)" % (allok, len(rows)))
P("")
P("  nu_2 = 0  <=>  (-1/p) = -1  <=>  j = 1728 supersingular mod p")
P("  nu_3 = 0  <=>  (-3/p) = -1  <=>  j = 0    supersingular mod p")
P("")
P("  Both sides are one statement: the CM field (Q(i), Q(sqrt-3)) is NONSPLIT at p.")
P("  Nonsplit => the CM curve's extra automorphisms do not lift to char 0 locally")
P("            => the curve is supersingular  (Deuring)")
P("  Nonsplit => Gamma_0(p) acquires no elliptic point of that order")
P("            => the Selberg elliptic term is absent.")
P("")
P("  So Condition 1 of thesis section 5.5 (both special curves supersingular)")
P("  and 'the billiard's two orbifold corners contribute nothing at level p'")
P("  are THE SAME CONDITION, not two.")
P("")
P("=== the genus-14 primes ===")
g14 = [r for r in rows if Gamma0(r["p"]).genus() == 14]
for r in g14:
    P("  p = %3d   p mod 12 = %2d   nu_2 = %d  nu_3 = %d   elliptic term %s"
      % (r["p"], r["p_mod_12"], r["nu2"], r["nu3"],
         "VANISHES" if (r["nu2"]==0 and r["nu3"]==0) else "present"))
P("")
P("  This separation is Condition 1 restated, NOT a new condition: the mod-12")
P("  column already appears in the Condition 6 table of section 5.5.")
P("  What is new is the second reading of Condition 1, on the spectral side.")

import os
os.makedirs("_out", exist_ok=True)
open("_out/82_deuring_equals_elliptic_count.txt", "w").write("\n".join(out) + "\n")
json.dump({"rows": rows, "equivalence_holds": bool(allok),
           "genus_14": [r["p"] for r in g14]},
          open("_out/82_deuring_equals_elliptic_count.json", "w"), indent=2)
print("\nwrote _out/82_deuring_equals_elliptic_count.{txt,json}")
