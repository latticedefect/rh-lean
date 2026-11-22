# Quick test (scratch, not a receipt): the primes assigned on the icosian tower's levels, from the LMFDB (hmf_forms, hmf_hecke,
# hmf_fields for F = Q(sqrt5), label 2.2.5.1; queried 2026-11-22 through the LMFDB MCP; data copied below as returned).
# Tower page n is the icosian level (3)^n (norm 9^n). The compression prime is (3) (inert, norm 9); the probe primes are the rest.
# Per newform: birth level (its level), the Atkin-Lehner sign at (3), and at each probe prime q the angle
# theta_q = arccos(a_q / (2 sqrt N(q))) (real when |a_q| <= 2 sqrt N(q)); the photon there is at the touch (1/2) log N(q).
import math
primes = [("(2)", 4, "inert"), ("(sqrt5)", 5, "ramified"), ("(3)", 9, "inert: compression"), ("11a", 11, "split"),
          ("11b", 11, "split"), ("19a", 19, "split"), ("19b", 19, "split"), ("29a", 29, "split"), ("29b", 29, "split"),
          ("31a", 31, "split"), ("31b", 31, "split"), ("41a", 41, "split")]
# label: (level norm, AL sign at (3), CM, base change, Hecke polynomial roots, first 12 Hecke values with 'e' a root)
forms = {
 "81.1-a":  (81,  +1, "yes", "yes", [0.0], [-1, 0, 0, 0, 0, -4, -4, 0, 0, 8, 8, 0]),
 "729.1-a": (729, -1, "no",  "no",  [0.0], [-1, -3, 0, -6, 3, 5, -4, -6, -6, -10, -1, 6]),
 "729.1-b": (729, -1, "yes", "yes", [0.0], [-4, 0, 0, 0, 0, -7, -7, 0, 0, -4, -4, 0]),
 "729.1-c": (729, +1, "no",  "no",  [0.0], [-1, 3, 0, -3, 6, -4, 5, 6, 6, -1, -10, 3]),
 "729.1-d": (729, +1, "yes", "no",  [0.0], [2, 0, 0, 0, 0, 8, -1, 0, 0, 11, -7, 0]),
 "729.1-e": (729, +1, "no",  "no",  [0.0], [-1, 3, 0, 6, -3, 5, -4, 6, 6, -10, -1, -6]),
 "729.1-f": (729, +1, "yes", "no",  [0.0], [2, 0, 0, 0, 0, -1, 8, 0, 0, -7, 11, 0]),
 "729.1-g": (729, -1, "no",  "no",  [0.0], [-1, -3, 0, 3, -6, -4, 5, -6, -6, -1, -10, -3]),
 "729.1-h": (729, +1, "no",  "yes", [math.sqrt(18), -math.sqrt(18)], [2, "e", 0, "-e", "-e", -1, -1, "-e", "-e", 2, 2, "e"]),
 "729.1-i": (729, +1, "yes", "yes", [(1 + math.sqrt(45)) / 2, (1 - math.sqrt(45)) / 2],
             [ "e", 0, 0, 0, 0, "-2*e + 3", "-2*e + 3", 0, 0, "-2*e - 3", "-2*e - 3", 0]),
}
def val(x, e):
    return float(eval(x.replace("e", f"({e})"))) if isinstance(x, str) else float(x)
print("Counts against the tower (cusp eigenvalues per page, tower_fill.out: 0, 1, 13 at pages 1, 2, 3):")
new = {9: 0, 81: sum(len(f[4]) for k, f in forms.items() if f[0] == 81), 729: sum(len(f[4]) for k, f in forms.items() if f[0] == 729)}
print(f"  page 1, level (3), norm 9: newforms 0, old 0 -> 0")
print(f"  page 2, level (9), norm 81: new {new[81]}, old 0 -> {new[81]}")
print(f"  page 3, level (27), norm 729: new {new[729]}, old {new[81]} x 2 (divisors of (27)/(9)) -> {new[729] + 2 * new[81]}")
print()
hdr = "form (birth level) | AL at (3) | CM | " + " | ".join(f"{p[0]} N={p[1]}" for i, p in enumerate(primes) if i != 2)
print(hdr)
worst = 1.0
for k, (N, al, cm, bc, roots, a) in forms.items():
    for j, e in enumerate(roots):
        cells = []
        for i, p in enumerate(primes):
            if i == 2:
                assert val(a[i], e) == 0, (k, "a_(3) should be 0")
                continue
            ap = val(a[i], e); bound = 2 * math.sqrt(p[1])
            assert abs(ap) <= bound + 1e-12, (k, p)
            worst = max(worst if worst < 1 else 0, abs(ap) / bound) if False else worst
            cells.append(f"{math.degrees(math.acos(ap / bound)):6.1f}")
        tag = f"{k}{'' if len(roots) == 1 else ' [' + str(j + 1) + ']'} ({N})"
        print(f"{tag:<22}| {al:+d}       | {cm:<3} | " + " | ".join(cells))
print()
print("angles in degrees, theta_q = arccos(a_q / 2 sqrt N(q)); every |a_q| <= 2 sqrt N(q) (all real angles: matter below the touch)")
print("photon at each probe prime: the touch (1/2) log N(q):", ", ".join(f"{p[0]} {math.log(p[1]) / 2:.4f}" for i, p in enumerate(primes) if i != 2))
print("a_(3) = 0 for every form (the compression prime divides the level to order >= 2); its datum is the AL sign")
