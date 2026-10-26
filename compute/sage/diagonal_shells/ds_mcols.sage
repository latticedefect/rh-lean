# ds_mcols.sage p : columns m <= MM (values of disc -108 forms) for j in {1, 7, 13, 19, 25} (j coprime to 6), exact. Which columns vanish?
# Tests the frozen Hecke reading (m = 169, 361 zero; 961 nonzero) and maps the 2-adic / 3-adic column zeros beyond 100. Also the row j = 27 for m <= MM.
import sys, json, math
sys.stdout.reconfigure(line_buffering=True)
load("ds_lib.sage")
p = int(sys.argv[1]); MM = int(sys.argv[2])
P = pairsums_jm(p, 27, MM)
c = lambda j, m: sum((z3 ** ((ab[1] - ab[0]) % 3) * P[ab].get((j, m), Kc(0)) for ab in P), Kc(0))
ph = lambda j, m: sum((P[ab].get((j, m), Kc(0)) for ab in P), Kc(0))
forms = [(1, 0, 27), (4, 2, 7), (4, -2, 7)]
R = int(math.isqrt(4 * MM)) + 2
vals = sorted(set(a*x*x + b*x*y + cc*y*y for (a, b, cc) in forms for x in range(-R, R + 1) for y in range(-R, R + 1)) - {0})
vals = [v for v in vals if v <= MM]
JS = [1, 7, 13, 19, 25]
blind = [m for m in vals if all(c(j, m) == 0 for j in JS)]
partial = [m for m in vals if any(c(j, m) == 0 for j in JS) and not all(c(j, m) == 0 for j in JS)]
print("p=%d: values m <= %d: %d; columns zero for all j in %s: %s" % (p, MM, len(vals), JS, blind))
print("columns zero for some but not all of those j:", partial)
def split_noncube(l): return l % 3 == 1 and all(pow(x, 3, l) != 2 % l for x in range(l))
def hecke_pred(m):
    for l, e in factor(m):
        if l in (2, 3): continue
        if split_noncube(l) and e % 3 == 2: return True
    return False
pred_odd = [m for m in vals if gcd(m, 6) == 1 and hecke_pred(m)]
blind_odd = [m for m in blind if gcd(m, 6) == 1]
print("coprime to 6: blind = %s ; Hecke prediction (some split l with 2 not a cube mod l has v_l(m) = 2 mod 3) = %s ; equal: %s" % (blind_odd, pred_odd, blind_odd == pred_odd))
for m in (169, 361, 961):
    print("  m = %d: c_{j,m} for j in %s: %s" % (m, JS, ["0" if c(j, m) == 0 else "nz" for j in JS]))
print("2-adic / 3-adic part of blind columns: ", [(m, valuation(m, 2), valuation(m, 3)) for m in blind if gcd(m, 6) > 1])
print("non-blind columns with v2 or v3 > 0 (v2, v3):", sorted(set((valuation(m, 2), valuation(m, 3)) for m in vals if gcd(m, 6) > 1 and m not in blind)))
print("blind columns (v2, v3, coprime part blind?):", sorted(set((valuation(m, 2), valuation(m, 3), hecke_pred(m)) for m in blind if gcd(m, 6) > 1)))
row27 = [m for m in vals if c(27, m) != 0]; row27ph = [m for m in vals if ph(27, m) != 0]
print("row j = 27: eta-row nonzero at m in", row27, "; photon-row (all weights 1) nonzero at m in", row27ph[:40])
json.dump(dict(p=int(p), MM=int(MM), blind=[int(m) for m in blind], partial=[int(m) for m in partial], blind_coprime6=[int(m) for m in blind_odd], hecke_pred=[int(m) for m in pred_odd],
               row27_eta_nonzero=[int(m) for m in row27], row27_photon_nonzero=[int(m) for m in row27ph]), open("mcols_%d.json" % p, "w"))
