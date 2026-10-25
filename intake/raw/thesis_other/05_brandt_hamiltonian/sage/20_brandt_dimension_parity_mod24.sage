# =============================================================================
# 20_brandt_dimension_parity_mod24.sage
# Parity of the Brandt module dimension H(p), and its residue class mod 24.
#
#   H(p) = dim BrandtModule(p) = # supersingular j-invariants in char p
#   g(p) = genus of X_0(p)
# Checks H(p) = g(p) + 1 on an explicit range (BrandtModule vs Gamma0 genus),
# then uses g(p)+1 over a large range.
#
# Columns recorded per prime: H, g, H parity, p mod 12, p mod 24, and
#   leftover(d=H) = (H-1) - 2*floor((H-1)/2)
# which is the Myers-Perry leftover-axis count at spacetime dimension d = H
# (0 for odd H, 1 for even H; mow2014 p.387 rotation-plane count).
#
# Reports: which residues mod 24 carry odd H (measured, not assumed);
# the base rate of odd H over all primes in range; and the class of the
# framework primes 167, 197, 263, 349 read off the same table.
#
# Raw -> _out/20_brandt_dimension_parity_mod24.json
# DATE: 2026-08-29
# =============================================================================

from sage.all import *
from collections import defaultdict
import json, os

raw = {}

# --- cross-check H(p) = g(p) + 1 --------------------------------------------
print("="*78)
print("(A) H(p) = dim BrandtModule(p)  vs  genus(X_0(p)) + 1")
print("="*78)
print("%6s %6s %6s %8s %6s" % ("p", "H_BM", "g", "g+1", "equal"))
xchk = []
for p in prime_range(5, 260):
    H = BrandtModule(p).dimension()
    g = Gamma0(p).genus()
    ok = (H == g + 1)
    xchk.append(dict(p=int(p), H=int(H), g=int(g), equal=bool(ok)))
    if p in (5, 11, 23, 47, 167, 197, 251) or not ok:
        print("%6d %6d %6d %8d %6s" % (p, H, g, g+1, ok))
allok = all(r["equal"] for r in xchk)
print(f"H(p) == g(p)+1 for all {len(xchk)} primes 5..257: {allok}")
raw["A_cross_check"] = dict(all_equal=bool(allok), n_primes=len(xchk), rows=xchk)
assert allok, "H = g+1 failed; do not proceed on genus shortcut"

# --- parity over a large range ----------------------------------------------
PMAX = 20000
rows = []
for p in prime_range(5, PMAX):
    g = Gamma0(p).genus()
    H = g + 1
    left = (H-1) - 2*((H-1)//2)
    rows.append(dict(p=int(p), H=int(H), g=int(g),
                     H_odd=bool(H % 2 == 1),
                     p_mod_12=int(p % 12), p_mod_24=int(p % 24),
                     leftover_at_d_eq_H=int(left)))

odd_by_24 = defaultdict(lambda: [0, 0])      # residue -> [odd count, total]
for r in rows:
    slot = odd_by_24[r["p_mod_24"]]
    slot[1] += 1
    if r["H_odd"]:
        slot[0] += 1

print()
print("="*78)
print("(B) PARITY OF H(p) BY RESIDUE CLASS MOD 24   (primes 5..%d)" % PMAX)
print("="*78)
print("%9s %8s %8s %10s %12s" % ("p mod 24", "odd H", "total", "fraction", "verdict"))
verdict = {}
for res in sorted(odd_by_24):
    o, t = odd_by_24[res]
    frac = QQ(o)/QQ(t) if t else 0
    v = "ALL odd" if o == t else ("ALL even" if o == 0 else "mixed")
    verdict[res] = v
    print("%9d %8d %8d %10s %12s" % (res, o, t, str(frac), v))

odd_classes  = sorted(r for r, v in verdict.items() if v == "ALL odd")
even_classes = sorted(r for r, v in verdict.items() if v == "ALL even")
mixed        = sorted(r for r, v in verdict.items() if v == "mixed")
print()
print("  residues with H(p) ALWAYS odd :", odd_classes)
print("  residues with H(p) ALWAYS even:", even_classes)
print("  mixed residues                :", mixed)

n_odd = sum(1 for r in rows if r["H_odd"])
print(f"\n  base rate: {n_odd}/{len(rows)} = {float(n_odd)/len(rows):.4f} of primes have odd H(p)")
raw["B_parity_mod24"] = dict(
    pmax=PMAX, n_primes=len(rows), n_odd=int(n_odd),
    by_residue={int(k): dict(odd=int(v[0]), total=int(v[1]), verdict=verdict[k])
                for k, v in odd_by_24.items()},
    odd_classes=[int(x) for x in odd_classes],
    even_classes=[int(x) for x in even_classes],
    mixed_classes=[int(x) for x in mixed])

# --- the framework primes, read off the same table ---------------------------
print()
print("="*78)
print("(C) FRAMEWORK PRIMES")
print("="*78)
print("%6s %6s %6s %8s %10s %10s %10s" %
      ("p", "H", "g", "H odd", "p mod 12", "p mod 24", "leftover"))
fw = {}
for p in [167, 197, 263, 349]:
    g = Gamma0(p).genus(); H = g + 1
    left = (H-1) - 2*((H-1)//2)
    print("%6d %6d %6d %8s %10d %10d %10d" %
          (p, H, g, bool(H % 2 == 1), p % 12, p % 24, left))
    fw[int(p)] = dict(H=int(H), g=int(g), H_odd=bool(H % 2 == 1),
                      p_mod_12=int(p % 12), p_mod_24=int(p % 24),
                      leftover_at_d_eq_H=int(left))
inodd = [p for p in fw if fw[p]["H_odd"]]
print(f"\n  framework primes with odd H: {sorted(inodd)}  ({len(inodd)}/4)")
print(f"  their residues mod 24: {sorted(fw[p]['p_mod_24'] for p in fw)}")
print(f"  all inside the ALL-odd residue set {odd_classes}: "
      f"{all(fw[p]['p_mod_24'] in odd_classes for p in fw)}")
if len(rows):
    br = float(n_odd)/len(rows)
    print(f"  probability of 4/4 at the measured base rate {br:.4f}: {br**4:.5f}")
raw["C_framework_primes"] = fw

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "20_brandt_dimension_parity_mod24.json"), "w") as f:
    json.dump(raw, f, indent=2, default=str)
print("\nsaved -> _out/20_brandt_dimension_parity_mod24.json")
