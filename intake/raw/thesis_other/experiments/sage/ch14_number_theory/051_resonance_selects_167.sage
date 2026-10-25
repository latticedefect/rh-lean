#!/usr/bin/env sage
# =============================================================================
# 051: THE RESONANCE EQUATION — is 167 the lattice's resonance frequency?
#
# Tom's axiom (2026-06-10): "we have G2 in closed polynomial form and I think
# you can get 167 — it's just the resonance frequency of the lattice."
# THE RESONANCE CONDITION, in the framework's own measured vocabulary: the
# supersingular cavity's coherent echo count equals the E8 shell moment,
#     NB6(p) = 144 = Z_A^2 = M4(E8)
# (the Bannai-Sloane 7-design 4-moment of the E8 minimal shell — the number
# verified independently from E8 geometry in ch05 script 05; the why-167
# A/B test measured NB6(167) = 144 vs NB6(163) = 117). This receipt turns
# the selector into a SCAN: compute NB6(p) for every prime p < PMAX from the
# actual Brandt matrices (Bass-Hashimoto closed form, the receipt-suite
# convention p6 = B^6 - 10B^4 + 24B^2 - 8I at q = 2) and ask:
#   (a) for which p does NB6(p) = 144?  (the resonance roots)
#   (b) among those, which carry the golden split (T^2+T-1 | charpoly) —
#       the orbit-a lock — and the genus-14 = dim G2 wild-factor lock?
#   (c) is 167 the unique full lock? where do near-misses land?
# Also recorded per prime: dim H(p), Tr B, the charpoly factor structure.
# TIER: exact integer computation (BrandtModule, QQ arithmetic); the
# "resonance frequency" reading is the identification; uniqueness claims are
# scoped to p < PMAX (stated, not extrapolated).
# =============================================================================
import json, os
OUT = os.path.join(os.path.dirname(__file__), "_out")
PMAX = 1500

R = PolynomialRing(QQ, 'T'); T = R.gen()
GOLD = T^2 + T - 1

rows = []
hits144 = []
golden = []
for p in prime_range(3, PMAX):
    B = BrandtModule(p)
    M = B.hecke_matrix(2)
    dim = M.nrows()
    M2 = M*M; M4 = M2*M2; M6 = M4*M2
    s2 = M2.trace(); s4 = M4.trace(); s6 = M6.trace()
    nb6 = s6 - 10*s4 + 24*s2 - 8*dim
    cp = M.charpoly(var='T')
    facs = cp.factor()
    has_gold = any(f[0] == GOLD for f in facs)
    # the wild factor: largest-degree non-(T-3), non-golden factor
    wild_degs = sorted([f[0].degree() for f in facs
                        if f[0] != GOLD and f[0] != (T - 3)], reverse=True)
    wd = wild_degs[0] if wild_degs else 0
    rows.append((int(p), int(dim), int(nb6), bool(has_gold), int(wd)))
    if nb6 == 144:
        hits144.append(int(p))
    if has_gold:
        golden.append(int(p))

print("051: THE RESONANCE SCAN — NB6(p) vs the E8 shell moment 144, p < %d" % PMAX)
print("primes scanned: %d\n" % len(rows))

print("(a) RESONANCE ROOTS: NB6(p) = 144 at p =", hits144)
print("(b) GOLDEN-SPLIT primes (T^2+T-1 | charpoly):", golden)
full = [p for p in hits144 if p in golden]
print("(c) FULL LOCK (resonance AND golden):", full)

# near-miss table around the target
print("\nNB6 landscape (|NB6 - 144| <= 30):")
print("   p    | dim | NB6  | golden | wild-deg")
for (p, d, nb, g, wd) in rows:
    if abs(nb - 144) <= 30:
        mark = "  <== 167" if p == 167 else ""
        print(" %5d | %3d | %4d |   %s    |  %2d%s"
              % (p, d, nb, "Y" if g else "n", wd, mark))

# the NB6 growth picture: where does the cavity CROSS the lattice moment?
print("\ncrossing window (the cavity count passing the shell moment):")
prev = None
for (p, d, nb, g, wd) in rows:
    if prev is not None and (prev[2] - 144) * (nb - 144) < 0:
        print("   NB6 crosses 144 between p = %d (NB6=%d) and p = %d (NB6=%d)"
              % (prev[0], prev[2], p, nb))
    prev = (p, d, nb, g, wd)

json.dump({"rows": rows, "hits144": hits144, "full_lock": full},
          open(os.path.join(OUT, "051_resonance_selects_167.json"), "w"))
print("\n[JSON -> _out/051_resonance_selects_167.json]")
print("""
READING: if 167 is the unique full lock in range, "the vacuum prime is the
resonance frequency of the lattice" is a computation — the prime at which
the supersingular cavity's coherent 6-echo count rings at the E8 shell's
own 4-moment, with the golden (orbit-a) split as the phase condition. The
G2 face (genus 14 = dim G2 wild structure) is read off the same scan's
wild-degree column.""")
