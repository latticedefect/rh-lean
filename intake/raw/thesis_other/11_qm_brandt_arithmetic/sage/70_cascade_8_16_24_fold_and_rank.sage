r"""
70_cascade_8_16_24_fold_and_rank.sage

Testing the 24 -> 16 -> 8 cascade with 16 as the transition rung, and the
golden fold as the map that halves the real dimension.

  1. the three rungs: how many even unimodular lattices, roots, kissing numbers.
     Is 16 distinguished?
  2. the theta series as modular forms of weight d/2: where does a CUSP form
     first appear? (matter vs vacuum along the cascade)
  3. the golden fold as a Z[phi]-structure: an even unimodular lattice in
     dimension 8k is a Z[phi]-module of rank 4k. Test the arithmetic 4, 8, 12
     against the equal-spin Myers-Perry axis counts at d = 8k.
  4. the Elser-Sloane fold at rung 8, recomputed: shells and their ratio.
  5. the complexification reading: 16 real = 8 complex.

2026-09-04.
"""

import json
out = {}
R = RealField(120)

# ------------------------------------------------ 1. the three rungs
print("=== 1. even unimodular lattices in dimension 8k ===")
print("%6s %28s %10s %14s" % ("d", "even unimodular lattices", "roots", "kissing no."))
rungs = [(8, "E_8 (unique; Mordell)", 240, 240),
         (16, "E_8+E_8 and D_16^+ (Witt): TWO", 480, 4320),
         (24, "the 24 Niemeier lattices; Leech is the unique ROOTLESS one", 0, 196560)]
for d, desc, rts, kiss in rungs:
    print("%6d %28s %10s %14s" % (d, desc.split('(')[0].strip()[:28], rts, kiss))
print()
print("  d = 8  : exactly ONE lattice")
print("  d = 16 : exactly TWO  <- the only rung with a bifurcation; the heterotic pair")
print("  d = 24 : twenty-four, and exactly one of them (Leech) has NO roots")
print("  -> 16 is distinguished as the unique rung with more than one and fewer than many.")
out['rungs'] = [{'d': int(d), 'roots': int(r), 'kissing': int(k)} for d, _, r, k in rungs]

# ---------------------------------------- 2. theta series and cusp forms
print()
print("=== 2. theta series: modular forms of weight d/2 for SL_2(Z) ===")
print("%6s %8s %12s %12s %s" % ("d", "weight", "dim M_k", "dim S_k", "reading"))
th = []
for d in [8, 16, 24, 32, 40]:
    k = d // 2
    dM = ModularForms(1, k).dimension()
    dS = CuspForms(1, k).dimension()
    note = "pure vacuum" if dS == 0 else ("first cusp form (Delta)" if d == 24 else "cuspidal")
    print("%6d %8d %12d %12d %s" % (d, k, dM, dS, note))
    th.append({'d': int(d), 'weight': int(k), 'dim_M': int(dM), 'dim_S': int(dS)})
print()
print("  the theta series of an even unimodular lattice in dim d is a modular form")
print("  of weight d/2 for the FULL modular group. So the lattice is determined by")
print("  its theta up to the cuspidal ambiguity, and:")
print("     d = 8, 16 : dim S = 0  -> theta is FORCED (E_4 and E_4^2 = E_8)")
print("     d = 24    : dim S = 1  -> a one-parameter cuspidal freedom, spanned by Delta")
print("  -> matter (the cuspidal part) first exists at d = 24. 8 and 16 are pure vacuum.")
out['theta'] = th

# --------------------------- 3. the golden fold as a Z[phi]-rank halving
print()
print("=== 3. the fold: real dimension 8k, Z[phi]-rank 4k ===")
print("%6s %10s %14s %16s %16s" % ("d = 8k", "k", "Z[phi]-rank", "MP spins", "MP axes"))
rk = []
for k in [1, 2, 3]:
    d = 8 * k
    zrank = d // 2
    spins = (d - 1) // 2
    axes = spins + 1
    print("%6d %10d %14d %16d %16d" % (d, k, zrank, spins, axes))
    rk.append({'d': int(d), 'k': int(k), 'z_phi_rank': int(zrank),
               'mp_spins': int(spins), 'mp_axes': int(axes),
               'rank_equals_axes': bool(zrank == axes)})
print()
print("  Z[phi]-rank == Myers-Perry equal-spin axis count at every rung :",
      all(r['rank_equals_axes'] for r in rk))
print("  ranks 4, 8, 12 ; spins 3, 7, 11 ; axes 4, 8, 12")
print("  (E_8 IS the icosian ring: rank 4 over Z[phi]. Leech has the icosian")
print("   construction as a Z[phi]-module of rank 12 -- Wilson's construction.)")
out['ranks'] = rk

# ----------------------------------- 4. the Elser-Sloane fold at rung 8
print()
print("=== 4. the Elser-Sloane fold at d = 8, recomputed ===")
K.<r5> = QuadraticField(5)
phi = (1 + r5) / 2
inner = 1 - 1 / R(5).sqrt()
outer = 1 + 1 / R(5).sqrt()
print("  the two shells sit at squared radii 1 -+ 1/sqrt5 :")
print("     inner :", inner.str(digits=18))
print("     outer :", outer.str(digits=18))
print("     ratio :", (outer / inner).str(digits=18), "   phi^2 =", (phi**2).n(120).str(digits=18))
print("     ratio == phi^2 ? ", abs(outer / inner - R(phi**2)) < R(10)**-30)
print("  120 + 120 = 240, each shell a 600-cell; exchanged by sqrt5 -> -sqrt5.")
out['fold'] = {'inner': inner.str(digits=25), 'outer': outer.str(digits=25),
               'ratio_is_phi2': bool(abs(outer / inner - R(phi**2)) < R(10)**-30)}

# ------------------------------------------- 5. the complexification
print()
print("=== 5. the transition rung as a complexification ===")
for k in [1, 2, 3]:
    d = 8 * k
    print("  d = %2d  = %2d real = %2d complex ; Z[phi]-rank %2d" % (d, d, d // 2, d // 2))
print()
print("  16 real = 8 complex: the transition rung is the boundary rung's dimension")
print("  count again, once complexified. 24 = 16 + 8 = 8 + 8 + 8.")
print("  STATUS: the arithmetic above is exact; reading it as bulk/boundary with")
print("  complex bulk time is an INTERPRETATION and is not tested here.")
out['complexification'] = {'note': 'arithmetic exact; holographic reading untested'}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/70_cascade_8_16_24_fold_and_rank.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
