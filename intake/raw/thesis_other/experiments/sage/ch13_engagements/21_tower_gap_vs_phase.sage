# =============================================================================
# 21_tower_gap_vs_phase.sage
#   TEST of Tom's claim (2026-05-31): the non-monotone level-prime mass gaps (receipt 20,
#   gaps [0.361, 0.729, 0.497, 0.203] for p={167,197,263,349}) are "because we have phase
#   transitions" -- i.e. the gap is set by the MATTER-sector (orbit-b / Atkin-Lehner W=-1)
#   spectral structure, the framework's phase composition, NOT by the dimension.
#
#   The gap is (q+1) - lam2, where lam2 = the top CUSPIDAL eigenvalue. Whether lam2 sits
#   high (small gap) or low (big gap) is a property of how full the MATTER band is at that
#   prime -- which is the prime's phase. So if Tom is right, the gap should track the
#   Atkin-Lehner matter count N_- (= the W=-1 / orbit-b dimension, the matter phase), and
#   NOT simply the dimension H(p).
#
#   FALSIFIABLE: if the gap tracks dim H(p) cleanly (monotone) the "phase" reading is
#   unnecessary; if it tracks N_- (matter count) the phase reading is supported; if it
#   tracks NEITHER, neither simple order parameter explains it and I report that.
#
#   LINE TAGS:  [MATRIX] computed from the operator;  [ASSERT] framework claim / arithmetic.
#   TIER: [computation] for every number; the "gap = phase effect" reading is what is tested.
# =============================================================================

from sage.all import BrandtModule, ModularSymbols, CDF, RR, sqrt

def gap_and_phase(p):
    # --- the mass gap from the q=2 isogeny operator ---
    B2 = BrandtModule(p).hecke_matrix(2)                        # [MATRIX]
    dim = B2.nrows()                                            # [MATRIX] = class number H(p)
    re2 = sorted(z.real() for z in B2.charpoly().roots(CDF, multiplicities=False))  # [MATRIX]
    perron, lam2 = re2[-1], re2[-2]                             # [MATRIX] Eisenstein(=3) and top cuspidal
    gap = perron - lam2                                         # [MATRIX]-derived
    # --- the matter/force phase split: EXACT Atkin-Lehner W_p on the cuspidal modular symbols ---
    # (fix: the previous BrandtModule.hecke_matrix(p) numerical-root +-1 count was buggy;
    #  use the exact involution W_p whose eigenvalues are exactly +-1.)
    S = ModularSymbols(p, 2, sign=1).cuspidal_subspace()        # [MATRIX] weight-2 cusp forms, dim = genus
    Wp = S.atkin_lehner_operator(p).matrix()                    # [MATRIX] Fricke involution W_p (exact, W^2=1)
    alev = list(Wp.eigenvalues())                               # [MATRIX] exact +-1 eigenvalues
    N_plus  = alev.count(1)                                     # [MATRIX] W=+1 force/bosonic (cuspidal)
    N_minus = alev.count(-1)                                    # [MATRIX] W=-1 matter/orbit-b
    other   = len(alev) - N_plus - N_minus                      # [MATRIX] should be 0 (involution)
    return dim, perron, lam2, gap, N_plus, N_minus, other, sorted(set(alev))

print("=" * 96)
print(" 21  is the tower-gap non-monotonicity a PHASE effect (Atkin-Lehner matter count) or a dim effect?")
print("=" * 96)
print("\n   p     H(p)   Perron   lam2(top cusp)   gap      N_+(force)  N_-(matter)  other   N_-/H (matter frac)")
print("   " + "-" * 92)
rows = []
for p in [167, 197, 263, 349]:
    dim, perron, lam2, gap, Np, Nm, oth, upset = gap_and_phase(p)
    rows.append((p, dim, gap, Np, Nm, Nm/dim))
    print(f"  {p:4d}   {dim:4d}   {perron:6.3f}   {lam2:8.4f}      {gap:7.4f}    {Np:6d}      {Nm:6d}     {oth:4d}    {float(Nm/dim):.4f}")
    print(f"          U_p eigenvalue set (rounded): {upset}")

# --- honest correlation: does gap rank-track dim, or N_-, or N_-/H ? ---
def spearman_sign(xs, ys):
    # crude monotone-agreement check over the 4 points: fraction of concordant pairs
    n = len(xs); conc = disc = 0
    for i in range(n):
        for j in range(i+1, n):
            s = (xs[i]-xs[j])*(ys[i]-ys[j])
            if s > 0: conc += 1
            elif s < 0: disc += 1
    return conc, disc

gaps   = [r[2] for r in rows]
dims   = [r[1] for r in rows]
Nminus = [r[4] for r in rows]
frac   = [r[5] for r in rows]

print("\n" + "=" * 96)
print(" RESULT (concordant vs discordant pairs out of 6; high concordance = that variable tracks the gap)")
print("=" * 96)
for name, var in [("dim H(p)", dims), ("N_- (matter count)", Nminus), ("N_-/H (matter fraction)", frac)]:
    c, d = spearman_sign(var, gaps)
    print(f"   gap vs {name:26s}:  concordant {c}/6,  discordant {d}/6")
print("\n   gaps      :", [round(g,3) for g in gaps])
print("   dim       :", dims)
print("   N_-       :", Nminus)
print("   N_-/H     :", [round(f,3) for f in frac])
print("\n   VERDICT depends on the above: whichever variable has the most concordant pairs is the one the")
print("   gap tracks. If none reaches 5-6/6, no single simple order parameter explains the non-monotonicity")
print("   (the phase reading is plausible but the order parameter is not one of these three). Reported honestly.")
print("=" * 96)
