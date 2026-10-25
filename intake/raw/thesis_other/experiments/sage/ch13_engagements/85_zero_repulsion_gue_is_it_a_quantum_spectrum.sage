# =============================================================================
# 85_zero_repulsion_gue_is_it_a_quantum_spectrum.sage   (cheap test, real hint: are the zeros a quantum
#   self-adjoint spectrum = the black hole's energy levels?)
#   Hilbert-Polya says the zeros are eigenvalues of a self-adjoint operator. A SHARP numerical signature:
#   eigenvalues of such operators (quantum-chaotic, like a black hole's levels) REPEL -- their spacings
#   follow the GUE random-matrix law p(s)=(32/pi^2) s^2 e^{-(4/pi)s^2}, with p(0)=0 (NO tiny gaps).
#   Uncorrelated (Poisson, NOT a single operator) would give p(s)=e^{-s}, p(0)=1 (tiny gaps common).
#   COMPUTE the unfolded nearest-neighbour spacings of zeta's zeros and decide GUE vs Poisson -- forced.
#   (This is the Montgomery-Odlyzko law; here we run it ourselves as a hint that the single throat = the operator.)
# =============================================================================
import mpmath
mpmath.mp.dps = 15

N = 120
print("="*80)
print(f" 85  level repulsion of zeta's first {N} zeros: GUE (a quantum spectrum) or Poisson (random)?")
print("="*80)

# zeros and unfolding by the smooth count g_n = theta(gamma_n)/pi  (makes mean spacing = 1)
gam = [mpmath.zetazero(n).imag for n in range(1, N+1)]
g   = [float(mpmath.siegeltheta(t)/mpmath.pi) for t in gam]
sp  = [g[i+1]-g[i] for i in range(len(g)-1)]
mean_sp = sum(sp)/len(sp)
print(f"\n unfolded mean spacing = {mean_sp:.4f}  (should be ~1 after unfolding; {len(sp)} spacings)")

# nearest-neighbour distribution: bin the spacings, compare to GUE and Poisson
import math
def gue(s):     return (32/math.pi**2)*s*s*math.exp(-(4/math.pi)*s*s)
def poisson(s): return math.exp(-s)

print("\n nearest-neighbour spacing distribution (normalized counts) vs GUE vs Poisson:")
print("   s-bin        observed frac    GUE pred    Poisson pred")
print("   " + "-"*54)
bins = [(0.0,0.5),(0.5,1.0),(1.0,1.5),(1.5,2.0),(2.0,3.0)]
for lo,hi in bins:
    obs = float(sum(1 for s in sp if lo<=s<hi))/len(sp)
    # predicted fraction = integral of p(s) over the bin (midpoint, fine grid)
    gp = 0.0; pp = 0.0; M=200
    for k in range(M):
        s = lo + (hi-lo)*(k+0.5)/M
        gp += gue(s)*(hi-lo)/M; pp += poisson(s)*(hi-lo)/M
    print(f"   [{lo:.1f},{hi:.1f})      {obs:>7.3f}        {gp:>6.3f}      {pp:>6.3f}")

# the decisive feature: tiny gaps (s<0.3) -- GUE forbids them (repulsion), Poisson allows them
tiny = float(sum(1 for s in sp if s<0.3))/len(sp)
gp_tiny = sum(gue(0.0+0.3*(k+0.5)/200)*0.3/200 for k in range(200))
pp_tiny = sum(poisson(0.0+0.3*(k+0.5)/200)*0.3/200 for k in range(200))
print(f"\n decisive: fraction of TINY gaps s<0.3  observed={tiny:.3f}   GUE={gp_tiny:.3f}   Poisson={pp_tiny:.3f}")
print(f"   (GUE/repulsion predicts FEW tiny gaps; Poisson/random predicts MANY. Which does zeta match?)")

# mean of smallest 10 spacings vs largest 10 (repulsion => few very-small)
sp_sorted = sorted(sp)
print(f"\n smallest spacing = {sp_sorted[0]:.4f}   (repulsion => bounded away from 0, not ~0)")
print(f" 10 smallest mean = {sum(sp_sorted[:10])/10:.4f}   10 largest mean = {sum(sp_sorted[-10:])/10:.4f}")

print("\n" + "="*80)
print(" READ (forced): if the observed spacings match GUE (few/no tiny gaps, p(0)->0) and NOT Poisson, then")
print(" zeta's zeros REPEL like the eigenvalues of a self-adjoint quantum operator -- the Hilbert-Polya /")
print(" single-throat picture's strongest numerical signature: the zeros behave like ONE quantum object's")
print(" energy levels (the black hole). It does NOT prove which operator, nor RH; it is the hint that there")
print(" IS a self-adjoint operator (the throat) -- exactly the model. (Montgomery-Odlyzko, run here ourselves.)")
print("="*80)
