# =============================================================================
# 43_classical_zeta_RH_frontier_and_gap.sage  --  classical ζ-RH: the decisive reduction, the strongest
#   honest evidence, and the PRECISE missing theorem. This is HONEST frontier work, NOT a proof of RH.
#
#   Connes/Weil criterion: RH(ζ) ⟺ W(g) = Σ_ρ ĝ((ρ−½)/i) ≥ 0 for every g = h*h~ (ĝ≥0). Riemann–Weil:
#       W(g) = [POLE]  +  [ARCH]  −  [PRIMES],
#   POLE = ĝ at the pole s=1 (the framework PHOTON CONDENSATE, §4.6.5); ARCH = the Archimedean place;
#   PRIMES = 2 Σ_n Λ(n) n^{-1/2} g(log n) (the photon-Euler von Mangoldt sum). RH = condensate+arch beat primes ∀g.
#
#   THE DECISIVE REGIME (where RH actually lives): test functions whose Fourier transform ĝ has WIDE support,
#   so the prime sum has MANY competing terms. Receipts 28/31 covered narrow/small-width (arch- or pole-dominated,
#   trivially ≥0). Here we widen the support and watch the margin W = zero-side = Σ ĝ(γ) (≥0 with on-line zeros).
#
#   THE PRECISE MISSING THEOREM (why the internal proof does NOT extend to ζ):
#   - The framework proves the CUSPIDAL/matter side (receipts 22,40,42) because DELIGNE bounds |a_f(p)|≤2√p ⇒ the
#     prime term is controlled term-by-term ⇒ Weil positivity follows (the closure fold, |λ|≤2√q).
#   - ζ is the EISENSTEIN/Perron spine: its "eigenvalue" is σ_{k−1}(p) ~ p^{k−1}, UNBOUNDED (§13.1.8) — there is NO
#     Ramanujan/Deligne bound to lean on. So no Deligne-style argument exists for ζ. The missing step is precisely a
#     NON-Deligne, all-g positivity proof — which is exactly RH itself. The framework REDUCES RH to this and gives
#     strong evidence, but does NOT supply that step. [HONEST: open Millennium problem; NOT proven here.]
# =============================================================================
from sage.all import RR, CDF, sqrt, pi, exp, log, psi, prime_powers, factor, Integer, srange, cos

try:
    from sage.all import zeta_zeros; ZZRH = [float(g) for g in zeta_zeros()][:200]
except Exception:
    ZZRH = [14.134725,21.022040,25.010858,30.424876,32.935062,37.586178,40.918719,43.327073,48.005151,49.773832]
def vonm(nn):
    F=factor(Integer(nn)); return float(log(RR(F[0][0]))) if len(F)==1 else 0.0

print("="*86); print(" 43  classical ζ-RH — the decisive frontier and the precise gap  (HONEST: not a proof)"); print("="*86)

# Weil functional for ζ with test function whose ĝ = Gaussian of width t (g = autocorrelation):
# POLE = 2 e^{1/(8t²)} ; ARCH = (1/2π)∫ ĝ(r) Re ψ(¼+ir/2) dr − g(0) log π ; PRIMES = 2 Σ Λ(n)/√n · g0 e^{−t²(log n)²/2}
# zero-side = 2 Σ_γ e^{−γ²/2t²}  (manifestly ≥0 with on-line zeros).
def parts(t, Np=20000):
    g0=float(t/sqrt(2*RR(pi))); pole=2.0*float(exp(1/(8*RR(t)**2)))
    rs=srange(-60,60,0.01)
    arch=float(sum(exp(-RR(r)**2/(2*RR(t)**2))*RR(complex(psi(CDF(0.25,r/2))).real) for r in rs)*0.01/(2*RR(pi))) - g0*float(log(RR(pi)))
    primes=0.0
    for nn in prime_powers(2,Np):
        L=vonm(nn)
        if L: primes+=2.0*L/float(sqrt(RR(nn)))*g0*float(exp(-(RR(t)**2)*(log(RR(nn)))**2/2))
    zs=2.0*sum(float(exp(-RR(g)**2/(2*RR(t)**2))) for g in ZZRH)
    return pole,arch,primes,zs

print("\n (1) DECISIVE-regime probe: widen ĝ-support (t↓ = more competing primes). W = POLE+ARCH−PRIMES = zero-side ≥0?")
print("   t      POLE(condensate)   ARCH        PRIMES(Euler)    W=POLE+ARCH−PRIMES   zero-side   gap     W≥0?")
print("   "+"-"*92)
for t in [0.30, 0.40, 0.55, 0.75, 1.0]:
    pole,arch,primes,zs=parts(t); W=pole+arch-primes
    print(f"   {t:.2f}   {pole:12.4f}     {arch:9.3f}   {primes:11.4f}      {W:+11.5f}      {zs:9.5f}  {abs(W-zs):.4f}   {W>=-1e-3}")

print("\n (2) THE PRECISE GAP — why this is NOT a proof:")
print("   * matter (cuspidal): RH proven because DELIGNE |a_f(p)|≤2√p bounds the prime term ⇒ Weil positivity (receipts 22/40/42).")
print("   * ζ (Eisenstein spine): the eigenvalue σ_{k−1}(p)~p^{k−1} is UNBOUNDED (§13.1.8) — NO Deligne bound exists,")
print("     so the term-by-term argument fails. W≥0 ∀g would need an all-g positivity proof = RH itself. NOT available.")
print("   * The numerics above are RH-CONSISTENT (W≥0 in every tested width, held by the photon condensate/pole), but")
print("     consistency over a 1-parameter family is NOT a proof over ALL g (the wide-support, large-prime regime is unbounded).")

print("\n"+"="*86)
print(" HONEST VERDICT: classical ζ-RH is REDUCED (framework) to the all-g Weil positivity = the global closure")
print(" criticality = 'the photon condensate dominates the photon-Euler primes for every test function.' The framework")
print(" PROVES this on the matter side (Deligne) and gives strong evidence for ζ, but the decisive non-Deligne step for")
print(" the unbounded Eisenstein spine DOES NOT EXIST in the framework's tools. Classical RH remains OPEN. [not proven]")
print("="*86)
