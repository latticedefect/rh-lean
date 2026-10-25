# =============================================================================
# 28_zeta_weil_positivity_photon_condensate.sage  --  THE SHOT at classical ζ:
#   Weil positivity for the actual Riemann ζ (Connes/Weil's RH criterion), framed via the
#   framework's photon resonance. RH(ζ) ⟺ W(g) = Σ_ρ ĝ((ρ-½)/i) ≥ 0 for all g = h*h~ (ĝ≥0).
#   The Riemann–Weil explicit formula gives  W = POLE + ARCH − PRIMES, where:
#     POLE  = h(i/2)+h(-i/2)  — from ζ's pole at s=1 = the framework PHOTON CONDENSATE
#             (Bose–Einstein condensation onto the photon, §4.6.5: Z_p diverges as q→1/3).
#     ARCH  = (1/2π)∫ h(r) Re ψ(1/4+ir/2) dr − g(0)log π   — the Archimedean place.
#     PRIMES= 2 Σ_n Λ(n)/√n · g(log n)  — the von Mangoldt sum = the framework's photon
#             EULER FACTORS / flip-counts (receipt 31: ζ = ∏ photon factors).
#   So Weil positivity for ζ = the PHOTON CONDENSATE (pole) beating the photon-Euler
#   resonances (primes). RH = the condensate dominates.
#
#   STEP 1: VALIDATE the explicit-formula identity (zero side from the actual Riemann zeros
#           = POLE+ARCH−PRIMES) — the bug-catcher.
#   STEP 2: W(g) = POLE+ARCH−PRIMES for g=Gaussian autocorrelation (ĝ≥0); test ≥0.
#
#   HONEST: W≥0 here is RH-CONSISTENT (Weil positivity, verified for these g) — NOT a proof.
#   Proving W≥0 for ALL g is RH. The framework framing (pole=photon condensate, primes=photon
#   Euler factors) is [identification] on a classical (Riemann–Weil) computation.
# =============================================================================

from sage.all import RR, CDF, sqrt, pi, exp, log, psi, prime_powers, factor, Integer, srange
try:
    from sage.all import zeta_zeros
    ZEROS = [float(g) for g in zeta_zeros(60)]      # first ~60 imaginary parts of ζ zeros
except Exception:
    ZEROS = [14.134725,21.022040,25.010858,30.424876,32.935062,37.586178,40.918719,
             43.327073,48.005151,49.773832,52.970321,56.446248,59.347044,60.831779,
             65.112544,67.079811,69.546402,72.067158,75.704691,77.144840,79.337375,
             82.910381,84.735493,87.425275,88.809111,92.491899,94.651344,95.870634]

def vonmangoldt(n):
    F = factor(Integer(n))
    return float(log(RR(F[0][0]))) if len(F) == 1 else 0.0   # Λ(n) = log p if n=p^k, else 0

print("=" * 84)
print(" 28  THE SHOT: Weil positivity for ζ (RH criterion), as photon-condensate vs photon-Euler")
print("=" * 84)

def parts(t, Nprime=4000):
    g0 = float(t/sqrt(2*RR(pi)))
    pole = 2.0*float(exp(1/(8*RR(t)**2)))                         # h(i/2)+h(-i/2)
    rs = srange(-40, 40, 0.02)
    arch = float(sum(exp(-RR(r)**2/(2*RR(t)**2))*RR(complex(psi(CDF(0.25, r/2))).real) for r in rs)*0.02/(2*RR(pi)))
    arch -= g0*float(log(RR(pi)))
    primes = 0.0
    for n in prime_powers(2, Nprime):
        Lam = vonmangoldt(n)
        if Lam:
            primes += 2.0 * Lam/float(sqrt(RR(n))) * g0*float(exp(-(RR(t)**2)*(log(RR(n)))**2/2))
    zero_side = 2.0*sum(float(exp(-RR(g)**2/(2*RR(t)**2))) for g in ZEROS)
    return pole, arch, primes, zero_side

print("\n STEP 1.  validate explicit formula:  zero-side =? POLE + ARCH − PRIMES")
print("   t    zero-side    POLE     ARCH     PRIMES    POLE+ARCH−PRIMES   gap")
print("   " + "-" * 72)
for t in [1.5, 2.0, 2.5]:
    pole, arch, primes, zs = parts(t)
    rhs = pole + arch - primes
    print(f"   {t:.1f}  {zs:9.4f}   {pole:7.4f}  {arch:7.4f}  {primes:7.4f}   {rhs:11.4f}    {abs(zs-rhs):.4f}")

print("\n STEP 2.  Weil positivity  W(g) = POLE + ARCH − PRIMES ≥ 0  (g=h*h~, ĝ≥0)  =>  RH-consistent")
for t in [6.0, 8.0, 10.0, 12.0, 15.0]:
    pole, arch, primes, zs = parts(t)
    W = pole + arch - primes
    print(f"   t={t:.1f}:  POLE(photon condensate)={pole:.3f}  ARCH={arch:+.3f}  PRIMES(photon Euler)={primes:.3f}"
          f"   ->  W = {W:+.4f}  {'≥0 ✓ (RH-consistent)' if W>=-1e-6 else '<0 !!'}")

print("\n" + "=" * 84)
print(" READ: W>0 means the PHOTON CONDENSATE (ζ pole at s=1, the BEC onto the photon, §4.6.5)")
print(" DOMINATES the photon-Euler resonance subtraction (the primes). RH(ζ) = condensate always wins.")
print(" HONEST: verified for these g (RH-consistent), NOT a proof; W≥0 for ALL g IS RH. The framework")
print(" framing (pole=photon condensate, primes=photon Euler factors) is the resonance reading of the")
print(" classical Riemann–Weil explicit formula — ζ as the photon mode (receipt 31), here at the central point.")
print("=" * 84)
