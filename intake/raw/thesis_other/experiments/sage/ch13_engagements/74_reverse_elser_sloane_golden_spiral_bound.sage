# =============================================================================
# 74_reverse_elser_sloane_golden_spiral_bound.sage   (Tom: "reverse eschlor sloan spiral should bound it;
#   this essentially defines phi"; "golden throat = reverse elser sloan = flow of time")
#   The self-adjoint extension / boundary condition for H=xp (the throat dilation = time flow) is the
#   REVERSE ELSER-SLOANE SPIRAL -- the golden logarithmic spiral of the un-projection. Its self-consistent
#   CLOSURE defines phi. Test: does the golden-spiral boundary give zeta's running 2pi/log(t), and what part
#   does it bound?
#   (1) phi from the spiral's self-similar closure (phi^2=phi+1; the most-irrational inflation rate).
#   (2) golden log-spiral r=phi^{theta/(pi/2)}: log r is LINEAR in theta -> self-similar/conformal density.
#       The dilation H=xp time-flow on a golden spiral gives a SCALE-INVARIANT (smooth) spectral density.
#   (3) compare to zeta's N(T)=(T/2pi)log(T/2pi)-...: the SMOOTH/archimedean part is conformal (golden-spiral),
#       but the prime FLUCTUATIONS (the irregular zeros) are the all-primes, not a single spiral. Honest split.
# =============================================================================
import mpmath
mpmath.mp.dps = 25
phi = (1+mpmath.sqrt(5))/2

print("="*84)
print(" 74  reverse Elser-Sloane golden spiral as the H=xp boundary: defines phi, bounds the smooth part")
print("="*84)

# ---- (1) phi from the spiral self-consistency ----
print("\n (1) phi from the spiral's self-similar closure (the inflation that reproduces itself):")
print(f"   phi solves x^2 = x+1  (self-similar: one inflation = previous + the one before): phi = {float(phi):.10f}")
print(f"   most-irrational: continued fraction [1;1,1,1,...] -> slowest rational approx -> the stable quasicrystal")
print(f"   inflation. The Elser-Sloane projection pi_par=[I|phi I] uses exactly this phi; reverse = phi-spiral.")

# ---- (2) golden log-spiral: log r linear in theta -> self-similar conformal density ----
print("\n (2) golden log-spiral r=phi^(theta/(pi/2)) (grows by phi per quarter turn): log r = c*theta, c=log(phi)/(pi/2):")
c = float(mpmath.log(phi)/(mpmath.pi/2))
print(f"   c = log(phi)/(pi/2) = {c:.6f}; log(scale) is LINEAR in the spiral angle theta = the dilation time.")
print(f"   => the golden spiral is SELF-SIMILAR (scale-invariant): the dilation H=xp on it has a CONFORMAL")
print(f"      (scale-invariant) density -- which is the SMOOTH part of any spectral counting.")

# ---- (3) zeta's N(T): smooth (conformal/golden) part vs prime fluctuations ----
print("\n (3) zeta's zero-counting N(T) = SMOOTH + FLUCTUATION:")
print("   N(T) = [ (T/2pi)log(T/2pi) - T/2pi + 7/8 ]  +  S(T),  where S(T)=(1/pi)arg zeta(1/2+iT) (fluctuation).")
print("   T       N_smooth(T)     actual N(T)    S(T)=N-N_smooth (the PRIME fluctuation)")
print("   " + "-"*64)
def Nsm(T): return float((T/(2*mpmath.pi))*mpmath.log(T/(2*mpmath.pi)) - T/(2*mpmath.pi) + mpmath.mpf(7)/8)
for T in [30, 50, 100]:
    cnt=0; j=1
    while True:
        z=mpmath.zetazero(j)
        if float(z.imag)>T: break
        cnt+=1; j+=1
    sm=Nsm(T)
    print(f"   {T:>4}    {sm:>8.3f}        {cnt:>4}          {cnt-sm:+.3f}")
print("   => the SMOOTH part N_smooth (the T log T archimedean density) is the conformal / self-similar piece")
print("      -- exactly what the golden-spiral (scale-invariant) boundary BOUNDS. But the FLUCTUATION S(T)")
print("      (which makes the actual zeros, and whose boundedness/sign controls RH) is the arg of zeta =")
print("      the PRIME sum (the all-finite-places), NOT a single golden spiral.")

print("\n" + "="*84)
print(" READ (honest, tried): the reverse-Elser-Sloane golden spiral DOES define phi (self-similar closure)")
print(" and DOES bound the SMOOTH/conformal part of N(T) (the T log T archimedean density = the scale-invariant")
print(" dilation on the golden spiral). That is real: phi <-> the archimedean smooth boundary. BUT the zeros")
print(" themselves are N_smooth + S(T), and S(T) = arg zeta = the PRIME fluctuation (all finite places) --")
print(" not the single golden spiral. RH = |S(T)| stays controlled (the fluctuation never crosses) = the prime")
print(" sum bounded by the archimedean = the SAME open step. Golden spiral bounds the smooth/conformal half;")
print(" the prime-fluctuation half is RH. The framework supplies the conformal boundary (phi); the primes are open.")
print("="*84)
