# =============================================================================
# 64_adelic_lift_is_phase_transition_self_dual.sage   (Tom: "the adelic lift = the unfolding = phase transition")
#   Physical framing of the OPEN step: the adelic lift = the conformal-melt <-> E8-crystal phase transition,
#   = the UNFOLDING (t -> 1/t, the modular S / high<->low temperature duality).
#   The functional equation ξ(s)=ξ(1-s) IS this self-duality (Jacobi theta θ(1/t)=√t θ(t) -> Riemann).
#   So s=1/2 (t=1) is the SELF-DUAL temperature. Kramers-Wannier shape: a UNIQUE 2nd-order transition in a
#   self-dual system is forced to the self-dual locus.
#   COMPUTE (honest, no baked verdict): (1) Jacobi theta self-duality θ(1/t)=√t θ(t); (2) it gives ξ(s)=ξ(1-s)
#   via Riemann's theta integral; (3) the self-dual point t=1 <-> s=1/2; (4) crystallization: t->inf low-T
#   crystal (θ->1), t->0 high-T melt; the E8 crystal theta = E4. Then read in chat what forces the zeros.
# =============================================================================
import mpmath
mpmath.mp.dps = 30

def theta(t):  # Jacobi theta_3 along the imaginary axis: sum_{n} exp(-pi n^2 t)
    return mpmath.jtheta(3, 0, mpmath.exp(-mpmath.pi*t))

print("="*84)
print(" 64  adelic lift = unfolding = phase transition: the functional equation as self-duality")
print("="*84)

# ---- (1) Jacobi theta self-duality: θ(1/t) = sqrt(t) θ(t) (the modular S, high<->low temperature) ----
print("\n (1) Jacobi theta self-duality  θ(1/t) = sqrt(t)·θ(t)  (= modular S = high<->low T duality):")
print("   t       θ(t)          θ(1/t)        sqrt(t)·θ(t)     match?")
print("   " + "-"*64)
for t in [0.5, 1.0, 2.0, 4.0]:
    th = theta(t); thinv = theta(1/mpmath.mpf(t)); rhs = mpmath.sqrt(t)*th
    print(f"   {t:>4}   {float(th):.8f}   {float(thinv):.8f}   {float(rhs):.8f}   {abs(float(thinv)-float(rhs))<1e-9}")
print("   => t <-> 1/t is the self-duality; the self-dual (fixed) temperature is t=1.")

# ---- (2) it gives the functional equation ξ(s)=ξ(1-s); (3) self-dual point t=1 <-> s=1/2 ----
def xi(s):
    return mpmath.mpf('0.5')*s*(s-1)*mpmath.power(mpmath.pi,-s/2)*mpmath.gamma(s/2)*mpmath.zeta(s)
print("\n (2)+(3) the theta self-duality IS the functional equation ξ(s)=ξ(1-s); self-dual point s=1/2:")
print("   s        ξ(s)           ξ(1-s)         match?   (s=1/2 is the self-dual fixed point)")
print("   " + "-"*68)
for s in [mpmath.mpc(0.3,5), mpmath.mpc(0.5,5), mpmath.mpc(0.7,5), mpmath.mpc(0.5,14.1347)]:
    a, b = xi(s), xi(1-s)
    mark = "  <- self-dual line Re=1/2" if abs(s.real-0.5)<1e-9 else ""
    print(f"   {complex(s)}   |ξ(s)-ξ(1-s)|={float(abs(a-b)):.2e}{mark}")
print("   => Re(s)=1/2 is the self-dual LINE (fixed under s<->1-s = t<->1/t). Zeros come in s,1-s pairs about it.")

# ---- (4) crystallization: high-T melt (t->0) <-> low-T crystal (t->inf); E8 crystal theta = E4 ----
print("\n (4) crystallization (cooling = t increasing): melt (t->0, θ diverges) -> crystal (t->inf, θ->1):")
for t in [0.1, 0.5, 1.0, 2.0, 5.0]:
    print(f"   t={t:>4} (T~1/t): θ(t)={float(theta(t)):.6f}  {'(hot melt)' if t<1 else ('(self-dual)' if t==1 else '(cold crystal)')}")
print("   the E8 crystal: Θ_E8 = E4 (weight-4 Eisenstein), L = ζ(s)ζ(s-3) -- the rootful d=8 crystal the")
print("   conformal melt cools into (cascade 24->16->8). The s=1/2 self-dual point is the transition locus.")

print("\n" + "="*84)
print(" RAW above: the functional equation = theta self-duality = t<->1/t high-low-T duality; s=1/2 the")
print(" self-dual line; crystallization melt<->crystal. Honest read in chat: self-duality fixes the LINE at")
print(" Re=1/2; the zeros lying ON it (not just paired about it) needs the transition to be UNIQUE/2nd-order")
print(" with the zeros as its critical modes -- that uniqueness/spectral-realization is the open step (= RH).")
print("="*84)
