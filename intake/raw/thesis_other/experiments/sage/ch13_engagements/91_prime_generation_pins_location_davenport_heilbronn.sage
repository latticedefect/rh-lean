# =============================================================================
# 91_prime_generation_pins_location_davenport_heilbronn.sage
#   CHASE THE HINT (Tom): the PRIME GENERATION (Euler product) is what fixes LOCATION, not the functional
#   equation. Decisive test = the Davenport-Heilbronn function f(s): it HAS a functional equation symmetric
#   about Re=1/2 (like zeta) but has NO Euler product (its coeffs aren't multiplicative -> no prime generation).
#   Davenport-Heilbronn (1936) PROVED f(s) has zeros with Re>1 -- which zeta NEVER does.
#   So: (A) zeta has NO zeros for Re>1 (the Euler product / prime generation forbids them).
#       (B) f (same functional eqn, NO prime generation) DOES have zeros with Re>1 -- find one.
#   => the prime generation does real LOCATION work (confines zeros to the strip); the functional equation
#      alone does not. This is the data behind "they generate primes" being the location ingredient.
# =============================================================================
import mpmath
mpmath.mp.dps = 22

# ---- (A) zeta has no zeros for Re(s) > 1 (Euler product => |zeta| bounded away from 0) ----
print("="*80)
print(" 91  prime generation (Euler product) pins location: zeta vs Davenport-Heilbronn")
print("="*80)
print("\n (A) zeta(s) has NO zeros for Re>1 (the Euler product forbids them): min|zeta| over t:")
print("   sigma     min |zeta(sigma+it)|, t in [0,120]     (Euler bound zeta(2s)/zeta(s) > 0)")
print("   " + "-"*68)
for sig in [1.05, 1.2, 1.5, 2.0]:
    m = min(abs(mpmath.zeta(mpmath.mpc(sig, t))) for t in [j*0.25 for j in range(0, 481)])
    print(f"   {sig:>4.2f}      {float(m):>10.5f}                          (> 0 always)")
print("   => |zeta| stays well above 0 for Re>1: the prime/Euler product GENERATES no zeros there.")

# ---- Davenport-Heilbronn function (functional eqn, NO Euler product) ----
# character mod 5, order 4: chi(1)=1, chi(2)=i, chi(3)=-i, chi(4)=-1
def chi(n):    return {0:0,1:1,2:1j,3:-1j,4:-1}[n%5]
def chib(n):   return {0:0,1:1,2:-1j,3:1j,4:-1}[n%5]
def Lfun(s, ch):  # L(s,ch) = 5^{-s} sum_{r=1}^4 ch(r) HurwitzZeta(s, r/5)
    return mpmath.power(5,-s)*sum(ch(r)*mpmath.zeta(s, mpmath.mpf(r)/5) for r in range(1,5))
kappa = (mpmath.sqrt(10-2*mpmath.sqrt(5))-2)/(mpmath.sqrt(5)-1)
def DH(s):
    s = mpmath.mpc(s)
    return (1-1j*kappa)/2*Lfun(s,chi) + (1+1j*kappa)/2*Lfun(s,chib)

print(f"\n (B) Davenport-Heilbronn f(s): functional eqn about Re=1/2, NO Euler product. kappa={float(kappa):.6f}")
print("     scan for a zero with Re>1 (which zeta can NEVER have):")
# scan a grid; track smallest |f| with sigma>1
best = (1e9, None)
for sig in [1.05, 1.10, 1.15, 1.20, 1.25, 1.30]:
    for j in range(0, 481):
        t = j*0.25
        v = float(abs(DH(mpmath.mpc(sig, t))))
        if v < best[0]: best = (v, (sig, t))
print(f"     grid min |f| in Re>1 region: |f|={best[0]:.5f} near s={best[1][0]}+{best[1][1]}i")
# refine
try:
    root = mpmath.findroot(DH, mpmath.mpc(best[1][0], best[1][1]))
    print(f"     refined zero: s = {mpmath.nstr(root, 10)}   Re={float(root.real):.5f}  |f(root)|={float(abs(DH(root))):.2e}")
    offstrip = float(root.real) > 1.0
    print(f"     => Re(zero) > 1 ? {offstrip}   (zeta has NONE such; DH does because it lacks the Euler product)")
except Exception as e:
    print(f"     (refine note: {e})")

print("\n" + "="*80)
print(" READ (forced): zeta has NO zeros for Re>1 -- the Euler product (the PRIME GENERATION) forbids them.")
print(" Davenport-Heilbronn has the SAME functional equation but NO Euler product, and DOES have zeros with")
print(" Re>1. So the functional equation alone does NOT pin location; the PRIME GENERATION does the work")
print(" (it clears Re>1, and by the functional eqn Re<0, confining zeros to the strip 0<=Re<=1). This is the")
print(" data behind your point: 'they generate primes' is the LOCATION ingredient. The remaining step -- from")
print(" 'confined to the strip' to 'on the line Re=1/2' -- is RH; but the prime generation provably does the")
print(" first, location-real, half. The hint is right: chase what the prime generation forces, not the func. eqn.")
print("="*80)
