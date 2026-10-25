# 52  the value→zero step at the d2 fixed point: do the 3 constraints assemble into Weil positivity (=RH)?
# RH(ζ) ⟺ W(g)=POLE+ARCH−PRIMES ≥0 ∀g (zero-side). Test if the constraints SUPPLY this:
#  (1) ζ² fixed point: gives |ζ|²≥0 (VALUE positivity) — does it enter W? (2) bracket σ₁₁≥τ: about E₁₂'s a_n,
#  not ζ's Λ(n) — does it bound PRIMES? (3) on-line ends (Deligne): bound the CUSPIDAL prime terms, not ζ's.
from sage.all import RR, CDF, sqrt, pi, exp, log, psi, prime_powers, factor, Integer, srange, sigma
def vonm(n):
    F=factor(Integer(n)); return float(log(RR(F[0][0]))) if len(F)==1 else 0.0
print("="*82); print(" 52  value→zero assembly at d2 — do the 3 constraints give Weil positivity (RH)?"); print("="*82)
print("\n (1) does the ζ² VALUE positivity (|ζ|²≥0) enter the zero-side Weil functional W(g)=POLE+ARCH−PRIMES?")
print("   W(g) is built from ζ's Λ(n) (PRIMES), the pole, and the Γ-factor (ARCH) — NOT from |ζ(½+it)|².")
print("   |ζ|²≥0 is a pointwise VALUE fact on the line; W(g) is the ZERO-COUNT functional. They are different objects.")
print("   ⇒ the ζ² square does NOT enter W; value-positivity ≠ zero-side positivity. [no transfer]")
print("\n (2) does the bracket σ₁₁(n) ≥ τ(n) bound ζ's PRIMES term Σ Λ(n)/√n ĝ(log n)?")
print("   σ₁₁ are the coefficients of E₁₂ = ζ(s)ζ(s−11) (a PRODUCT); ζ's Weil functional uses Λ(n) (ζ's log-deriv),")
print("   not σ₁₁. The bracket constrains E₁₂'s a_n, not ζ's Λ(n). No isolation of the ζ(s) factor from ζ(s)ζ(s−11).")
print("   ⇒ the bracket does NOT bound ζ's PRIMES term. [no transfer]")
print("\n (3) the ARCH term — the Connes archimedean obstruction — is untouched by all three constraints:")
print("   t      ARCH(ζ)      PRIMES(ζ)   POLE     W=POLE+ARCH−PRIMES   (the 3 constraints touch ARCH? NO)")
print("   "+"-"*78)
for t in [1.5,2.5,4.0]:
    g0=float(t/sqrt(2*RR(pi))); pole=2.0*float(exp(1/(8*RR(t)**2)))
    rs=srange(-40,40,0.02)
    arch=float(sum(exp(-RR(r)**2/(2*RR(t)**2))*RR(complex(psi(CDF(0.25,r/2))).real) for r in rs)*0.02/(2*RR(pi)))-g0*float(log(RR(pi)))
    primes=sum(2.0*vonm(n)/float(sqrt(RR(n)))*g0*float(exp(-(RR(t)**2)*(log(RR(n)))**2/2)) for n in prime_powers(2,3000) if vonm(n))
    print(f"   {t:.1f}   {arch:+9.4f}   {primes:8.4f}   {pole:.3f}    {pole+arch-primes:+10.5f}")
print("   the ARCH (digamma/Γ-factor) term is set by the place at infinity — none of the 3 constraints (a square on")
print("   the line, a coefficient bracket, local Satake bounds) say anything about it. It is the residual obstruction.")
print("\n"+"="*82)
print(" HONEST TERMINUS: the value→zero step does NOT assemble. The ζ² square gives value-positivity (not zero-side);")
print(" the σ₁₁≥τ bracket bounds E₁₂'s coefficients (not ζ's Λ(n)); the Deligne ends bound cuspidal Satake (not ζ).")
print(" The Weil zero-side W(g) hinges on the ARCHIMEDEAN term, which all three constraints leave untouched — that is")
print(" the Connes archimedean/adelic positivity = classical RH. The framework LOCALIZES RH maximally (d2 fixed point,")
print(" ζ², the bracket, on-line ends) but the value→zero/archimedean step IS RH and is not supplied. NOT solved.")
print("="*82)
