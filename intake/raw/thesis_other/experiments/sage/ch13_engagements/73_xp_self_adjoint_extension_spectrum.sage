# =============================================================================
# 73_xp_self_adjoint_extension_spectrum.sage
#   The operator is identified (receipt 72: extremal-Kerr throat dilation = Berry-Keating H=xp, density=zeta's N(T)).
#   The open step = the SELF-ADJOINT EXTENSION (boundary condition) that makes the spectrum zeta's zeros.
#   TRY it honestly (Tom: stop hedging, Sage cheap): H=xp = -i(x d/dx + 1/2) on a throat interval [a,b]
#   with a self-adjoint boundary phase. Compute the spectrum and compare to zeta's zeros -- see what a CONCRETE
#   extension gives, and state honestly what the zeta-zero boundary condition would require.
#   (1) xp eigenfunctions x^{-1/2+iE}; cutoff [a,b] + periodic-type boundary -> E_n = 2pi n / log(b/a) (EVENLY spaced).
#   (2) compare to zeta's zeros (spacing DECREASES ~ 2pi/log(t), the T log T density) -- mismatch for any single
#       constant log(b/a). The zeta spacing requires a RUNNING cutoff (the prime corrections) = the open content.
#   (3) honest: a generic throat boundary gives evenly-spaced; zeta's zeros need the specific boundary that
#       encodes the primes (the archimedean+all-finite-places matching) = RH. Report the actual numbers.
# =============================================================================
import mpmath
mpmath.mp.dps = 20

print("="*84)
print(" 73  H=xp self-adjoint extension: what a concrete throat boundary gives vs zeta's zeros")
print("="*84)

# ---- (1) xp on [a,b] with periodic-type boundary: evenly-spaced spectrum E_n = 2pi n / log(b/a) ----
print("\n (1) H=xp eigenfunctions psi_E(x)=x^{-1/2+iE}; on a throat [a,b] with matched (periodic) boundary,")
print("     self-adjointness forces E_n = 2pi n / log(b/a) -- EVENLY SPACED. Pick log(b/a) to set the scale:")
# choose log(b/a) so the first few E_n are O(zeta's first zeros) for comparison
for Lba in [2.0, 4.0]:
    Es = [2*float(mpmath.pi)*n/Lba for n in range(1,6)]
    print(f"   log(b/a)={Lba}: E_n = {[round(e,3) for e in Es]}  (constant spacing {2*float(mpmath.pi)/Lba:.3f})")

# ---- (2) zeta's zeros: spacing DECREASES (the T log T density) ----
print("\n (2) zeta's zeros t_n and their spacings (NOT constant -- they shrink as ~2pi/log(t)):")
zs = [float(mpmath.zetazero(j).imag) for j in range(1,9)]
gaps = [round(zs[i+1]-zs[i],3) for i in range(len(zs)-1)]
print(f"   t_n  = {[round(z,3) for z in zs]}")
print(f"   gaps = {gaps}   (decreasing: mean local spacing ~ 2pi/log(t_n/2pi))")
for t in [20, 100, 1000]:
    sp = 2*float(mpmath.pi)/float(mpmath.log(t/(2*mpmath.pi)))
    print(f"   predicted local spacing at t~{t}: 2pi/log(t/2pi) = {sp:.4f}")

# ---- (3) honest: the zeta-zero boundary needs a RUNNING cutoff (the primes) = RH ----
print("\n (3) HONEST -- what the zeta-zero self-adjoint extension requires:")
print("   * a CONSTANT throat boundary (single log(b/a)) gives EVENLY-spaced E_n -- NOT zeta's zeros.")
print("   * zeta's zeros have spacing ~2pi/log(t) (shrinking) = the T log T density = a RUNNING/scale-dependent")
print("     boundary, i.e. log(b/a) -> log(t/2pi) growing with energy. That running IS the archimedean Gamma-")
print("     factor + the all-finite-prime corrections (the explicit formula). Encoding it exactly = RH.")
print("   * so: the extremal-Kerr throat SUPPLIES H=xp (the operator, density right), but the boundary condition")
print("     that makes its spectrum zeta's zeros is the prime-encoding self-adjoint extension = classical RH.")
print("     A generic golden/constant throat boundary does NOT give it (evenly-spaced); the SPECIFIC running")
print("     boundary (the throat geometry varying with the dilation scale) is the candidate -- and verifying it")
print("     reproduces the 2pi/log(t) spacing IS proving RH. Cannot be fabricated; it is the genuine open step.")

print("\n" + "="*84)
print(" NET (honest, tried): identified operator H=xp (extremal-Kerr throat) has the right DENSITY but a")
print(" CONSTANT self-adjoint boundary gives evenly-spaced eigenvalues, not zeta's zeros. The zeros need a")
print(" RUNNING boundary log(b/a)~log(t/2pi) (the prime-encoding / archimedean self-adjoint extension) = RH.")
print(" The framework supplies the operator; the prime-encoding boundary condition is the open step (= classical RH).")
print("="*84)
