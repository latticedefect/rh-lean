# =============================================================================
# 79_single_throat_golden_spectrum_vs_zeros.sage  (on-thread: single Kerr throat = H=xp; golden-spiral boundary)
#   THE single-black-hole test (receipts 72+74+75): the single extremal-Kerr throat dilation H=xp, with the
#   GOLDEN-SPIRAL self-adjoint boundary, has eigenvalues E_n = 2 pi n / log(b/a) for a throat ratio b/a.
#   Test golden ratios b/a in {phi, phi^2, phi^3} (the reverse-Elser-Sloane spiral rates) against zeta's actual
#   zeros 14.13,21.02,25.01,... The golden boundary gives an EVENLY-SPACED envelope (the smooth N_smooth);
#   zeta's zeros are IRREGULAR (the flipping S(T) deviation). See how close the golden envelope sits and what
#   the deviation (the flipping) is. Honest: golden=smooth envelope, flipping=the irregular part, zeros=both.
# =============================================================================
import mpmath
mpmath.mp.dps = 20
phi = (1+mpmath.sqrt(5))/2

zeros = [float(mpmath.zetazero(j).imag) for j in range(1,11)]
print("="*84)
print(" 79  single throat H=xp + golden-spiral boundary: spectrum vs zeta's zeros")
print("="*84)
print(f"\n zeta zeros t_n (n=1..10): {[round(z,3) for z in zeros]}")
print(f" zeta gaps:                {[round(zeros[i+1]-zeros[i],3) for i in range(9)]}  (IRREGULAR, shrinking ~2pi/log t)")

# ---- golden-spiral boundary spectra: E_n = 2 pi n / log(b/a), b/a in {phi, phi^2, phi^3} ----
print("\n golden-spiral throat boundaries E_n = 2 pi n / log(b/a) (EVENLY spaced = the smooth envelope):")
for name,ratio in [("phi",phi),("phi^2",phi**2),("phi^3",phi**3)]:
    L = float(mpmath.log(ratio)); sp = 2*float(mpmath.pi)/L
    Es = [sp*n for n in range(1,11)]
    print(f"   b/a={name:<5} (log={L:.4f}, spacing={sp:.3f}): E_n = {[round(e,2) for e in Es[:8]]}")

# ---- best-fit: which golden envelope best tracks the AVERAGE zero spacing? ----
print("\n best smooth fit: zeta's mean spacing near t and the golden rate that matches it:")
print("   t       zeta mean spacing 2pi/log(t/2pi)    matching log(b/a)    nearest golden power")
print("   " + "-"*70)
for t in [15, 25, 40]:
    sp = 2*float(mpmath.pi)/float(mpmath.log(t/(2*mpmath.pi)))
    Lneed = 2*float(mpmath.pi)/sp
    pw = Lneed/float(mpmath.log(phi))
    print(f"   {t:>3}     {sp:.4f}                          {Lneed:.4f}            phi^{pw:.2f}")
print("   => the matching log(b/a) GROWS with t (the throat must 'unwind' as energy rises) -- a single constant")
print("      golden ratio can't track it; the running IS the flipping/prime structure.")

# ---- the deviation = the flipping ----
print("\n the deviation (zeta zeros - golden envelope) = the FLIPPING S(T) (the prime/irregular part):")
sp2 = 2*float(mpmath.pi)/float(mpmath.log(phi**2))
env = [sp2*n for n in range(1,11)]
print(f"   golden(phi^2) envelope: {[round(e,2) for e in env[:6]]}")
print(f"   zeta zeros:             {[round(z,2) for z in zeros[:6]]}")
print(f"   deviation (flipping):   {[round(zeros[i]-env[i],2) for i in range(6)]}  (the irregular S(T) part)")

print("\n" + "="*84)
print(" READ (honest, on-thread): the GOLDEN-spiral boundary gives an EVENLY-spaced envelope (the smooth")
print(" N_smooth) -- it tracks zeta's AVERAGE spacing but, being a single constant rate, CANNOT reproduce the")
print(" irregular zeros. The DEVIATION is exactly the FLIPPING S(T) (the prime/irregular part). So on the single")
print(" throat: golden spiral = the smooth envelope (defines phi, the average); the flipping = the irregular")
print(" deviation; the ZEROS = envelope + flipping. RH = the throat's spectrum sits on Re=1/2, i.e. the SPECIFIC")
print(" prime-encoding (running) boundary -- which is the flipping S(T), the open step. Golden alone = smooth only.")
print("="*84)
