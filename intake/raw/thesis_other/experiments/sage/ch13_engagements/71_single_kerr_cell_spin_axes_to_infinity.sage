# =============================================================================
# 71_single_kerr_cell_spin_axes_to_infinity.sage   (Tom: "try the SINGLE kerr black hole, adding more
#   dimensions and the spin axis"; "1 kerr blackhole as a photon likely hits multiple")
#   Read Ch4 sec4.1.3: single Myers-Perry cell in d dims has J(d)=floor((d-1)/2) spin PLANES (rank SO(d-1)),
#   azimuths 2pi/J around [111], collective spin = sum = [111] = the photon. Leftover axis (d even) = time.
#   KEY (Tom's multiplicity resolved by ONE cell): a single cell at d->infinity has J(d)->infinity spin planes
#   = infinitely many modes. So ONE Kerr black hole, taken to high d, carries infinitely many spin modes --
#   THAT is how "1 cell hits multiple" (the photon = collective of J->inf individual spin modes).
#   (1) J(d), extremality 1/sqrt(d-3) (golden d=8), azimuthal 2pi/J spacing, collective = [111].
#   (2) d->inf: J->inf, the single cell's individual spin modes densify -> infinitely many (= zeta's count?).
#   (3) HONEST eigenspectrum test: are the single-cell spin-mode frequencies zeta's zeros? (the QNM/spectral
#       realization). The spin-AXIS azimuths are roots of unity (C_J), NOT zeta zeros; the QNM OVERTONE tower
#       (n=0,1,2,...) is the candidate eigenspectrum -- compute the count, assess vs zeta's N(T) honestly.
# =============================================================================
from sage.all import floor, sqrt, RR, pi, cos, sin, vector, prime_range
import mpmath

print("="*84)
print(" 71  single Kerr cell, spin axes to d->infinity: how ONE cell 'hits multiple'")
print("="*84)

# ---- (1) single-cell spin structure by dimension ----
print("\n (1) single Myers-Perry cell: J(d)=floor((d-1)/2) spin planes, extremality, azimuthal spacing:")
print("   d     J(d)   r+/a=1/sqrt(d-3)   azimuth spacing 2pi/J   leftover axis (time)?")
print("   " + "-"*70)
for d in [4,8,16,24,48,100]:
    J=(d-1)//2
    ext = 1/float(sqrt(RR(d-3))) if d>3 else float('inf')
    spacing = f"{360.0/J:.2f} deg" if J>0 else "-"
    leftover = "yes (d even -> time)" if d%2==0 else "no"
    note = "  <- golden, J=3=colors" if d==8 else ""
    print(f"   {d:>3}    {J:>3}    {ext:.4f}            {spacing:>10}            {leftover}{note}")
print("   => collective spin = sum of the J axes = [111] = the photon (symmetric, scaleless => massless).")

# ---- (2) d->infinity: J->infinity, the single cell carries infinitely many spin modes ----
print("\n (2) d -> infinity: J(d)=(d-1)/2 -> infinity. ONE cell, infinitely many spin-plane modes:")
for d in [100, 1000, 10000]:
    J=(d-1)//2
    print(f"   d={d:>6}: J={J:>5} spin planes in a SINGLE cell  (the multiplicity: 1 cell -> many modes)")
print("   => so 'one Kerr black hole hits multiple' is literal: at high d a single cell has J->inf spin modes.")
print("      The photon (collective sum) stays ONE massless mode; the individual J modes are the 'multiple'.")

# ---- (3) HONEST: are the single-cell spin modes zeta's zeros? (the spectral-realization test) ----
print("\n (3) are the single cell's spin modes zeta's zeros? (the honest eigenspectrum test)")
print("   the spin-AXIS azimuths are the J-th roots of unity (2pi k/J) -- on the unit circle, NOT zeta zeros.")
print("   the candidate eigenspectrum is the QNM/overtone frequencies (growing, like zeta's t_n). Count check:")
print("   J (single cell modes at dim d=2J+1)   vs   #zeta zeros below height ~J (rough)")
print("   " + "-"*60)
for J in [11, 22, 33]:
    # rough: zeta zeros below height T have count N(T)~(T/2pi)log(T/2pi); pick T so N(T)~J to compare growth
    # invert roughly: just report N(T) at T=2*pi*J for scale
    T = 2*float(pi)*J
    N = float((T/(2*mpmath.pi))*mpmath.log(T/(2*mpmath.pi)) - T/(2*mpmath.pi))
    print(f"   J={J:>3} spin planes              N(T={T:.0f})~{N:.1f} zeta zeros (different growth: J linear in d, N ~ T log T)")
print("   => the spin-axis COUNT grows linearly in d (J=(d-1)/2); zeta's zero count grows as T log T. They are")
print("      NOT the same eigenspectrum directly. The single cell gives the MULTIPLICITY (1->many) and the right")
print("      QUALITATIVE picture (one cell, many modes), but the spin-axis modes are roots of unity, not zeta zeros.")

print("\n" + "="*84)
print(" READ (honest, tried per Tom): the single Kerr cell at d->inf DOES carry infinitely many spin modes --")
print(" that is the literal '1 cell hits multiple', and it resolves the multiplicity QUALITATIVELY (one cell,")
print(" J->inf modes, photon=collective/massless). BUT the spin-axis modes are roots of unity (C_J), not zeta's")
print(" zeros, and grow linearly (vs zeta's T log T). The genuine eigenspectrum candidate is the QNM OVERTONE")
print(" tower (the gravitational ringdown), which needs the wave-equation solution -- the spectral realization,")
print(" still the open step. Single cell gives the multiplicity mechanism; the modes=zeta-zeros is unproven.")
print("="*84)
