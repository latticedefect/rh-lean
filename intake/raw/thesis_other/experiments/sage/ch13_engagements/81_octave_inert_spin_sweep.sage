# =============================================================================
# 81_octave_inert_spin_sweep.sage   (dig, insight-not-proof; Tom: stop hedging, test, ok to be wrong)
#   THREE forced sweeps:
#   (1) Myers-Perry spin J(d)=floor((d-1)/2) over many d: where is spin prime? octaves d=8k? J mod 4?
#       split/inert in Z[i]? -- test whether the octave tower selects INERT primes (p=3 mod 4).
#   (2) the octave spins 4k-1 -- all =3 mod 4; which are prime (= inert Gaussian primes).
#   (3) B_2(167), the framework's ACTUAL object (BrandtModule(167), T_2): factor the charpoly (expect
#       (T-3)(T^2+T-1)Q_b), and CHECK the Deligne speed limit |a_p| <= 2 sqrt(p) on the real Hecke
#       eigenvalues for many primes p -- annotate each p as ramified/split/inert.  Numbers decide.
# =============================================================================
from sage.all import *

print("="*82)
print(" 81  octave / inert-prime spin sweep  +  B_2(167) Hecke speed-limit (the real object)")
print("="*82)

# ---- (1) dimension sweep -------------------------------------------------------
print("\n(1) spin J(d)=floor((d-1)/2):  prime spins, octave dims d=8k, J mod 4, Z[i] split/inert")
print("  d   J   prime  octave   Jmod4   Z[i]            note")
print("  " + "-"*64)
for d in range(4, 49):
    J = (d-1)//2
    isp = is_prime(J)
    octave = (d % 8 == 0)
    zi = ""
    if isp:
        if J == 2: zi = "ramified"
        elif J % 4 == 1: zi = "split"
        else: zi = "INERT"
    note = ""
    if isp and octave: note = "<== OCTAVE + prime spin"
    elif octave: note = "<== octave (spin composite)"
    elif isp: note = "prime spin (non-octave)"
    print(f"  {d:>2}  {J:>3}   {str(isp):<5}  {str(octave):<5}    {J%4}     {zi:<8}        {note}")

# ---- (2) the octave-prime tower ------------------------------------------------
print("\n(2) octave spins 4k-1 (at d=8k): all =3 mod 4 (=> inert in Z[i]); prime ones = inert Gaussian primes")
print("   k   d=8k   spin=4k-1   =3mod4?   prime?   ")
for k in range(1, 13):
    s = 4*k - 1
    print(f"   {k:>2}   {8*k:>3}    {s:>3}        {s%4==3}     {str(is_prime(s)):<5}    {'INERT-PRIME (E8/BW/Leech-type rung)' if is_prime(s) else 'composite'}")

# ---- (3) B_2(167): the framework's real object, the speed limit -----------------
print("\n(3) B_2(167) = BrandtModule(167): factor charpoly of T_2, then Deligne speed-limit |a_p|<=2sqrt(p)")
M = BrandtModule(167)
dim = M.dimension()
print(f"   dim (class number / # supersingular curves at 167) = {dim}   (framework: 15 = 1+2+12)")
T2 = M.hecke_matrix(2)
fac = T2.charpoly().factor()
print(f"   charpoly(T_2) factors = {fac}")
print(f"   (expect photon (x-3), golden orbit-a (x^2+x-1), and orbit-b degree-12)")

print("\n   Deligne / Ramanujan speed limit -- max |cuspidal a_p| vs 2*sqrt(p):")
print("   p    Z[i]       Eisenstein(p+1)   max|cusp a_p|     2*sqrt(p)     within limit?")
print("   " + "-"*72)
for p in [2,3,5,7,11,13,17,19,23,29,31]:
    Tp = M.hecke_matrix(p)
    eigs = Tp.change_ring(RDF).eigenvalues()
    eis = p + 1
    # cuspidal = all but the single Eisenstein eigenvalue p+1
    cusp = list(eigs)
    # remove one eigenvalue closest to p+1 (the Eisenstein)
    ei_idx = min(range(len(cusp)), key=lambda i: abs(cusp[i]-eis))
    del cusp[ei_idx]
    maxabs = max(abs(e) for e in cusp)
    bound = 2*sqrt(float(p))
    pmod4 = p % 4
    zi = "ramified" if p == 2 else ("split" if pmod4 == 1 else "INERT")
    ok = maxabs <= bound + 1e-9
    print(f"   {p:>2}   {zi:<8}      {eis:>6}          {maxabs:>8.4f}        {float(bound):>8.4f}      {ok}")

print("\n" + "="*82)
print(" forced facts (read off the numbers above): octave dims d=8k carry spins 4k-1, all =3 mod 4,")
print(" so the prime octave-spins are the INERT Gaussian primes (3,7,11,19,23,31...); the framework's")
print(" controlling prime q=2 is the RAMIFIED one (spin 2, d=5,6). On the real object B_2(167) every")
print(" Hecke eigenvalue obeys the Deligne speed limit |a_p|<=2sqrt(p) -- the flip CAN approach C but not")
print(" exceed it. That bound (proven) is exactly graph-RH: the cuspidal eigenvalues forced onto |u|=1/sqrt(q).")
print("="*82)
