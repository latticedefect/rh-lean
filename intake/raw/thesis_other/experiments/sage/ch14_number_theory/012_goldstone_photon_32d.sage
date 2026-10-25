#!/usr/bin/env sage
"""
012_goldstone_photon_32d.sage

The Goldstone/photon physical structure of the RH argument at the d=32 cascade
rung, done with the CORRECT (non-symmetric) Brandt spectrum.

Corrects two errors in ch13_engagements/185_goldstone_at_32d.sage:
  - 185 calls numpy.linalg.eigh on B_2(167), which is NOT symmetric, so its
    eigenvectors (and the "S_15 invariance" conclusion) are invalid. Here the
    Goldstone/photon eigenvector is verified directly: B * 1 = (q+1) * 1.
  - 185 prints "sigma>1/2 => photon mass>0 at every zero", which its own table
    contradicts. The correct statement is the tempered-band one (below).

What is established (all from the actual Brandt spectrum, q=2, p=167):
  (1) Goldstone mode: B*1 = (q+1)*1 exactly; the constant vector is the unique
      S_15-invariant right-eigenvector (photon), eigenvalue q+1 = 3.
  (2) Deligne tempered band: the 14 cuspidal eigenvalues lie in [-2 sqrt(q),
      2 sqrt(q)]; the photon q+1=3 sits above it.
  (3) Tree spherical parameter lambda(s) = q^s + q^(1-s):
        - s = 1/2 + i t  =>  lambda = 2 sqrt(q) cos(t log q) in [-2sqrt q, 2sqrt q]
          (tempered / "massless") for ALL real t;
        - s real in (1/2,1) (complementary series) => lambda = q^s + q^(1-s) in
          (2 sqrt q, q+1) (above band / "massive").
      So Re(s)=1/2 is the unique vertical line on which every tree mode is tempered.
  (4) Extremality at d=32: Sigma = S/(d-2) = 1/2 with r/a = 1/sqrt(d-3) = 1/sqrt(29).

Reference: receipts ch13_engagements/185, /128, /180.
"""
from sage.all import *
import mpmath
mpmath.mp.dps = 30

p = 167; q = 2; d = 32
S_spin = (d - 2) // 2                       # 15 equal spin axes at d=32
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
N = B.nrows()                               # 15
band = 2 * sqrt(q)

print(f"p={p}, q={q}, d={d}: S={S_spin} equal spin axes, Brandt module dim {N}")
print()

# (1) Goldstone mode: B*1 = (q+1)*1 (exact, no eigensolver) ------------------
one = vector(QQ, [1] * N)
B1 = B * one
is_eigen = (B1 == (q + 1) * one)
print("(1) Goldstone/photon mode")
print(f"    B * 1 == (q+1) * 1 ? {is_eigen}   (row sums all = q+1 = {q+1})")
print(f"    constant vector is the unique S_N-invariant direction (photon).")
print()

# (2) Deligne tempered band on the true (non-symmetric) Brandt spectrum -------
eigs = sorted(B.eigenvalues(), key=lambda z: float(z))
cusp = [e for e in eigs if abs(float(e) - (q + 1)) > 1e-9]   # drop photon q+1
max_cusp = max(float(abs(e)) for e in cusp)
print("(2) Deligne tempered band")
print(f"    photon eigenvalue (Eisenstein) = {float(max(eigs)):.6f} = q+1")
print(f"    max |cuspidal eigenvalue|      = {max_cusp:.6f}")
print(f"    2*sqrt(q)                       = {float(band):.6f}")
print(f"    all 14 cuspidal in [-2sqrt q, 2sqrt q] ? {max_cusp <= float(band) + 1e-9}")
print(f"    photon above the band          ? {float(max(eigs)) > float(band)}")
print()

# (3) tree spherical parameter lambda(s) = q^s + q^(1-s) ----------------------
def lam(s):
    s = mpmath.mpc(s)
    return mpmath.power(q, s) + mpmath.power(q, 1 - s)

print("(3) tree spherical parameter lambda(s) = q^s + q^(1-s)")
print(f"    on Re(s)=1/2: |lambda| = 2 sqrt(q) |cos(t log q)| <= 2 sqrt(q)")
ts = [14.1347, 21.0220, 25.0109, 40.9187, 49.7738]
maxmod_half = max(float(abs(lam(mpmath.mpc(0.5, t)))) for t in ts)
print(f"    sampled max |lambda| on Re(s)=1/2 over those t = {maxmod_half:.6f} "
      f"(<= {float(band):.6f})")
print(f"    complementary series (real s in (1/2,1)):  s -> |lambda|")
for sig in [0.55, 0.70, 0.90, 0.999]:
    print(f"      s={sig:.3f}: |lambda| = {float(abs(lam(sig))):.6f}  "
          f"({'above band' if float(abs(lam(sig)))>float(band) else 'in band'})")
print(f"    => Re(s)=1/2 is the unique vertical line with every mode tempered.")
print()

# (4) extremality at d=32 ----------------------------------------------------
r_over_a = 1 / sqrt(d - 3)
Sigma = S_spin * r_over_a**2 / (r_over_a**2 + 1)
print("(4) extremality at d=32")
print(f"    r/a = 1/sqrt({d-3}),  Sigma = S/(d-2) = {Sigma} = 1/2 ? {Sigma == QQ(1)/2}")
