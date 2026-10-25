"""
50_born_ward_from_magic_angle.sage
The Ward identity and the Born rule are two trig functions of the magic angle
theta_m = arctan(sqrt q) (11.6.4); the icosian Galois (Wick/CPT) fixes the Ward
photon but swaps the Born matter pair.

  Ward (time/light):   photon eigenvalue = c = q+1 = sec^2(theta_m)   [= 1/cos^2]
  Born (probability):  1/q = cot^2(theta_m)   (amplitude 1/sqrt q = cot theta_m)
  cos^2(theta_m) = 1/(q+1) = 1/c  (time fraction); sin^2 = q/(q+1) (spatial fraction)
  Galois sigma: sqrt5->-sqrt5 FIXES q+1 (rational: Ward/time, no CPT partner),
                SWAPS {1/phi,-phi} (golden: Born/matter, the CPT matter<->antimatter).
DATE: 2026-07-01
"""
from sage.all import *
import math

K = QuadraticField(5, 'r5'); r5 = K.gen()
phi = (1 + r5)/2; inv = phi - 1; sigma = K.hom([-r5])

checks = {}
print("q : Ward=sec^2(magic)=q+1   Born=cot^2(magic)=1/q   cos^2=1/(q+1)   Born amp=cot=1/sqrt q")
for q in [2, 3, 5, 7]:
    tm = math.atan(math.sqrt(q))
    sec2 = 1/math.cos(tm)**2
    cot2 = 1/math.tan(tm)**2
    cot1 = 1/math.tan(tm)
    cos2 = math.cos(tm)**2
    checks['ward_sec2=q+1_q%d' % q] = bool(abs(sec2 - (q+1)) < 1e-12)
    checks['born_cot2=1/q_q%d' % q] = bool(abs(cot2 - 1.0/q) < 1e-12)
    checks['born_amp=1/sqrtq_q%d' % q] = bool(abs(cot1 - 1.0/math.sqrt(q)) < 1e-12)
    checks['cos2=1/(q+1)_q%d' % q] = bool(abs(cos2 - 1.0/(q+1)) < 1e-12)
    print("%2d:  sec^2=%.5f (q+1=%d)   cot^2=%.5f (1/q=%.5f)   cos^2=%.5f (1/(q+1)=%.5f)   cot=%.5f (1/sqrt q=%.5f)"
          % (q, sec2, q+1, cot2, 1.0/q, cos2, 1.0/(q+1), cot1, 1.0/math.sqrt(q)))

# Galois (Wick/CPT) split: photon rational (fixed), orbit-a golden (swapped)
photon = K(3)                                     # Ward eigenvalue q+1 at q=2
checks['photon_q+1_galois_FIXED'] = bool(sigma(photon) == photon)
checks['orbita_pair_galois_SWAPPED'] = bool(sigma(inv) == -phi and sigma(-phi) == inv)
print("\nGalois (Wick/CPT) acts oppositely on the two sectors:")
print("  Ward photon  q+1 = 3 (rational):  sigma(3) = %s  -> FIXED  (time has no CPT partner)" % sigma(photon))
print("  Born matter  {1/phi,-phi} (golden): sigma swaps them -> the CPT matter<->antimatter")

allpass = all(checks.values())
print("\nALL PASS:", allpass)
for k, v in checks.items():
    print("  %-26s %s" % (k, v))
