#!/usr/bin/env sage
# 182_bw32_theta_bernoulli_cascade.sage
#
# The BW_32 theta decomposition and the Bernoulli irregularity cascade.
# Θ_{BW32} = E_16 - (16320/3617) · f_16
# where 3617 is the Bernoulli irregularity prime at weight 16,
# analogous to 691 at weight 12 (Leech).
#
# Also: extremality ratios r/a = 1/sqrt(d-3) at each rung,
# and the photon L-function separation = H(167) at d=32.

from sage.all import *

print("="*80)
print("182 — BW_32 THETA AND THE BERNOULLI IRREGULARITY CASCADE")
print("="*80)

# Extremality ratios
print("\nExtremality r/a = 1/sqrt(d-3) at each cascade rung:")
fw = {5:'S', 13:'N+', 21:'dim Spin(7)', 29:'m_8=H(349)'}
for d in [8, 16, 24, 32]:
    k = d // 2
    S_spin = (d-2) // 2
    r_sq = d - 3
    print(f"  d={d:>2} (wt {k:>2}, S={S_spin:>2}): r/a = 1/sqrt({r_sq}) = 1/sqrt({fw.get(r_sq,'?')})")
print(f"  Sequence {{5,13,21,29}}: step = 8 = rank(E8)")

# Photon L-function at each rung
print(f"\nPhoton L(E_k, s) = zeta(s)*zeta(s-(k-1)):")
for d in [8, 16, 24, 32]:
    k = d // 2
    sep = k - 1
    fw2 = {3:'n_c', 7:'b', 11:'beta_0', 15:'H(167)'}
    print(f"  d={d:>2}: L(E_{k:>2}, s) = zeta(s)*zeta(s-{sep:>2}), separation {sep} = {fw2.get(sep,'?')}")

# BW_32 theta decomposition
print(f"\nBW_32 theta = E_16 - c*f_16:")
E16 = EisensteinForms(1,16).0.qexp(6)
E16n = E16 / E16[0]
f16 = CuspForms(1,16).0.qexp(6)
c = E16n[1] / f16[1]
theta = E16n - c * f16
print(f"  c = E_16[1]/f_16[1] = {c}")
num = QQ(c).numerator()
den = QQ(c).denominator()
print(f"  = {num}/{den}")
print(f"  num {num} = {factor(num)}")
print(f"  den {den} = {factor(den)} ({'PRIME' if ZZ(den).is_prime() else 'composite'})")
print(f"  Theta[0] = {theta[0]}, Theta[1] = {theta[1]}, Theta[2] = {theta[2]}")
print(f"  Rootless (q^1=0): {theta[1] == 0}")
print(f"  Kissing (q^2=146880): {theta[2] == 146880}")

# Compare to Leech
print(f"\nLeech theta = E_12 - c'*Delta:")
E12 = EisensteinForms(1,12).0.qexp(6)
E12n = E12 / E12[0]
D12 = CuspForms(1,12).0.qexp(6)
c_leech = E12n[1] / D12[1]
print(f"  c' = {c_leech}")
num_L = QQ(c_leech).numerator()
den_L = QQ(c_leech).denominator()
print(f"  = {num_L}/{den_L}")
print(f"  num {num_L} = {factor(num_L)}")
print(f"  den {den_L} = {factor(den_L)} ({'PRIME' if ZZ(den_L).is_prime() else 'composite'})")

print(f"\nBernoulli irregularity primes:")
print(f"  Weight 12 (d=24, Leech): 691")
print(f"  Weight 16 (d=32, BW32):  3617")
print(f"  Both are the denominators of the rootless E/S ratio.")

# Verify 3617 divides numerator of B_16
B16 = bernoulli(16)
print(f"\n  B_16 = {B16}")
print(f"  B_16 numerator = {B16.numerator()}")
print(f"  3617 | B_16 numerator? {B16.numerator() % 3617 == 0}")
B12 = bernoulli(12)
print(f"  B_12 = {B12}")
print(f"  691 | B_12 numerator? {B12.numerator() % 691 == 0}")

print(f"\nDONE.")
