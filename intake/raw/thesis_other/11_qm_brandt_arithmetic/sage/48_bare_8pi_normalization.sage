# =============================================================================
# 48_bare_8pi_normalization.sage
# The bare 8pi (the last residual of the scale-setting, #29 / §12.1.2).  The
# Einstein equation G_munu = 8pi G T_munu carries the factor 8pi.  Is it a free
# O(1) input, or grounded?  Two observations:
#   (1) 8pi = 4pi * 2 -- the 3D Poisson solid angle (4pi, the Newtonian-limit
#       normalization, standard geometry) times the relativistic/trace-reversal
#       factor 2.  The framework GROUNDS the 2: it is the SAME factor of 2 as the
#       gravity=gauge^2 depth-doubling (2 n_e/n_e = 214/107 = 2), the orbit-b trace
#       sigma_1^(b)=2, and the Atkin-Lehner time mirror (§12.1.3, three published
#       readings).  So 8pi = (3D geometry) x (framework factor 2).
#   (2) the Connes spectral-action regulator is NOT free here.  The framework's
#       effective action is Gamma_eff = log zeta_Ihara = sum_k N_Bk u^k / k (§10.1),
#       so the cutoff moments are FIXED: the coefficient of a_{2n}=N_B{2n} is
#       1/(2n) (times u^{2n}).  Hence f(0)/f_2 is determined by the zeta, not chosen.
# Conclusion: with Lambda = m_Pl fixed (§12.1.2), the 8pi grounded as 4pi*2, and the
# regulator fixed by the Ihara zeta, the scale-setting #29 has no remaining free
# parameter -- only standard 3D geometry (the 4pi) sits outside the framework integers.
# Tiers: [identification] for 8pi=4pi*2 and the 2=double-copy; the Ihara regulator is
# the framework's spectral action (§5.5.5, §10.1).  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

n_e = 107; sigma1_b = 2; Z_A = 12; Z_B = 6
pi_f = float(pi)

print("=" * 76)
print(" The bare 8pi: 4pi (3D solid angle) x 2 (the framework's double-copy factor)")
print("=" * 76)

# (1) 8pi = 4pi * 2 and the 2 is the framework factor of 2
print("\n (1) 8pi = 4pi * 2  (Newtonian Poisson solid angle 4pi x relativistic factor 2):")
print("     8*pi = %.6f ;  4*pi = %.6f ;  8pi/4pi = %.4f" % (8*pi_f, 4*pi_f, (8*pi_f)/(4*pi_f)))
print("     the factor 2 is grounded (§12.1.3, three published readings):")
print("       2 = 2*n_e/n_e = %d/%d = %d   (gravity=gauge^2 depth-doubling)" % (2*n_e, n_e, 2*n_e//n_e))
print("       2 = sigma_1^(b) = %d           (orbit-b trace = the 2 graviton polarizations)" % sigma1_b)
print("       2 = Atkin-Lehner time mirror W^2=I (the factor-of-2 / electric-magnetic doubling)")
print("     => 8pi = (3D Poisson 4pi) x (framework factor 2); the 4pi is standard 3D geometry.")

# (2) the Connes regulator is fixed by the Ihara zeta (not a free cutoff)
print("\n (2) the spectral-action regulator is the Ihara zeta, NOT a free cutoff:")
print("     Gamma_eff = log zeta_Ihara = sum_k N_Bk u^k / k   (§10.1)")
print("     => the coefficient (cutoff moment) of a_{2n} = N_B{2n} is 1/(2n):")
for n in [1, 2, 3]:
    print("        a_%d = N_B%d : moment = 1/(2*%d) = %s" % (2*n, 2*n, n, QQ(1)/QQ(2*n)))
f0_over_f2 = (QQ(1)/QQ(4)) / (QQ(1)/QQ(2))
print("     so f(0)/f_2 = (1/4)/(1/2) = %s = Z_B/Z_A (the coordination ratio / critical line)" % f0_over_f2)
print("        check: Z_B/Z_A = %d/%d = %s ; equal ? %s"
      % (Z_B, Z_A, QQ(Z_B)/QQ(Z_A), f0_over_f2 == QQ(Z_B)/QQ(Z_A)))
print("     the regulator is determined by the zeta; the moment ratio is not a free scheme choice.")

# (3) conclusion
print("\n (3) #29 scale-setting -- no remaining free parameter:")
print("     scale     Lambda = m_Pl = m_e*phi^107  (FIXED to 0.03%%, §12.1.2)")
print("     coupling  a_2 = N_B2 = 20  (the EH coefficient, walk count, Ch11 §11.6.8c)")
print("     8pi       = 4pi * 2  (3D geometry x the framework factor 2, §12.1.3)")
print("     regulator = the Ihara zeta (moments 1/(2n), f(0)/f_2 = 1/2 = Z_B/Z_A)")
print("     => the ONLY non-framework-integer left is the 3D Poisson 4pi -- standard geometry,")
print("        not a free parameter. The scale-setting is closed.  [identification]")
print("=" * 76)
