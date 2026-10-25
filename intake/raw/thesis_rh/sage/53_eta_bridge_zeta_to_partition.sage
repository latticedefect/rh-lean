"""
53_eta_bridge_zeta_to_partition.sage
THE MISSING WELD (Tom, 2026-07-01): a single object tying
  zeta(s) = prod_p (1 - p^-s)^-1              MULTIPLICATIVE partition (primes; script 89)
to
  1/prod_n (1 - q^n) = sum_n p(n) q^n         ADDITIVE partition (Euler; scripts 115, 4.3.2)
through the Dedekind eta function and the pentagonal number theorem.

The hinge is eta(tau) = q^{1/24} prod_n (1 - q^n):
  ADDITIVE:        1/prod(1-q^n) = sum p(n) q^n ; prod(1-q^n) = sum_k (-1)^k q^{GP(k)} (pentagonal NT)
  24th power:      eta^24 = Delta  (unique weight-12 cusp form): q * prod(1-q^n)^24 = sum tau(n) q^n
  MULTIPLICATIVE:  L(Delta,s) = sum tau(n)/n^s = prod_p (1 - tau(p) p^-s + p^{11-2s})^-1  (Hecke Euler product)
  ZETA connection: tau(n) = sigma_11(n) mod 691 (Ramanujan congruence);
                   zeta(s) zeta(s-11) = L(E_12, s) = L(Delta,s) + (65520/691) Z_Leech(s),
                   E_12 = Theta_Leech + (65520/691) Delta   (M_12 is 2-dimensional; script 120)

So ETA is the single object: its q-expansion is the additive (pentagonal) partition; its 24th
power is the multiplicative Delta whose Euler product is tied to zeta by the 691 congruence.
HONEST: this is the STRUCTURAL additive<->multiplicative weld -- NOT a zero constraint (the
691-lock is tautological, script 120; RH still needs Weil positivity / the finite->infinite
Euler-product passage, script 89). The jitterbug/Wick = this eta S-transform, geometrically.
CROSS-REF: the 691 ORIGIN (B_12 = -691/2730, F_12 = 144 = Z_A^2 = N_B6, 65520 = 24*2730 =
dim(Leech)*B_12_denom, Rankin-Selberg at 167) is receipt 119 (14_number_theory/sage/); THIS
script adds only the eta^24=Delta PARTITION weld (zeta multiplicative <-> Euler p(n) additive).
DATE: 2026-07-01
"""
from sage.all import *

PREC = 40
Rq = PowerSeriesRing(QQ, 'q', default_prec=PREC); q = Rq.gen()
checks = {}

# ---------- ADDITIVE side: eta's product, pentagonal NT, Euler partition ----------
euler_prod = prod(1 - q**n for n in range(1, PREC))          # prod(1-q^n) = the eta product (no q^{1/24})
# pentagonal number theorem: nonzero coeffs only at generalized pentagonal GP(k)=k(3k-1)/2, value +-1
def gen_pent(n): return any(k*(3*k-1)//2 == n for k in range(-40, 40) if k != 0)
nz = [(n, euler_prod[n]) for n in range(1, PREC) if euler_prod[n] != 0]
checks['pentagonal_NT_exponents'] = bool(all(gen_pent(n) for n, c in nz))
checks['pentagonal_NT_coeffs_pm1'] = bool(all(abs(c) == 1 for n, c in nz))
partition = 1 / euler_prod                                    # 1/prod(1-q^n) = sum p(n) q^n
checks['euler_partition_p(n)'] = bool(all(partition[n] == Partitions(n).cardinality() for n in range(0, 15)))

# ---------- the HINGE: eta^24 = Delta ----------
Delta_from_eta = q * euler_prod**24                           # q * prod(1-q^n)^24
Delta_sage = delta_qexp(PREC)                                 # Sage's Delta = sum tau(n) q^n
checks['eta^24 == Delta'] = bool(Delta_from_eta == Delta_sage)
tau = [Delta_sage[n] for n in range(0, PREC)]                 # tau(0)=0, tau(1)=1, tau(2)=-24, ...
checks['tau(1..5)_correct'] = bool([tau[n] for n in range(1, 6)] == [1, -24, 252, -1472, 4830])

# ---------- MULTIPLICATIVE side: L(Delta,s) Euler product (Hecke relations) ----------
# multiplicativity: tau(mn)=tau(m)tau(n) for gcd(m,n)=1 ; tau(p^2)=tau(p)^2 - p^11
checks['tau_multiplicative_6=2*3'] = bool(tau[6] == tau[2]*tau[3])
checks['tau_multiplicative_15=3*5'] = bool(tau[15] == tau[3]*tau[5])
checks['hecke_tau(4)=tau(2)^2-2^11'] = bool(tau[4] == tau[2]**2 - 2**11)
checks['hecke_tau(9)=tau(3)^2-3^11'] = bool(tau[9] == tau[3]**2 - 3**11)
# the Euler product factor at p reproduces the local coefficients: (1 - tau(p)u + p^11 u^2)^-1
Ru = PowerSeriesRing(QQ, 'u', default_prec=6); u = Ru.gen()
def local_factor(p):
    return (1 - tau[p]*u + p**11*u**2).inverse()             # = sum_k tau(p^k) u^k
checks['euler_local_p2_matches_tau(p^k)'] = bool(all(local_factor(2)[k] == tau[2**k] for k in range(0, 5)))
checks['euler_local_p3_matches_tau(p^k)'] = bool(all(local_factor(3)[k] == tau[3**k] for k in range(0, 4)))

# ---------- the ZETA connection: 691 congruence + E_12 = zeta(s)zeta(s-11) ----------
checks['ramanujan_691: tau(n)=sigma_11(n) mod 691'] = bool(
    all((tau[n] - sigma(n, 11)) % 691 == 0 for n in range(1, PREC)))
# E_12 = 1 + (65520/691) sum sigma_11(n) q^n  (its L-function is zeta(s)zeta(s-11))
E12 = eisenstein_series_qexp(12, PREC, normalization='constant')
checks['E12_coeff_is_65520/691*sigma11'] = bool(
    all(E12[n] == QQ(65520)/QQ(691) * sigma(n, 11) for n in range(1, 15)))
# Theta_Leech = E_12 - (65520/691) Delta  (rootless: q^1 coefficient 0; q^2 coefficient 196560)
Theta_Leech = E12 - QQ(65520)/QQ(691) * Delta_sage
checks['Theta_Leech_rootless_q1=0'] = bool(Theta_Leech[1] == 0)
checks['Theta_Leech_kissing_196560'] = bool(Theta_Leech[2] == 196560)

print("THE ETA BRIDGE: additive (pentagonal partition) <-> multiplicative (Euler product / zeta)")
print("=" * 74)
print("ADDITIVE : prod(1-q^n) pentagonal exponents:", [n for n, c in nz][:8], "...")
print("           1/prod(1-q^n) = p(n):", [int(partition[n]) for n in range(0, 10)])
print("HINGE    : eta^24 = Delta ; tau(n):", tau[1:8])
print("MULT.    : L(Delta,s) = prod_p (1 - tau(p) p^-s + p^11 p^-2s)^-1  (Hecke)")
print("ZETA     : tau(n) = sigma_11(n) mod 691 ; E_12 <-> zeta(s)zeta(s-11) ; Theta_Leech kissing =",
      int(Theta_Leech[2]))
print()
for c, v in checks.items():
    print("  %-42s %s" % (c, v))
print("\nALL PASS:", all(checks.values()))
print("\nHONEST: this welds the two PARTITION functions (structural additive<->multiplicative via")
print("eta / pentagonal NT / eta^24=Delta / 691). It is NOT a zero-constraint: the 691-lock is")
print("tautological (script 120) and RH still needs Weil positivity (script 89). The jitterbug =")
print("the Wick rotation = the eta S-transform tau->-1/tau IS this bridge, realized geometrically.")

import json, os
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "53_eta_bridge_zeta_to_partition.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "tau_1_7": [int(t) for t in tau[1:8]],
               "p_n_0_9": [int(partition[n]) for n in range(0, 10)],
               "leech_kissing": int(Theta_Leech[2]),
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=str)
print("\nsaved -> _out/53_eta_bridge_zeta_to_partition.json")
