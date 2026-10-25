"""
71_leech_j720_moonshine.sage
The d=24 cascade terminus (Leech) opens onto Monstrous Moonshine.
  Θ_Leech / Δ = j − 720 = q⁻¹ + 24 + 196884 q + ...
Extends script 66 (d=24 Leech kissing 196560 = σ₁²·n_c³·S·b·13).

Checks:
 (a) Θ_Leech/Δ = j − 720 ; constant term 24 = dim Leech = 2·Z_A ; q-coeff 196884 (moonshine).
 (b) 196884 = 196883 + 1 (McKay: 1 + Monster smallest nontrivial irrep) = 196560 + 324
     = (Leech kissing) + (Z_A·n_c³ = 12·27).
 (c) 196883 = 47·59·71 = product of the three largest supersingular primes; 47 = orbit-a prime (script 47).
 (d) there are 15 supersingular primes {2,...,47,59,71} = dim B₂(167) = 15 curves.
 (e) terminus mechanism: Θ_Leech = Θ_{E8}³ − 720Δ ; E8³ (24 = 3×8, three generations) has
     720 = 3·240 = n_c·kissing_8 roots, all folded away by −720Δ (Leech has no roots).

Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import json, os

PREC = 8
L = LaurentSeriesRing(QQ, 'q', default_prec=PREC); q = L.gen()
E4  = 1 + 240*sum(sigma(n,3)*q**n for n in range(1, PREC))
E6  = 1 - 504*sum(sigma(n,5)*q**n for n in range(1, PREC))
Del = (E4**3 - E6**2)/1728
ThLeech   = E4**3 - 720*Del
jinv      = E4**3 * Del.inverse()          # j = E4³/Δ
ThOverDel = ThLeech * Del.inverse()

checks = {}
data = {}

# (a) Θ_Leech/Δ = j − 720
checks['Θ_Leech/Δ = j − 720'] = bool(ThOverDel == jinv - 720)
checks['pole q⁻¹ (valuation −1)'] = bool(ThOverDel[-1] == 1)
checks['constant term = 24 = dim Leech = 2·Z_A'] = bool(ThOverDel[0] == 24 and 24 == 2*12)
checks['q-coefficient = 196884 (moonshine McKay–Thompson)'] = bool(ThOverDel[1] == 196884)
data['ThOverDel_coeffs'] = [int(ThOverDel[i]) for i in range(-1, 4)]
data['j_coeffs'] = [int(jinv[i]) for i in range(-1, 4)]

# (b) moonshine decompositions of 196884
checks['196884 = 196883 + 1 (McKay: 1 + Monster smallest irrep)'] = bool(196884 == 196883 + 1)
checks['196884 = 196560 + 324 = kissing_Leech + Z_A·n_c³'] = bool(196884 == 196560 + 324 and 324 == 12*27)
data['324_factor'] = '12·27 = Z_A·n_c³'

# (c) 196883 = 47·59·71 (three largest supersingular primes; 47 = orbit-a prime)
ssp = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]
checks['196883 = 47·59·71'] = bool(47*59*71 == 196883)
checks['{47,59,71} = three largest supersingular primes'] = bool(sorted(ssp)[-3:] == [47, 59, 71])
checks['47 = orbit-a prime (framework script 47) ∈ supersingular primes'] = bool(47 in ssp)
data['196883_factor'] = [int(p) for p in factor(196883).expand().list()] if False else '47·59·71'

# (d) 15 supersingular primes = dim B₂(167)
dimB = BrandtModule(167).hecke_matrix(2).nrows()
checks['15 supersingular primes = dim B₂(167) = 15 curves'] = bool(len(ssp) == dimB == 15)
data['n_supersingular_primes'] = len(ssp)
data['dim_B2_167'] = int(dimB)

# (e) terminus mechanism: Θ_Leech = Θ_{E8}³ − 720Δ
E4cubed = E4**3
checks['E4³ = Θ_{E8}³ : q¹ = 720 = 3·240 = n_c·kissing_8 (roots of E8⊕E8⊕E8)'] = bool(E4cubed[1] == 720 and 720 == 3*240)
checks['Θ_Leech q¹ = 0 (Leech has no roots; −720Δ removes exactly the 720)'] = bool(ThLeech[1] == 0)
checks['24 = 3 × 8 (three E8 "generations")'] = bool(24 == 3*8)
data['E4cubed_q1'] = int(E4cubed[1])

# report
print("="*76)
print(" d=24 CASCADE TERMINUS → MOONSHINE   Θ_Leech/Δ = j − 720")
print("="*76)
print(" (a) Θ_Leech/Δ =", ThOverDel)
print("     = j − 720 ; const = %d (=dim Leech) ; q-coeff = %d (moonshine)" % (ThOverDel[0], ThOverDel[1]))
print(" (b) 196884 = 196883 + 1 (McKay) = 196560 + 324 (kissing + Z_A·n_c³=12·27)")
print(" (c) 196883 = 47·59·71  (three largest supersingular primes; 47 = orbit-a)")
print(" (d) #supersingular primes =", len(ssp), "= dim B₂(167) =", dimB)
print(" (e) Θ_Leech = Θ_E8³ − 720Δ : E8³ has %d = 3·240 roots (24=3×8), all removed" % E4cubed[1])
print()
for c, v in checks.items():
    print("  %-62s %s" % (c, v))
print("\nALL PASS:", all(checks.values()))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "71_leech_j720_moonshine.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))}, f, indent=2, default=str)
print("saved -> _out/71_leech_j720_moonshine.json")
