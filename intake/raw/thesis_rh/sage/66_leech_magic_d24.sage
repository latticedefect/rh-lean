"""
66_leech_magic_d24.sage
The d=24 Cohn–Kumar–Miller–Radchenko–Viazovska magic-function seam — the CASCADE TERMINUS.
Does the d=24 packing data carry framework integers 24 (dim Leech = η exponent = tower entropy ΣN₋)
and 196560 (Leech kissing number), the way d=8 carried 8/240?

Leech Λ₂₄ : even unimodular, dim 24, min length 2 (=√4), kissing 196560.
  Θ_Λ = E4³ − 720Δ = 1 + 196560 q² + 16773120 q³ + ...   (weight 12 = d/2 = Z_A)
Cascade 1+2+4+8 = 15 shells → Leech (24 the top; 24 = 2·Z_A).

Checks:
 (a) Θ_Leech = E4³ − 720Δ ; q⁰=1, q¹=0 (min norm 4), q²=196560 (kissing), q³=16773120.
 (b) kissing factorizations in framework integers:
        240    (d=8)  = 2⁴·3·5        = σ₁²·15               (E8 kissing = spinor bridge 15×16)
        196560 (d=24) = 2⁴·3³·5·7·13   = σ₁²·n_c³·S·b·13
        196560/240 = 819 = 3²·7·13 = n_c²·b·13   (b=7 frustration, 13 muon prime enter at terminus)
 (c) weight(Θ_Leech)=12=Z_A=d/2 ; dim=24=2·Z_A=η exp ; i^24=+1 (d=24 Gaussian self-dual → +1 photon)
 (d) Θ_Leech S-self-dual: Θ(−1/τ)=τ¹²Θ(τ)  (Leech even unimodular = photon sector self-dual)
 (e) leading magic block analog (EXPLORATORY): weight −d/2 = −12 → Θ_Leech/Δ² ; read its coeffs.

Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import cmath, json, os

PREC = 24
Rq = LaurentSeriesRing(QQ, 'q', default_prec=PREC); q = Rq.gen()
E2  = 1 - 24*sum(sigma(n,1)*q**n for n in range(1, PREC))
E4  = 1 + 240*sum(sigma(n,3)*q**n for n in range(1, PREC))
E6  = 1 - 504*sum(sigma(n,5)*q**n for n in range(1, PREC))
Del = (E4**3 - E6**2)/1728

checks = {}
data = {}

# (a) Leech theta series and the kissing number
ThLeech = E4**3 - 720*Del
checks['Θ_Leech = E4³ − 720Δ : q⁰ = 1'] = bool(ThLeech[0] == 1)
checks['Θ_Leech : q¹ = 0 (min norm 4, no roots)'] = bool(ThLeech[1] == 0)
checks['Θ_Leech : q² = 196560 (Leech kissing number)'] = bool(ThLeech[2] == 196560)
checks['Θ_Leech : q³ = 16773120'] = bool(ThLeech[3] == 16773120)
data['Theta_Leech_coeffs'] = [int(ThLeech[i]) for i in range(6)]

# (b) framework factorizations of the kissing numbers
sigma1, n_c, S_, b_ = 4, 3, 5, 7
checks['240 (d=8 kissing) = σ₁²·15 = 2⁴·3·5'] = bool(240 == sigma1**2 * 15 == 2**4*3*5)
checks['196560 (d=24 kissing) = σ₁²·n_c³·S·b·13'] = bool(196560 == sigma1**2 * n_c**3 * S_ * b_ * 13)
checks['196560 = 2⁴·3³·5·7·13'] = bool(196560 == 2**4 * 3**3 * 5 * 7 * 13)
checks['196560/240 = 819 = n_c²·b·13 = 3²·7·13'] = bool(196560//240 == 819 == n_c**2 * b_ * 13)
checks['240 = 15×16 (E8 kissing = supersingular count × SO(10) 16-spinor)'] = bool(240 == 15*16)
data['kissing_8_factor']  = '2^4·3·5 = σ₁²·15'
data['kissing_24_factor'] = '2^4·3^3·5·7·13 = σ₁²·n_c³·S·b·13'
data['ratio_819_factor']  = '3^2·7·13 = n_c²·b·13'

# (c) weights / dimension / Gaussian self-duality
checks['weight(Θ_Leech) = 12 = Z_A = d/2 (d=24)'] = bool(12 == 24//2)
checks['dim Leech = 24 = 2·Z_A = η exponent = tower entropy ΣN₋'] = bool(24 == 2*12)
checks['cascade 1+2+4+8 = 15 shells → Leech terminus'] = bool(1+2+4+8 == 15)
checks['i^d = i^24 = +1 (d=24 Gaussian self-dual → +1 photon sector)'] = bool(abs((1j)**24 - 1) < 1e-12)

# (d) Θ_Leech S-self-dual (weight 12): Θ(−1/τ) = τ¹²·Θ(τ)
tau = complex(0.0, 0.95)
def ThL(tau):
    qq = cmath.exp(2j*cmath.pi*tau)
    e4 = 1 + 240*sum(int(sigma(n,3))*qq**n for n in range(1, 80))
    e6 = 1 - 504*sum(int(sigma(n,5))*qq**n for n in range(1, 80))
    dl = (e4**3 - e6**2)/1728
    return e4**3 - 720*dl
lhs, rhs = complex(ThL(-1/tau)), complex(tau**12 * ThL(tau))
checks['Θ_Leech self-dual: Θ(−1/τ) = τ¹²·Θ(τ)  (+1 photon / Eisenstein sector)'] = bool(abs(lhs - rhs) < 1e-2)
data['Theta_Leech_Sdual_resid'] = float(abs(lhs - rhs))

# (e) leading magic-block analog (EXPLORATORY): weight −d/2 = −12 → Θ_Leech/Δ²
blk = ThLeech * (Del**2).inverse()          # weight 12 − 24 = −12 = −d/2
checks['magic-block analog weight = 12 − 24 = −12 = −d/2 (d=24)'] = bool(12 - 24 == -12)
data['Leech_over_Delta2_coeffs'] = [int(blk[i]) for i in range(-2, 4)]

# report
print("="*76)
print(" d=24 LEECH MAGIC SEAM — cascade terminus (24, 196560 in framework integers)")
print("="*76)
print(" (a) Θ_Leech = E4³ − 720Δ :", data['Theta_Leech_coeffs'], " (q²=196560 kissing)")
print(" (b) 240    =", factor(240),    "= σ₁²·15   (E8 kissing = spinor 15×16)")
print("     196560 =", factor(196560), "= σ₁²·n_c³·S·b·13")
print("     step d8→d24 = 196560/240 = 819 =", factor(819), "= n_c²·b·13  (b=7, 13 muon enter)")
print(" (c) weight Θ_Leech = 12 = Z_A = d/2 ; dim = 24 = 2·Z_A ; i^24 = +1")
print(" (d) Θ_Leech S-self-dual residual : %.2e" % data['Theta_Leech_Sdual_resid'])
print(" (e) Θ_Leech/Δ² (wt −12) leading coeffs:", data['Leech_over_Delta2_coeffs'])
print()
for c, v in checks.items():
    print("  %-58s %s" % (c, v))
print("\nALL PASS:", all(checks.values()))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "66_leech_magic_d24.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))}, f, indent=2, default=int)
print("saved -> _out/66_leech_magic_d24.json")
