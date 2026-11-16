# Writes DiagModes.lean: per mode k = 1..16, delta_k <= dEntry k, from DiagLemmas and KValues (exact Fractions).
import os, sys
from fractions import Fraction as F
from math import floor, factorial
HERE = os.path.dirname(os.path.abspath(__file__))
PI_LO = F(314159265358979323846, 10**20); PI_HI = F(314159265358979323847, 10**20)
PI12 = F(314159265358, 10**11)
LOG2_LO = F(34657359027997265407, 5 * 10**19); LOG2_HI = F(69314718055994530943, 10**20)
LOG3_HI = F(109861228866810969141, 10**20)
LOG32_LO = sum(2 * F(1, 2 * j + 1) * F(1, 5) ** (2 * j + 1) for j in range(12))
LOG3LO = F(floor((LOG2_LO + LOG32_LO) * 10**20), 10**20)
S3LO, S3HI = F(57735026918962576450, 10**20), F(14433756729740644113, 25 * 10**18)
S2LO, S2HI = F(70710678118654752440, 10**20), F(70710678118654752441, 10**20)
SLO, SHI = LOG2_LO * S2LO, LOG2_HI * S2HI
RLO, RHI = LOG2_LO / LOG3_HI, LOG2_HI / LOG3LO
MC = 13
def a(m): return 2 * F(m) + F(1, 2)
def cosT(M, x): return sum((-1) ** m * x ** (2 * m) / factorial(2 * m) for m in range(M))
def rdown(x, d=10**16): return F(floor(x * d), d)
def rup(x, d=10**16): return -rdown(-x, d)
def q(x): return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
# kappa data
import subprocess
out = subprocess.run([sys.executable, os.path.join(HERE, "gen_kvalues.py")], capture_output=True, text=True).stdout
KAP = {}
for l in out.split("\n"):
    if l.startswith("-- k0lo"): K0LO = F(l.split()[3])
    if l.startswith("-- k="):
        p = l.split(); KAP[int(p[1][2:-1])] = F(p[5]) + F(p[7])
rows = []
for k in range(1, 17):
    even = k % 2 == 0
    WLO, WHI = (PI_LO * k / LOG3_HI) ** 2, (PI_HI * k / LOG3LO) ** 2
    kap = K0LO + KAP[k]
    if even:
        ser = rdown(sum(S3LO * F(1, 9) ** m * a(m) / (a(m) ** 2 + WHI) for m in range(8)))
        pole = rdown(4 * S3LO / (1 + 4 * WHI))
    else:
        ser = rdown(-(sum(S3HI * F(1, 9) ** m * a(m) / (a(m) ** 2 + WLO) for m in range(8)) + S3HI * F(1, 9) ** 8 * F(9, 8) / a(8)))
        pole = rdown(-(4 * S3HI / (1 + 4 * WLO)))
    j = round(float(k * RLO) / 2)
    clo, chi = k * RLO - 2 * j, k * RHI - 2 * j
    sign = 1 if clo > 0 else -1
    cs = rdown(min(abs(clo), abs(chi)), 10**12)
    x = PI12 * cs
    chq = rup(cosT(MC, x) + 2 * x ** (2 * MC) / factorial(2 * MC))
    prime = rdown(-SHI * chq) if chq >= 0 else rdown(-SLO * chq)
    delta = rdown(kap / 2 + ser + pole + prime, 10**15)
    rows.append(dict(k=k, even=even, ser=ser, pole=pole, j=j, sign=sign, cs=cs, chq=chq, prime=prime, delta=delta, kap=kap))
hdr = open(os.path.join(HERE, "DiagModes_header.lean"), encoding="utf-8").read()
hdr = hdr.replace("LOG3LO_VAL", f"{LOG3LO.numerator} / {LOG3LO.denominator}")
body = []
for r in rows:
    k = r["k"]
    par = f"(⟨{k // 2}, by norm_num⟩ : Even ({k} : ℤ))" if r["even"] else f"(⟨{k // 2}, by norm_num⟩ : Odd ({k} : ℤ))"
    if r["even"]:
        serh = (f"  have hser := series_ge_even {par} (s := (57735026918962576450 / 100000000000000000000 : ℝ)) (W := ((314159265358979323847 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (LOG3LO : ℝ)) ^ 2)\n"
                f"    (by norm_num) inv_sqrt3_ge (om_sq {k} (by norm_num)).2 8\n"
                f"  have hpol := pole_ge_even' {par} (s := (57735026918962576450 / 100000000000000000000 : ℝ)) (W := ((314159265358979323847 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (LOG3LO : ℝ)) ^ 2)\n"
                f"    (by norm_num) inv_sqrt3_ge (om_sq {k} (by norm_num)).2\n")
    else:
        serh = (f"  have hser := series_ge_odd {par} (s := (14433756729740644113 / 25000000000000000000 : ℝ)) (W := ((314159265358979323846 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (109861228866810969141 / 100000000000000000000)) ^ 2)\n"
                f"    inv_sqrt3_le (by positivity) (om_sq {k} (by norm_num)).1 8\n"
                f"  have hpol := pole_ge_odd' {par} (s := (14433756729740644113 / 25000000000000000000 : ℝ)) (W := ((314159265358979323846 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (109861228866810969141 / 100000000000000000000)) ^ 2)\n"
                f"    inv_sqrt3_le (by positivity) (om_sq {k} (by norm_num)).1\n")
    if r["sign"] == 1:
        rx = (f"  have hx1 : {q(r['cs'])} ≤ (({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ) := by\n"
              f"    push_cast; unfold LOG3LO at hr; norm_num at hr ⊢; nlinarith [hr.1]\n"
              f"  have hx2 : (({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ) ≤ 1 := by\n"
              f"    push_cast; unfold LOG3LO at hr; norm_num at hr ⊢; nlinarith [hr.2]\n"
              f"  have hlo : {q(r['cs'])} ≤ |(({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ)| := by\n"
              f"    rw [abs_of_nonneg (by linarith)]; exact hx1\n"
              f"  have hhi : |(({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ)| ≤ 1 := by\n"
              f"    rw [abs_of_nonneg (by linarith)]; exact hx2\n")
    else:
        rx = (f"  have hx1 : (({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ) ≤ -{q(r['cs'])} := by\n"
              f"    push_cast; unfold LOG3LO at hr; norm_num at hr ⊢; nlinarith [hr.2]\n"
              f"  have hx2 : -1 ≤ (({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ) := by\n"
              f"    push_cast; unfold LOG3LO at hr; norm_num at hr ⊢; nlinarith [hr.1]\n"
              f"  have hlo : {q(r['cs'])} ≤ |(({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ)| := by\n"
              f"    rw [abs_of_neg (by linarith)]; linarith\n"
              f"  have hhi : |(({k} : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - 2 * (({r['j']} : ℤ) : ℝ)| ≤ 1 := by\n"
              f"    rw [abs_of_neg (by linarith)]; linarith\n")
    primeh = (f"  have hcos := cos_mode_le {k} ({r['j']} : ℤ) (c := {q(r['cs'])}) (π₀ := (314159265358 / 100000000000 : ℝ))\n"
              f"    (by norm_num) (by norm_num) pi12_le hlo hhi {MC} (by norm_num)\n"
              f"  have hcv : cosT {MC} ((314159265358 / 100000000000 : ℝ) * {q(r['cs'])}) + 2 * (((314159265358 / 100000000000 : ℝ) * {q(r['cs'])}) ^ (2 * {MC}) / ((2 * {MC}).factorial : ℝ)) ≤ {q(r['chq'])} := by\n"
              f"    norm_num [cosT, Finset.sum_range_succ, Nat.factorial]\n")
    if r["chq"] >= 0:
        primeh += (f"  have hS := S_bounds\n"
                   f"  have hprime : {q(r['prime'])} ≤ -(Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3)) := by\n"
                   f"    rw [ecos] at hcos\n"
                   f"    have hc' : Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3) ≤ {q(r['chq'])} := le_trans hcos hcv\n"
                   f"    have hS0 : 0 ≤ Real.log 2 / Real.sqrt 2 := by positivity\n"
                   f"    have h1 : Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3) ≤ Real.log 2 / Real.sqrt 2 * {q(r['chq'])} := mul_le_mul_of_nonneg_left hc' hS0\n"
                   f"    have h2 : Real.log 2 / Real.sqrt 2 * {q(r['chq'])} ≤ ((69314718055994530943 / 100000000000000000000 : ℝ) * (70710678118654752441 / 100000000000000000000)) * {q(r['chq'])} := mul_le_mul_of_nonneg_right hS.2 (by norm_num)\n"
                   f"    norm_num at h1 h2 ⊢; linarith\n")
    else:
        primeh += (f"  have hS := S_bounds\n"
                   f"  have hprime : {q(r['prime'])} ≤ -(Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3)) := by\n"
                   f"    rw [ecos] at hcos\n"
                   f"    have hc' : Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3) ≤ {q(r['chq'])} := le_trans hcos hcv\n"
                   f"    have hS0 : 0 ≤ Real.log 2 / Real.sqrt 2 := by positivity\n"
                   f"    have h1 : Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3) ≤ Real.log 2 / Real.sqrt 2 * {q(r['chq'])} := mul_le_mul_of_nonneg_left hc' hS0\n"
                   f"    have h2 : Real.log 2 / Real.sqrt 2 * {q(r['chq'])} ≤ ((34657359027997265407 / 50000000000000000000 : ℝ) * (70710678118654752440 / 100000000000000000000)) * {q(r['chq'])} := mul_le_mul_of_nonpos_right hS.1 (by norm_num)\n"
                   f"    norm_num at h1 h2 ⊢; linarith\n")
    thm = (f"/-- The diagonal entry of mode `{k}` at level 3 from below. -/\n"
           f"theorem diag_ge_{k} : {q(r['delta'])} ≤ dEntry {k} := by\n"
           f"  rw [dEntry_eq]\n"
           f"  have hκ := archKernel_mode_ge {k} (by decide)\n"
           f"  have ek : ((({k} : ℕ) : ℝ)) = ((({k} : ℤ) : ℝ)) := by norm_num\n"
           f"  have ecos : Real.pi * (({k} : ℕ) : ℝ) * Real.log 2 / Real.log 3 = Real.pi * (({k} : ℤ) : ℝ) * Real.log 2 / Real.log 3 := by rw [ek]\n"
           f"  rw [ek] at hκ\n"
           f"  simp only [hTab, rTab, K0LO] at hκ\n"
           f""
           f"  have hr := r_bounds\n"
           + serh + rx + primeh +
           f"  have hsv : {q(r['ser'])} ≤ " + ("" if r["even"] else "-(") + f"∑ m ∈ Finset.range 8, {'(57735026918962576450 / 100000000000000000000 : ℝ)' if r['even'] else '(14433756729740644113 / 25000000000000000000 : ℝ)'} * (1 / 9) ^ m * aE m / (aE m ^ 2 + " +
           (f"((314159265358979323847 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (LOG3LO : ℝ)) ^ 2)" if r["even"] else f"((314159265358979323846 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (109861228866810969141 / 100000000000000000000)) ^ 2)") +
           ("" if r["even"] else f" + (14433756729740644113 / 25000000000000000000 : ℝ) * (1 / 9) ^ 8 * (9 / 8) / aE 8)") + " := by\n"
           f"    norm_num [LOG3LO, aE, Finset.sum_range_succ]\n"
           f"  have hpv : {q(r['pole'])} ≤ " + (f"4 * (57735026918962576450 / 100000000000000000000 : ℝ) / (1 + 4 * ((314159265358979323847 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (LOG3LO : ℝ)) ^ 2)" if r["even"]
                                            else f"-(4 * (14433756729740644113 / 25000000000000000000 : ℝ) / (1 + 4 * ((314159265358979323846 / 100000000000000000000 : ℝ) * ({k} : ℤ) / (109861228866810969141 / 100000000000000000000)) ^ 2))") + " := by\n"
           f"    norm_num [LOG3LO]\n"
           f"  push_cast at hκ hser hpol hprime hsv hpv ⊢\n  linarith\n")
    body.append(thm)
open(os.path.join(HERE, "DiagModes.lean"), "w", encoding="utf-8").write(hdr + "\n" + "\n".join(body) + "\nend RH.OddThree\n\n" +
    "\n".join(f"#print axioms RH.OddThree.diag_ge_{r['k']}" for r in rows) + "\n")
for r in rows: print(r["k"], float(r["delta"]), "chq", float(r["chq"]))
