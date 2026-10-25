"""Receipt 207: independent verification of Abdelqader-Lake 1412.8757v4 and
Pelavas-Neary-Lake gr-qc/0012052v2, 2026-09-10.

Starts from the Kerr metric and W1 = 48 m^2/(r + i a cos th)^6 only.
Derives I5, I6, I7 by raising indices with the Kerr inverse metric, builds Q1, Q2, Q3
from their definitions (8)-(10), and compares with the paper's closed forms (11), (12), (A.11).
Then checks the ergo-surface metric (9): conical deficit, total curvature, area series.
"""

from sage.all import *
import json, time
from pathlib import Path

t0 = time.time()
res = {}
outp = Path('_out/207_queens_invariants_independent_check.json')
Path('_out').mkdir(exist_ok=True)

def rec(name, val):
    res[name] = val
    print(('PASS ' if val is True else 'FAIL ' if val is False else '     ') + name + ' = ' + str(val),
          flush=True)
    outp.write_text(json.dumps(res, indent=2))

r, th = var('r th', domain='real')
m, a = var('m a', domain='positive')

Sig = r**2 + a**2*cos(th)**2
Del = r**2 - 2*m*r + a**2
z   = r + I*a*cos(th)

# ---- block A: the complex Weyl invariant and its real/imaginary parts ----
W1 = 48*m**2/z**6
I1 = W1.real_part().simplify_full()
I2 = W1.imag_part().simplify_full()

# known closed-form Kretschmann of Kerr (independent literature value)
K_lit = 48*m**2*(r**6 - 15*r**4*(a*cos(th))**2 + 15*r**2*(a*cos(th))**4 - (a*cos(th))**6)/Sig**6
rec('A1_I1_equals_literature_kretschmann', bool((I1 - K_lit).simplify_full() == 0))

# paper eq (A.12): I1^2 + I2^2 = 2^8 3^4 m^4 / Sig^6
mod2 = (I1**2 + I2**2).simplify_full()
rec('A2_modulus_equals_A12', bool((mod2 - 2**8*3**2*m**4/Sig**6).simplify_full() == 0))
rec('A2b_2p8_3p2_equals_48sq', bool(2**8*3**2 == 48**2))
print('  [A done %.1fs]' % (time.time()-t0), flush=True)

# ---- block B: I5, I6, I7 from the Kerr inverse metric ----
# I1, I2 depend on r, th only; g^{rr} = Del/Sig, g^{th th} = 1/Sig
def ip(f, g_):
    return ((Del/Sig)*diff(f, r)*diff(g_, r) + (1/Sig)*diff(f, th)*diff(g_, th)).simplify_full()

I5 = ip(I1, I1)   # k.k with k = -grad I1  (sign squares away)
I6 = ip(I2, I2)
I7 = ip(I1, I2)
print('  [B contractions %.1fs]' % (time.time()-t0), flush=True)

# ---- block C: Q1, Q2, Q3 from definitions (8)-(10) vs closed forms (11),(12),(A.11) ----
den = (I1**2 + I2**2)
Q1_def = ((I1**2 - I2**2)*(I5 - I6) + 4*I1*I2*I7)/(3*sqrt(3)*den**(9/4))
Q2_def = (I5*I6 - I7**2)/(27*den**(5/2))
Q3_def = (I5 + I6)/(6*sqrt(3)*den**(5/4))

Q1_paper = (r**2 - a**2*cos(th)**2)*(r**2 - 2*m*r + a**2*cos(th)**2)/(m*Sig**(3/2))
Q2_paper = a**2*sin(th)**2*(r**2 - 2*m*r + a**2)/(m**2*Sig)
Q3_paper = (r**2 - 2*m*r + 2*a**2 - a**2*cos(th)**2)/(2*m*sqrt(Sig))

def agree(u, v, name):
    d = (u - v).simplify_full()
    ok = bool(d == 0)
    if not ok:   # numerical fallback at random admissible points
        errs = []
        for _ in range(6):
            sub = {m: QQ(1), a: QQ(7)/10, r: QQ(3) + QQ(randint(1,9))/10,
                   th: QQ(randint(1,20))/10}
            errs.append(abs(RealField(200)((u-v).subs(sub))))
        ok = max(errs) < RealField(200)(1e-40)
        rec(name + '_max_numeric_residual', max(errs).str(digits=6))
    rec(name, ok)

agree(Q1_def, Q1_paper, 'C1_Q1_definition_equals_eq11')
agree(Q2_def, Q2_paper, 'C2_Q2_definition_equals_eq12')
agree(Q3_def, Q3_paper, 'C3_Q3_definition_equals_eqA11')
print('  [C done %.1fs]' % (time.time()-t0), flush=True)

# ---- block D: the detectors vanish on the right surfaces, general spin ----
r_ergo = m + sqrt(m**2 - a**2*cos(th)**2)
r_hor  = m + sqrt(m**2 - a**2)
rec('D1_Q1_vanishes_on_ergosurface_general_a',
    bool(Q1_paper.subs(r == r_ergo).simplify_full() == 0))
rec('D2_Q2_vanishes_on_horizon_general_a',
    bool(Q2_paper.subs(r == r_hor).simplify_full() == 0))
# sign behaviour, numerically, at a/m = 0.7
RR200 = RealField(200)
sub0 = {m: QQ(1), a: QQ(7)/10, th: QQ(1)}
re_num = RR200(r_ergo.subs(sub0)); rh_num = RR200(r_hor.subs(sub0))
rec('D3_ergo_radius_at_a0p7_th1', re_num.str(digits=20))
rec('D4_horizon_radius_at_a0p7', rh_num.str(digits=20))
rec('D5_Q1_positive_outside_ergo',
    bool(RR200(Q1_paper.subs(sub0).subs(r == re_num + QQ(1)/10)) > 0))
rec('D6_Q1_negative_inside_ergo',
    bool(RR200(Q1_paper.subs(sub0).subs(r == re_num - QQ(1)/100)) < 0))
rec('D7_Q2_positive_outside_horizon',
    bool(RR200(Q2_paper.subs(sub0).subs(r == rh_num + QQ(1)/10)) > 0))
rec('D8_Q2_negative_inside_horizon',
    bool(RR200(Q2_paper.subs(sub0).subs(r == rh_num - QQ(1)/100)) < 0))
print('  [D done %.1fs]' % (time.time()-t0), flush=True)

# ---- block E: the thesis Kerr-Schild shift versus W1, at extremality ----
rt = var('rt', domain='positive')
Psi = 2/(rt + I*cos(th))
W1_ext = (48*m**2/(rt*m + I*m*cos(th))**6).simplify_full()
ratio = (Psi**6/W1_ext).simplify_full()
rec('E1_Psi6_over_W1', str(ratio))
rec('E2_ratio_independent_of_rt', bool(ratio.diff(rt).simplify_full() == 0))
rec('E3_ratio_independent_of_theta', bool(ratio.diff(th).simplify_full() == 0))
rec('E4_ratio_is_real', bool(ratio.imag_part().simplify_full() == 0))
p40 = Psi.subs(rt == 4, th == 0)
rec('E5_Psi_at_rt4_theta0_real', str(p40.real_part().simplify_full()))
rec('E6_Psi_at_rt4_theta0_imag', str(p40.imag_part().simplify_full()))
rec('E7_matches_thesis_8_17_and_m2_17',
    bool(p40.real_part().simplify_full() == QQ(8)/17 and
         p40.imag_part().simplify_full() == QQ(-2)/17))
print('  [E done %.1fs]' % (time.time()-t0), flush=True)

# ---- block F: ergo surface metric (9) - deficit, total curvature, area ----
A = var('A', domain='positive')
xth = 1 + sqrt(1 - A**2*cos(th)**2)
E_S = 2*m**2*xth/(xth - 1)**2
G_S = 2*m**2*sin(th)**2*(xth + A**2*sin(th)**2)

# conical deficit: proper radius rho = sqrt(E_S(0))*th, compare G_S -> (1-d/2pi)^2 rho^2
E0 = E_S.subs(th == 0).simplify_full()
lead = (G_S/th**2).limit(th=0).simplify_full()
factor2 = (lead/E0).simplify_full()          # = (1 - delta/2pi)^2
rec('F1_deficit_factor_squared', str(factor2))
rec('F2_deficit_is_2pi_1_minus_sqrt_1mA2',
    bool((factor2 - (1 - A**2)).simplify_full() == 0))

# Gauss curvature of ds^2 = E dth^2 + G dph^2, both functions of th
def gauss_K(Ee, Gg):
    return (-(1/(2*sqrt(Ee*Gg)))*diff(diff(Gg, th)/sqrt(Ee*Gg), th)).simplify_full()

KS = gauss_K(E_S, G_S)
print('  [F curvature built %.1fs]' % (time.time()-t0), flush=True)

# T_S = 2*pi * int_0^pi K sqrt(E G) dth ; compare 4 pi sqrt(1-A^2)
for Aval in [QQ(1)/5, QQ(1)/2, QQ(7)/10, QQ(9)/10]:
    integrand = (KS*sqrt(E_S*G_S)).subs(m == 1, A == Aval)
    f = fast_callable(integrand, vars=[th], domain=RDF)
    val, err = numerical_integral(f, 1e-9, float(pi) - 1e-9, max_points=4000)
    TS = 2*float(pi)*val
    target = 4*float(pi)*float(sqrt(1 - Aval**2))
    rec('F3_TS_A_%s' % str(Aval).replace('/', '_'),
        {'computed': RR200(TS).str(digits=12), 'target_4pi_sqrt_1mA2': RR200(target).str(digits=12),
         'abs_diff': RR200(abs(TS - target)).str(digits=6),
         'agrees_1e-8': bool(abs(TS - target) < 1e-8)})

# area series of the ergo surface: A_S = 2 pi int_0^pi sqrt(E G) dth
ser = []
for Aval in [QQ(1)/10, QQ(1)/5, QQ(3)/10]:
    f = fast_callable(sqrt(E_S*G_S).subs(m == 1, A == Aval), vars=[th], domain=RDF)
    val, err = numerical_integral(f, 0, float(pi), max_points=4000)
    AS = 2*float(pi)*val
    approx = float(pi)*(16 + 4*Aval**2 + QQ(3)/5*Aval**4 + QQ(33)/70*Aval**6 + QQ(191)/720*Aval**8)
    ser.append({'A': str(Aval), 'A_S_numeric': RR200(AS).str(digits=12),
                'paper_series_to_A8': RR200(approx).str(digits=12),
                'abs_diff': RR200(abs(AS - approx)).str(digits=6)})
rec('F4_area_series_check', ser)

# horizon area exact
AH = 8*pi*m**2*(1 + sqrt(1 - A**2))
tay = AH.subs(m == 1).taylor(A, 0, 8).expand()
coeffs = {k: tay.coefficient(A, k).simplify_full() for k in [0, 2, 4, 6, 8]}
rec('F5_AH_taylor_coefficients', {str(k): str(v) for k, v in coeffs.items()})
rec('F5b_AH_matches_exact_expansion',
    bool(coeffs[0] == 16*pi and coeffs[2] == -4*pi and coeffs[4] == -pi
         and coeffs[6] == -pi/2 and coeffs[8] == -5*pi/16))
rec('F5c_AH_is_standard_kerr_horizon_area',
    bool((AH - 8*pi*m*(m + sqrt(m**2 - (A*m)**2))).canonicalize_radical().simplify_full() == 0))
print('  [F done %.1fs]' % (time.time()-t0), flush=True)

# ---- block G: the golden split ----
phi = (1 + sqrt(5))/2
Ag = sqrt(1/phi)
rec('G1_A_golden_numeric', RR200(Ag).str(digits=20))
rec('G2_sqrt_1_minus_Ag2_is_inv_phi', bool((sqrt(1 - Ag**2) - 1/phi).simplify_full() == 0))
rec('G3_TS_over_4pi_is_inv_phi', bool((sqrt(1 - Ag**2) - 1/phi).simplify_full() == 0))
rec('G4_deficit_over_2pi_is_inv_phi2', bool((1 - sqrt(1 - Ag**2) - 1/phi**2).simplify_full() == 0))
rec('G5_golden_closure', bool((1/phi + 1/phi**2 - 1).simplify_full() == 0))

rec('elapsed_seconds', RR200(time.time() - t0).str(digits=6))
