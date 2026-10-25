"""Receipt 208: analytic evaluation of the Kerr ergo-surface total curvature, 2026-09-10.

Target: Pelavas-Neary-Lake gr-qc/0012052v2 eq (19), T_S = 4*pi*sqrt(1-A^2).  Their footnote 2
states no analytical proof is available, only a numerical demonstration to 1 part in 10^18.

Route.  For any ds^2 = E(th)dth^2 + G(th)dph^2 put f = sqrt(G) and use arclength ds = sqrt(E)dth.
Then K = -f''(s)/f and dA = f ds dph, so K dA = -f''(s) ds dph is an exact derivative and
    T = -2*pi*[f'(s)]_ends = 2*pi*( f'(0+) - f'(pi-) ).
Only the two pole limits enter; the bulk integral never has to be done.
Branch handling: roots are taken with sin(th) > 0 on (0,pi), and A is eliminated in favour of
w = sqrt(1-A^2) declared positive, which removes the spurious imaginary branches Sage otherwise
introduces in sqrt(A+1)*sqrt(A-1).
"""

from sage.all import *
import json
from pathlib import Path

th = var('th', domain='real')
w  = var('w',  domain='positive')     # w = sqrt(1 - A^2)
m  = var('m',  domain='positive')
assume(w > 0); assume(w < 1); assume(th > 0); assume(th < pi)
A2 = 1 - w**2

res = {}
outp = Path('_out/208_ergo_total_curvature_analytic.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

# ---- the two lemmas, for a general surface of revolution ----
Ee, Gg = function('Ee')(th), function('Gg')(th)
K_direct = -(1/(2*sqrt(Ee*Gg)))*diff(diff(Gg, th)/sqrt(Ee*Gg), th)
ff  = sqrt(Gg)
fp  = diff(ff, th)/sqrt(Ee)
fpp = diff(fp, th)/sqrt(Ee)
rec('L1_K_equals_minus_fpp_over_f', bool((K_direct + fpp/ff).simplify_full() == 0))
rec('L2_K_dA_is_exact_derivative',
    bool(((-fpp/ff)*sqrt(Ee*Gg) + diff(fp, th)).canonicalize_radical().simplify_full() == 0))

# ---- ergo surface, PNL eq (9)-(10) ----
S_   = sqrt(1 - A2*cos(th)**2)
xth  = 1 + S_
E_S  = 2*m**2*xth/(xth - 1)**2
f_S  = sqrt(2)*m*sin(th)*sqrt(xth + A2*sin(th)**2)
rec('E1_f_S_squared_is_G_S',
    bool((f_S**2 - 2*m**2*sin(th)**2*(xth + A2*sin(th)**2)).simplify_full() == 0))

fp0  = (diff(f_S, th).subs(th == 0)/sqrt(E_S.subs(th == 0))).canonicalize_radical().simplify_full()
fppi = (diff(f_S, th).subs(th == pi)/sqrt(E_S.subs(th == pi))).canonicalize_radical().simplify_full()
rec('E2_fprime_at_0_plus',   str(fp0))
rec('E3_fprime_at_pi_minus', str(fppi))
rec('E4_fprime0_equals_w',      bool((fp0 - w).canonicalize_radical().simplify_full() == 0))
rec('E5_fprimepi_equals_minus_w', bool((fppi + w).canonicalize_radical().simplify_full() == 0))

TS = (2*pi*(fp0 - fppi)).canonicalize_radical().simplify_full()
rec('E6_TS_analytic', str(TS))
rec('E7_TS_equals_4pi_sqrt_1mA2', bool((TS - 4*pi*w).canonicalize_radical().simplify_full() == 0))

# ---- horizon control: same route must return T_H = 4 pi ----
xh   = 1 + w
E_H  = m**2*(xh**2 + A2*cos(th)**2)
f_H  = m*sin(th)*sqrt(2*xh + 2*xh*A2*sin(th)**2/(xh**2 + A2*cos(th)**2))
g0   = (diff(f_H, th).subs(th == 0)/sqrt(E_H.subs(th == 0))).canonicalize_radical().simplify_full()
gpi  = (diff(f_H, th).subs(th == pi)/sqrt(E_H.subs(th == pi))).canonicalize_radical().simplify_full()
TH   = (2*pi*(g0 - gpi)).canonicalize_radical().simplify_full()
rec('H1_TH_analytic', str(TH))
rec('H2_TH_equals_4pi', bool((TH - 4*pi).canonicalize_radical().simplify_full() == 0))

# ---- consistency with receipt 207's quadrature ----
RR = RealField(120)
tab = []
for wv in [sqrt(1 - QQ(1)/25), sqrt(1 - QQ(1)/4), sqrt(1 - QQ(49)/100), sqrt(1 - QQ(81)/100)]:
    tab.append({'A': RR(sqrt(1 - wv**2)).str(digits=6),
                'T_S_analytic': RR(4*pi*wv).str(digits=15)})
rec('C1_values_for_cross_check', tab)
