"""Receipt 206: the thesis complex Kerr-Schild shift versus the complex Weyl invariant, 2026-09-10.

Thesis Ch4 eq (kerr-schild-profile) / sec 4.1.6: Psi = 2/(rt + I*cos(th)), rt = r/M, extremal a=m.
Abdelqader-Lake 1412.8757v4 eq (A.2): W1 = I1 + i*I2 = 48*m^2/(r + i*a*cos(th))^6.
Computed here: the exact relation between them at a = m.
"""

from sage.all import *
import json
from pathlib import Path

r, m, th, rt = var('r m th rt', domain='positive')
out = {}

# Abdelqader-Lake complex Weyl invariant, extremal a = m
W1 = 48 * m**2 / (r + I * m * cos(th))**6
# rewrite in rt = r/m
W1_rt = W1.subs(r == rt * m).simplify_full()
out['W1_extremal_in_rt'] = str(W1_rt)

# thesis complex Kerr-Schild shift
Psi = 2 / (rt + I * cos(th))
out['Psi'] = str(Psi)

# claim: Psi^6 = c * W1 with c real, independent of rt and th
ratio = (Psi**6 / W1_rt).simplify_full()
out['Psi6_over_W1'] = str(ratio)
out['ratio_free_of_rt'] = bool(ratio.diff(rt).simplify_full() == 0)
out['ratio_free_of_theta'] = bool(ratio.diff(th).simplify_full() == 0)
out['ratio_is_real'] = bool(ratio.imag_part().simplify_full() == 0)

# thesis real/imaginary parts at the quoted point rt=4, theta=0
Psi_at = Psi.subs(rt == 4, th == 0)
out['Psi_at_rt4_theta0'] = str(Psi_at)
out['Re_Psi_at_rt4_theta0'] = str(Psi_at.real_part().simplify_full())
out['Im_Psi_at_rt4_theta0'] = str(Psi_at.imag_part().simplify_full())

# the framework's quoted 8/17 and -2/17
out['thesis_8_over_17'] = str(QQ(8)/17)
out['thesis_minus_2_over_17'] = str(QQ(-2)/17)

# Q1 (ergosurface detector) and Q2 (horizon detector), Abdelqader-Lake eqs (11),(12)
a = var('a', domain='positive')
Q1 = (r**2 - a**2*cos(th)**2)*(r**2 - 2*m*r + a**2*cos(th)**2) / (m*(r**2 + a**2*cos(th)**2)**(3/2))
Q2 = a**2*sin(th)**2*(r**2 - 2*m*r + a**2) / (m**2*(r**2 + a**2*cos(th)**2))
# horizon at extremal a=m is r=m; check Q2 vanishes there
out['Q2_at_extremal_horizon'] = str(Q2.subs(a == m, r == m).simplify_full())
# ergosurface at theta=pi/2 is r=2m; check Q1 vanishes there
out['Q1_at_equatorial_ergosurface'] = str(Q1.subs(th == pi/2, r == 2*m).simplify_full())

for k, v in out.items():
    print(k, '=', v, flush=True)

Path('_out').mkdir(exist_ok=True)
Path('_out/206_weyl_invariant_vs_kerr_schild_shift.json').write_text(json.dumps(out, indent=2))
