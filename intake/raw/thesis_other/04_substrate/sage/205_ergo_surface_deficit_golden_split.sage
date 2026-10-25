"""Receipt 205: Kerr ergo-surface total curvature / conical deficit split, 2026-09-10.

Source identities from Pelavas-Neary-Lake gr-qc/0012052v2 eqs (19), (22):
  T_S = 4*pi*sqrt(1-A^2),  delta = 2*pi*(1 - sqrt(1-A^2)),  A = a/m.
Computed here: the spin at which the Gauss-Bonnet 4*pi splits in golden ratio.
"""

from sage.all import *
import json
from pathlib import Path

A = var('A')
phi = (1 + sqrt(5)) / 2
out = {}

T_S = 4 * pi * sqrt(1 - A**2)
delta = 2 * pi * (1 - sqrt(1 - A**2))

# Gauss-Bonnet closes for every A
gb = (T_S + 2 * delta).simplify_full()
out['gauss_bonnet_sum'] = str(gb)
out['gauss_bonnet_is_4pi'] = bool(gb == 4 * pi)

# extremal limit
out['T_S_at_A1'] = str(T_S.subs(A == 1))
out['delta_at_A1_over_2pi'] = str((delta.subs(A == 1) / (2 * pi)).simplify_full())

# golden split: solve sqrt(1-A^2) = 1/phi
Ag = sqrt(1 / phi)
out['A_golden'] = str(Ag)
out['A_golden_numeric'] = RealField(80)(Ag).str(digits=20)
out['sqrt_1_minus_Ag2'] = str((sqrt(1 - Ag**2)).simplify_full())
out['sqrt_1_minus_Ag2_equals_inv_phi'] = bool((sqrt(1 - Ag**2) - 1/phi).simplify_full() == 0)
out['T_S_golden_over_4pi'] = str((T_S.subs(A == Ag) / (4 * pi)).simplify_full())
out['delta_golden_over_2pi'] = str((delta.subs(A == Ag) / (2 * pi)).simplify_full())
out['inv_phi_plus_inv_phi2'] = str((1/phi + 1/phi**2).simplify_full())

# the framework's other candidate: sqrt(1-A^2) = 1/sqrt(5)
A5 = sqrt(1 - 1/5)
out['A_for_deficit_1_over_sqrt5'] = str(A5.simplify_full())
out['A_for_deficit_1_over_sqrt5_numeric'] = RealField(80)(A5).str(digits=20)

# horizon embedding bound and ergo Ricci-positivity bound quoted in the paper
out['horizon_embedding_bound'] = RealField(80)(sqrt(3)/2).str(digits=20)

for k, v in out.items():
    print(k, '=', v, flush=True)

Path('_out').mkdir(exist_ok=True)
Path('_out/205_ergo_surface_deficit_golden_split.json').write_text(json.dumps(out, indent=2))
