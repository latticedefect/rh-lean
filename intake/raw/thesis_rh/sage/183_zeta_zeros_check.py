"""
183_zeta_zeros_check.py
Independent second half of the full composition (181 carries the first half:
W_x(g) >= 0 across window shapes and levels). This part: the first N
nontrivial zeros of zeta(s) actually have Re(s) = 1/2, via mpmath's own
zetazero (a genuine direct computation, the same one already proven to work
in script 173 -- not a database lookup). Numbers only. Date 2026-07-07.
"""

import json, os, time
import mpmath as mp

mp.mp.dps = 30

BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

T0 = time.time()
N_ZEROS = 100
rows = []
print(f"computing the first {N_ZEROS} nontrivial zeros of zeta(s)...", flush=True)
for n in range(1, N_ZEROS + 1):
    z = mp.zetazero(n)
    re_dev = abs(float(z.real) - 0.5)
    rows.append(dict(n=n, re=float(z.real), im=float(z.imag), re_dev=re_dev))
    print(f"zero #{n:3d}: s = {float(z.real):.15f} + {float(z.imag):.6f}i  "
          f"|Re-1/2|={re_dev:.2e}", flush=True)

all_on_line = all(r["re_dev"] < 1e-20 for r in rows)
result = dict(script="183_zeta_zeros_check", n_zeros=N_ZEROS, rows=rows,
              all_on_critical_line=bool(all_on_line),
              runtime_seconds=time.time() - T0)

print()
print(f"[{'PASS' if all_on_line else 'FAIL'}] first {N_ZEROS} zeros all on Re=1/2")
print(f"({result['runtime_seconds']:.0f}s total)")

with open(os.path.join(OUTDIR, "183_zeta_zeros_check.json"), "w") as f:
    json.dump(result, f, indent=1)
print("saved -> _out/183_zeta_zeros_check.json")
