"""
192_li_positivity_single_term_check.py
Testing WeilExplicit.lean's ramanujan_dominance_implies_li_positivity axiom
literally, as stated: for ANY finite Finset of nontrivial zeros (not
necessarily all of them), 0 <= sum_{rho in zeros} Re(1 - (1-1/rho)^n).
A singleton Finset {rho} makes this claim exactly: 0 <= Re(1-(1-1/rho)^n)
for that ONE zero, for every n > 0. Testing this directly against real,
known zeta zeros (mpmath zetazero) for small n, to see whether the
single-term claim the axiom's literal Lean statement requires actually
holds, or fails (which would make the axiom, as formalized, false).
Numbers only. Date 2026-07-07.
"""

import json, os, time
import mpmath as mp

mp.mp.dps = 30


def li_term(rho, n):
    """Re(1 - (1 - 1/rho)^n), rho a zeta zero (mpmath mpc)."""
    return mp.re(1 - (1 - 1 / rho) ** n)


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

rows = []
any_negative = False
for k in range(1, 11):
    z = mp.zetazero(k)
    rho = z  # 1/2 + i*gamma_k, mpmath's zetazero already gives the full complex zero
    row = dict(zero_index=k, gamma=float(rho.imag), terms=[])
    for n in range(1, 21):
        t = float(li_term(rho, n))
        row["terms"].append(dict(n=n, term=t))
        if t < 0:
            any_negative = True
    rows.append(row)
    min_term = min(r["term"] for r in row["terms"])
    print(f"zero #{k:2d} (gamma={row['gamma']:.6f}): min term over n=1..20 = {min_term:+.6f}"
          f"  {'NEGATIVE FOUND' if min_term < 0 else 'all nonneg'}", flush=True)

print()
print(f"ANY negative single-term value found across zeros 1-10, n=1-20: {any_negative}")

with open(os.path.join(OUTDIR, "192_li_positivity_single_term_check.json"), "w") as f:
    json.dump(dict(script="192_li_positivity_single_term_check", rows=rows,
                    any_negative=any_negative), f, indent=1)
print("saved -> _out/192_li_positivity_single_term_check.json")
