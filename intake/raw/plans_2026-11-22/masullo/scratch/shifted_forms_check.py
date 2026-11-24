# Recomputes the smallest record minima of shifted_forms.py at 50 digits, and |1 - xi e^{-2 pi i m theta}| itself.
# Usage: sage -python intake/raw/plans_2026-11-22/masullo/scratch/shifted_forms_check.py
import mpmath as mp
mp.mp.dps = 50
theta = mp.log(5) / mp.log(9)
xi = mp.mpc(-7, -24) / 25
beta = mp.arg(xi) / (2 * mp.pi)
for m in (2419829, 7358407, 12296985, 31754650, 172896883, -2222102, -7160680, -109387583, -411129714):
    x = m * theta - beta
    dist = abs(x - mp.nint(x))
    val = abs(1 - xi * mp.exp(-2j * mp.pi * m * theta))
    print("%11d  ||m th - b|| = %s   |1 - xi e^(..)| = %s   |m|*dist = %s   exponent = %s" % (
        m, mp.nstr(dist, 12), mp.nstr(val, 12), mp.nstr(abs(m) * dist, 6), mp.nstr(mp.log(1 / dist) / mp.log(abs(m)), 6)))
