"""arch_start.py -- a quick test, not a receipt (Tom 2026-11-17: "it can't meet it the start of the spiral.. and it needs
to be positive in the direction of time").

The start of the spiral: the stretch 0 <= tau < tau0 on which a form's archimedean kernel K is negative, so the Kerr
phase theta (theta' = K/2) turns backward. For each of the four forms of lock_fields.py: K(0), the crossing tau0, the
backward turn  int_0^tau0 K/2 , and the lock measured at level 24 (zeta: the receipt's value at level 10), to see whether
the locks are ordered by the start of the spiral.

  zeta        K = k,                k(t) = Re psi(1/4 + it/2) - log pi
  Q(i)        K = k + k_odd + log 4,   k_odd(t) = Re psi(3/4 + it/2) - log pi
  Q(sqrt -3)  K = k + k_odd + log 3
  Q(sqrt 5)   K = 2 k + log 5

Usage: sage -python arch_start.py <lock_fields.jsonl>
"""
import sys, json
import mpmath as mp

mp.mp.dps = 30
k = lambda t: mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
ko = lambda t: mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) - mp.log(mp.pi)
K = {'zeta': k,
     'Q(i)': lambda t: k(t) + ko(t) + mp.log(4),
     'Q(sqrt-3)': lambda t: k(t) + ko(t) + mp.log(3),
     'Q(sqrt5)': lambda t: 2 * k(t) + mp.log(5)}

rows = [json.loads(l) for l in open(sys.argv[1])]
top = next(r for r in rows if r['x'] == 24 and r['J'] == 40)
lock = {n: (float(top['fields'][n]['q']), float(top['fields'][n]['c1_over_c0'])) for n in K}
lock['zeta'] = (0.639877, 0.75020)      # compute/receipts/2026-11-15_photon_lock, level 10, J = 80

print('form         K(0)      tau0     backward turn (rad, deg)    lock q    |c1/c0|   angle arccot|c1/c0| (deg)')
for n in ['zeta', 'Q(sqrt-3)', 'Q(sqrt5)', 'Q(i)']:
    t0 = mp.findroot(K[n], 6)
    turn = mp.quad(lambda t: K[n](t) / 2, [0, t0])
    q, r = lock[n]
    print('%-10s  %8.4f  %7.4f   %8.4f  %8.2f         %.4f    %.4f    %.3f' % (
        n, K[n](0), t0, turn, turn * 180 / mp.pi, q, r, mp.acot(r) * 180 / mp.pi))
