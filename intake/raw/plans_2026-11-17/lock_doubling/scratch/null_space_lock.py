"""null_space_lock.py -- a quick test, not a receipt (Tom 2026-11-18: "actually lets keep going and chase this").

The lock from the null space of the whole-line form. The kernel Phi of a form's completed function Xi (transform
Xi(1/2 + i t)) is null for the whole-line Weil form (for zeta: the sealed kernelNull), and so is every P(d^2/du^2) Phi:
its transform Xi * P(-t^2) vanishes at the zeros too. On a window these are the nearly null directions; the two lowest
are Phi and Phi''. If the full form's two lowest eigenvectors at a level are, in the limit, the L2-orthonormalised
pair from {Phi, Phi''}, their pole moments are

    c0 = M0(Phi) / |Phi|,      c1 = (M0(Phi'') + (m2/a) M0(Phi)) / sqrt(m4 - m2^2/a),

with a = |Phi|^2, m2 = |Phi'|^2, m4 = |Phi''|^2 and M0(Phi'') = M0(Phi)/4. By Parseval these are moments of Xi^2 on
the critical line, and the ratio does not depend on M0(Phi):

    c1/c0 = (1/4 + <t^2>) / sqrt(<t^4> - <t^2>^2),      lock q = 1 / (1 + (c1/c0)^2),

the averages taken with the density |Xi(1/2 + i t)|^2 dt. 1/4 + t^2 is s(1 - s) on the line.

Predicted here for zeta and for zeta * L(., chi) with chi = chi_-4, chi_-3, chi_5, and set beside the measured locks
(compute/receipts/2026-11-15_photon_lock for zeta; scratch/lock_fields.jsonl, level 24, for the fields).

Usage: sage -python null_space_lock.py <lock_fields.jsonl>
"""
import sys, json
import mpmath as mp

mp.mp.dps = 25


def xi(t):
    s = mp.mpf(1) / 2 + 1j * t
    return (s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)).real


def completed_L(chi, N, a):
    def f(t):
        s = mp.mpf(1) / 2 + 1j * t
        return abs((mp.mpf(N) / mp.pi) ** ((s + a) / 2) * mp.gamma((s + a) / 2) * mp.dirichlet(s, chi))
    return f


L4 = completed_L([0, 1, 0, -1], 4, 1)
L3 = completed_L([0, 1, -1], 3, 1)
L5 = completed_L([0, 1, -1, -1, 1], 5, 0)
FORMS = {'zeta': lambda t: xi(t) ** 2,
         'Q(sqrt-3)': lambda t: (xi(t) * L3(t)) ** 2,
         'Q(i)': lambda t: (xi(t) * L4(t)) ** 2,
         'Q(sqrt5)': lambda t: (xi(t) * L5(t)) ** 2}

rows = [json.loads(l) for l in open(sys.argv[1])]
top = next(r for r in rows if r['x'] == 24 and r['J'] == 40)
meas = {n: (float(top['fields'][n]['c1_over_c0']), float(top['fields'][n]['q'])) for n in FORMS}
meas['zeta'] = (0.75020, 0.639877)      # photon_lock, level 10, J = 80

T = 90
cuts = list(range(0, T + 1, 3))
print('form        <t^2>      <t^4>      predicted c1/c0   predicted q    measured c1/c0   measured q   (tail beyond T=%d: %s)' % (T, 'see last column'))
for name in ['zeta', 'Q(sqrt-3)', 'Q(i)', 'Q(sqrt5)']:
    D = FORMS[name]
    I0 = 2 * mp.quad(D, cuts)
    I2 = 2 * mp.quad(lambda t: t ** 2 * D(t), cuts)
    I4 = 2 * mp.quad(lambda t: t ** 4 * D(t), cuts)
    tail = T ** 4 * D(T) / I4
    m2, m4 = I2 / I0, I4 / I0
    r = (mp.mpf(1) / 4 + m2) / mp.sqrt(m4 - m2 ** 2)
    q = 1 / (1 + r ** 2)
    print('%-10s  %8.5f  %9.4f   %.5f           %.5f        %.4f           %.4f       %s' % (
        name, m2, m4, r, q, meas[name][0], meas[name][1], mp.nstr(tail, 3)))
I0 = 2 * mp.quad(FORMS['zeta'], cuts)
print('\nzeta: xi(0)^2 / |Phi|^2 = (1/4) * 2 pi / I0 = %s   (the limit this predicts for M0^2/|g|^2 of the full form\'s minimiser;' % mp.nstr(mp.pi / (2 * I0), 6))
print('      photon_inheritance measured 0.554, 0.619, 0.652, 0.674, 0.689, 0.701, 0.710 at levels 2 to 5)')
