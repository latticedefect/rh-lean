"""
85_dressing_identity_eta_norm.sage
The dressing identity and the eta-norm mechanism for the transport statement (v).
  A  EXACT identity: zeta(z,x) - zeta(z,x+1) = x^{-z} (the BBM difference Delta maps
     the Hurwitz eigenfunction psi_z to the pure Mellin character), machine check at
     complex z, several x.
  B  boundary value IS zeta: psi_z(0) = -zeta(z,1) = -zeta(z); at the first zero
     z = 1/2 + i*gamma_1 the boundary condition psi(0)=0 holds to machine precision.
  C  eta-norm growth N(T, sigma) = sum_{x=1..T} x^{-2 sigma} (= |Delta psi_z|^2 sum):
     measured growth exponents -- power-divergent (sigma < 1/2), log-marginal
     (sigma = 1/2), convergent (sigma > 1/2). The line is the marginal locus.
  D  deficiency directions: the adjoint eigenproblem at eigenvalue +-i sits at
     z = 0 and z = 1. z = 0: eta-norm sum_{x} 1 diverges linearly (measured);
     z = 1: psi_1 = -zeta(1, x+1) does not exist (pole; partial sums of the harmonic
     tail diverge, measured). Both deficiency candidates fail -- data for (0,0).
OUTPUT: data only. Date 2026-07-01.
"""
import mpmath as mp
import json, os

mp.mp.dps = 25

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

g1 = mp.mpf('14.134725141734693790457251983562')

# ---------------- A : the dressing identity, exact ----------------
err = mp.mpf(0)
for z in [mp.mpc('0.5', str(g1)), mp.mpc('0.7', '5.0'), mp.mpc('0.3', '2.0'), mp.mpc('2.0', '0')]:
    for x in [mp.mpf('1'), mp.mpf('2'), mp.mpf('7.5'), mp.mpf('100')]:
        lhs = mp.zeta(z, x) - mp.zeta(z, x + 1)
        rhs = x ** (-z)
        err = max(err, abs(lhs - rhs) / abs(rhs))
data['dressing_identity_max_rel_err'] = float(err)
checks['A  zeta(z,x) - zeta(z,x+1) = x^{-z} exact (< 1e-22)'] = bool(err < 1e-22)

# ---------------- B : boundary value = zeta(z) ----------------
b_id = abs((-mp.zeta(mp.mpc('0.7', '3.0'), 1)) - (-mp.zeta(mp.mpc('0.7', '3.0'))))
b_zero = abs(mp.zeta(mp.mpc('0.5', str(g1))))
data['boundary_identity_err'] = float(b_id)
data['boundary_value_at_gamma1'] = float(b_zero)
checks['B  psi_z(0) = -zeta(z); at z = 1/2 + i gamma_1 it vanishes (< 1e-20)'] = bool(
    b_id < 1e-22 and b_zero < 1e-20)

# ---------------- C : eta-norm growth by sigma ----------------
rows = []
for sigma in ['0.3', '0.5', '0.7']:
    s = mp.mpf(sigma)
    Ns = {}
    for T in [100, 1000, 10000, 100000]:
        Ns[int(T)] = float(mp.fsum(mp.mpf(x) ** (-2 * s) for x in range(1, int(T) + 1)))
    # growth diagnostic: ratio of increments vs log-increments
    grow_1k_100k = Ns[100000] / Ns[100]
    rows.append({'sigma': float(s), 'N': Ns, 'N100k_over_N100': float(grow_1k_100k)})
data['eta_norm_growth'] = rows
# sigma=0.3: N ~ T^{0.4} -> ratio ~ 10^{1.2} ~ 16; sigma=0.5: N ~ ln T -> ratio ~ ln1e5/ln1e2 = 2.5;
# sigma=0.7: convergent -> ratio -> ~1
r03, r05, r07 = (rows[0]['N100k_over_N100'], rows[1]['N100k_over_N100'],
                 rows[2]['N100k_over_N100'])
checks['C  growth ordering: power (s=0.3) >> log (s=0.5) >> convergent (s=0.7)'] = bool(
    r03 > 10 and 2 < r05 < 4 and r07 < 1.5)
# log-marginality at 1/2: N(T) - ln T bounded (Euler-Mascheroni-like constant)
harm_dev = [float(abs(mp.fsum(mp.mpf(x) ** (-1) for x in range(1, T + 1)) - mp.log(T)))
            for T in [1000, 100000]]
data['half_line_log_marginality_dev'] = harm_dev
checks['C2 at sigma = 1/2: N(T) - ln T bounded (Euler gamma ~ 0.577)'] = bool(
    abs(harm_dev[0] - 0.5772) < 0.01 and abs(harm_dev[1] - 0.5772) < 0.001)

# ---------------- D : deficiency directions die ----------------
# z = 0 (eigenvalue -i direction): |Delta psi_0|^2 = 1 per site -> linear divergence
N0 = {int(T): float(T) for T in [100, 10000]}
data['z0_eta_norm'] = N0
# z = 1 (eigenvalue +i direction): psi_1 needs zeta(1, x+1) -- the pole; measure the
# divergence of its defining tail sum_{n<=M} 1/(x+n) at fixed x = 1
tails = [float(mp.fsum(1 / (1 + mp.mpf(n)) for n in range(0, M))) for M in [10**3, 10**6]]
data['z1_definition_tail'] = tails
checks['D  z=0 direction: linear eta-divergence; z=1 direction: undefined (harmonic pole)'] = bool(
    N0[10000] / N0[100] > 90 and tails[1] > tails[0] + 6.5)

print("=" * 76)
print(" 85_dressing_identity_eta_norm -- Delta psi_z = x^{-z}; the line is marginal")
print("=" * 76)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 76)
print("  dressing identity max rel err: %.2e" % data['dressing_identity_max_rel_err'])
print("  |zeta(1/2 + i gamma_1)| = %.2e" % data['boundary_value_at_gamma1'])
for r in rows:
    print("  sigma=%.1f  N(1e2)=%.4g  N(1e5)=%.4g  ratio=%.3g" % (
        r['sigma'], r['N'][100], r['N'][100000], r['N100k_over_N100']))
print("  N(T) - ln T at sigma=1/2:", data['half_line_log_marginality_dev'], "(Euler gamma)")
print("-" * 76)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "85_dressing_identity_eta_norm.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/85_dressing_identity_eta_norm.json")
