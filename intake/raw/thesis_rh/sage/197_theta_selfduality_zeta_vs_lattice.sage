"""
197_theta_selfduality_zeta_vs_lattice.sage
Is the T_P/explicit-formula machinery (195/196) connected to the sphere-
packing magic function's Fourier self-duality (proof.md:2302-2306, "the
engine is the Wick rotation")? Rather than compare T_P's even/odd plane-
wave split directly to the magic function's a/b (different diagonalizing
bases -- flagged last turn), go to the shared mechanism underneath both:
lattice-theta modular self-duality under tau -> -1/tau (Poisson summation),

  Theta_Lambda(-1/tau) = (vol factor) * tau^{d/2} * Theta_{Lambda*}(tau)

already computed in this project at d=8 (E8, self-dual, script 61) and
d=24 (Leech, self-dual, script 145). Riemann's own 1859 derivation of
zeta's functional equation runs the SAME identity at d=1: Lambda = Z
(rank-1 lattice), theta(tau) = sum_n e^{i pi n^2 tau}, Jacobi's
theta(-1/tau) = sqrt(-i tau) theta(tau).

TESTS:
  1. Verify Jacobi's theta self-duality numerically at several tau=i*t.
  2. Derive xi(s) = pi^{-s/2} Gamma(s/2) zeta(s) from theta(it) via the
     classical Mellin-transform route, and verify xi(s) = xi(1-s)
     follows FROM theta's self-duality (not asserted separately) --
     i.e. reproduce Riemann's own proof as a live numerical check.
  3. Compare the exponent structure (tau^{d/2}) across d=1 (this
     script), d=8, d=24 (already-verified receipts) -- same transform
     law, three dimensions.
Data only. Date 2026-07-09.
"""
import mpmath as mp
import json, os, time

mp.mp.dps = 40
T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

report = {}

# ---------------------------------------------------------------------
# Part 1: theta(tau) = sum_n e^{i pi n^2 tau}, tau = i*t (t>0), verify
# theta(i/t) = sqrt(t) * theta(i*t)   (Jacobi self-duality, d=1)
# ---------------------------------------------------------------------
print("=" * 78)
print("PART 1: Jacobi theta self-duality at d=1 (Lambda = Z)")
print("=" * 78)


def theta_it(t, nmax=200):
    t = mp.mpf(t)
    s = mp.mpf(1)
    for n in range(1, nmax + 1):
        s += 2 * mp.e**(-mp.pi * n * n * t)
    return s


part1 = {}
for t in [mp.mpf('0.3'), mp.mpf('0.7'), mp.mpf(1), mp.mpf('1.5'), mp.mpf(3), mp.mpf(7)]:
    lhs = theta_it(1 / t)  # theta(i/t)
    rhs = mp.sqrt(t) * theta_it(t)  # sqrt(t) * theta(i*t)
    dev = abs(lhs - rhs)
    part1[str(t)] = {'theta(i/t)': float(lhs), 'sqrt(t)*theta(it)': float(rhs), 'dev': float(dev)}
    print("  t=%-6s  theta(i/t)=%.12f  sqrt(t)*theta(it)=%.12f  |dev|=%.2e"
          % (str(t), lhs, rhs, dev))
report['part1_jacobi_selfduality'] = part1

# ---------------------------------------------------------------------
# Part 2: derive xi(s) = pi^{-s/2} Gamma(s/2) zeta(s) from theta via
# Riemann's own Mellin-transform route, and check xi(s) = xi(1-s)
# comes FROM the theta identity (reconstruct, don't just cite mpmath.zeta)
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("PART 2: xi(s) via Riemann's theta-Mellin route, xi(s)=xi(1-s) from theta self-duality")
print("=" * 78)

# Riemann's formula: xi(s) = -1/(s(1-s)) + INT_1^inf (theta(it)-1)/2 * (t^{s/2-1}+t^{(1-s)/2-1}) dt
# This form is manifestly symmetric in s <-> 1-s IF theta(it) alone is
# used with the symmetrized kernel -- but the DERIVATION of that
# symmetrized kernel from the naive one-sided Mellin transform is
# exactly where theta(i/t)=sqrt(t)*theta(it) gets used (splitting the
# integral at t=1 and using the self-duality to fold the (0,1) part
# onto (1,inf)). Verify the closed form against mpmath's own
# completed zeta as an independent check of the reconstruction.


def xi_via_theta(s, nmax_theta=200, quad_n=400):
    s = mp.mpc(s)

    def integrand(t):
        th = theta_it(t, nmax_theta) - 1  # theta(it) - 1 = 2*sum_{n>=1} e^{-pi n^2 t}
        return (th / 2) * (t**(s / 2 - 1) + t**((1 - s) / 2 - 1))

    tail = mp.quad(integrand, [1, mp.inf])
    return -1 / (s * (1 - s)) + tail


part2 = {}
test_points = [mp.mpc('0.5', '14.134725'), mp.mpc('0.3', '5'), mp.mpc('2', '0'), mp.mpc('0.5', '0')]
for s in test_points:
    xi_s = xi_via_theta(s)
    xi_1ms = xi_via_theta(1 - s)
    dev = abs(xi_s - xi_1ms)
    # independent cross-check against mpmath's own completed zeta
    ref = mp.pi**(-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    ref_dev = abs(xi_s - ref)
    key = "%s" % str(s)
    part2[key] = {'xi(s)': [float(xi_s.real), float(xi_s.imag)],
                  'xi(1-s)': [float(xi_1ms.real), float(xi_1ms.imag)],
                  'dev_symmetry': float(dev),
                  'ref_pi^-s/2*Gamma(s/2)*zeta(s)': [float(ref.real), float(ref.imag)],
                  'dev_vs_reference': float(ref_dev)}
    print("  s=%-22s  |xi(s)-xi(1-s)|=%.2e   |xi(s)-ref|=%.2e"
          % (str(s), dev, ref_dev))
report['part2_functional_equation_from_theta'] = part2

# ---------------------------------------------------------------------
# Part 3: exponent structure across d=1, 8, 24 -- same transform law
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("PART 3: the transform law Theta_Lambda(-1/tau) = (vol) * tau^{d/2} * Theta(tau), d=1/8/24")
print("=" * 78)
part3 = {
    'd=1 (Z, this script)': {'dimension': 1, 'exponent_d/2': 0.5,
                              'vol_factor': 'sqrt(-i) absorbed into sqrt(t) above',
                              'self_dual': True, 'source': 'part1, this script'},
    'd=8 (E8, script 61)': {'dimension': 8, 'exponent_d/2': 4,
                             'vol_factor': 1, 'self_dual': True,
                             'source': 'proof.md:2371 Theta_E8 marginal exact'},
    'd=24 (Leech, script 145)': {'dimension': 24, 'exponent_d/2': 12,
                                  'vol_factor': 1, 'self_dual': True,
                                  'source': 'proof.md:2371 Theta_Leech S-self-dual, residual 9e-16'},
}
for k, v in part3.items():
    print("  %-26s dim=%2d  tau exponent d/2=%-5s self-dual=%s"
          % (k, v['dimension'], str(v['exponent_d/2']), v['self_dual']))
report['part3_dimension_comparison'] = part3

report['runtime_seconds'] = float(time.time() - T0)
with open(os.path.join(OUTDIR, "197_theta_selfduality_zeta_vs_lattice.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/197_theta_selfduality_zeta_vs_lattice.json  (%.0fs)" % report['runtime_seconds'])
