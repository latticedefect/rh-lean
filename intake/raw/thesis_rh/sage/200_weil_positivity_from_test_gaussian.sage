"""
200_weil_positivity_from_test_gaussian.sage
First, tractable step toward "Weil positivity purely from sphere packing"
(Tom, 2026-07-09): Weil's 1952 criterion is RH-equivalent when quantified
over EVERY test function. Viazovska's magic function g is ONE specific
function whose Fourier positivity (ghat >= 0) is already unconditionally
proven (2016) -- not RH-equivalent, just true. Plugging that ONE function
into Weil's explicit formula is a genuine instance, not the general
(circular) criterion.

This script does NOT yet use Viazovska's actual g (a quasimodular special
function, not elementary -- reproducing its exact closed form is the next
step). It uses a Gaussian test function with the SAME qualifying property
(manifestly Fourier-positive, ghat = itself up to scaling) as a tractable
stand-in, to test the MECHANISM honestly before committing to g's exact form:
does Weil's explicit formula, evaluated at a function whose positivity is
KNOWN (not assumed), come out with a sign consistent with RH when checked
against the REAL known zeta zeros?

Weil's explicit formula (WeilBridge.lean's own statement, this project):
  sum_rho h(rho) = h(0) + h(1) - (log4pi+gamma)*hhat(0)
                   - sum_p sum_k (log p / p^(k/2)) * [hhat(k log p) + hhat(-k log p)]
with h(s) built from a test function phi via h(s) = phihat((s-1/2)/i) type
construction (the standard Weil normalization: phi lives on the real line,
zeros rho=1/2+i*gamma map to phi(gamma) directly on the critical line).

TAKING phi = Gaussian: phi(t) = exp(-a*t^2), phihat(xi) = sqrt(pi/a)*exp(-pi^2*xi^2/a)
(both manifestly positive, matching g's Fourier-positivity WITHOUT assuming
RH -- this is the tractable stand-in for g's own proven ghat>=0).

Computed (data only): both sides of the explicit formula, using the REAL
known zeta zero heights (mpmath.zetazero) for the zero side, and the actual
von Mangoldt sum for the prime side, at several widths a. Reports the sign
and magnitude -- no conclusion asserted, the data is the result.
Date 2026-07-09.
"""
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

EULER_GAMMA = float(mp.euler)
LOG4PI = float(mp.log(4 * mp.pi))

# ---------------------------------------------------------------------
# test function: phi(t) = exp(-a t^2), phihat(xi) = sqrt(pi/a) exp(-pi^2 xi^2 / a)
# both manifestly >= 0 for all real input -- the tractable Fourier-positive
# stand-in for Viazovska's g / ghat >= 0.
# ---------------------------------------------------------------------


def phi(t, a):
    return mp.e ** (-a * t * t)


def phihat(xi, a):
    return mp.sqrt(mp.pi / a) * mp.e ** (-(mp.pi ** 2) * xi * xi / a)


def zero_side(a, n_zeros):
    """sum_rho h(rho): h at a zero rho=1/2+i*gamma is PHIHAT(gamma) -- WeilBridge's
    h is the Fourier-transform side, evaluated at the zeros. REAL known zero heights."""
    total = mp.mpf(0)
    gammas = []
    for k in range(1, n_zeros + 1):
        g = mp.zetazero(k).imag
        gammas.append(float(g))
        # each nontrivial zero contributes twice: rho and rhobar (gamma, -gamma)
        total += phihat(g, a) + phihat(-g, a)
    return total, gammas


def prime_side(a, X):
    """sum_p sum_k (log p / p^(k/2)) [PHI(k log p) + PHI(-k log p)] -- WeilBridge's
    hhat (the prime-side function) is PHI itself (Fourier inversion of phihat),
    truncated at prime powers <= X."""
    total = mp.mpf(0)
    for p in primes(2, X + 1):
        n = p
        while n <= X:
            logn = mp.log(n)
            w = mp.log(p) / mp.sqrt(n)
            total += w * (phi(logn, a) + phi(-logn, a))
            n *= p
    return total


def arch_side(a):
    """h(0) + h(1) - (log4pi+gamma) hhat(0), with h=phihat, hhat=phi:
    h(0)=phihat(0), h(1)=phihat at the point corresponding to s=1 i.e.
    t = -i/2 -- analytically continued phihat(-i/2); hhat(0)=phi(0)."""
    h0 = phihat(0, a)
    h1 = phihat(mp.mpc(0, mp.mpf(-1) / 2), a)  # phihat(t) at t = -i/2 (analytic continuation)
    arch = (EULER_GAMMA + LOG4PI) * phi(0, a)
    return h0, h1, arch


print("=" * 78)
print("WEIL EXPLICIT FORMULA AT A FOURIER-POSITIVE TEST FUNCTION")
print("(Gaussian stand-in for Viazovska's g -- both share ghat >= 0, unconditionally)")
print("=" * 78)

N_ZEROS = 15
X_PRIME = 2000
report = {'n_zeros': N_ZEROS, 'x_prime': X_PRIME, 'widths': []}

# phihat(xi,a) = sqrt(pi/a) exp(-pi^2 xi^2/a) needs LARGE a to have appreciable
# mass out at the zero heights (gamma_1=14.1, gamma_15~60) -- a Gaussian's own
# uncertainty tradeoff, not a bug: narrow phihat (small a) means wide phi, but
# here we need WIDE phihat, so a must be large.
for a in [500.0, 2000.0, 8000.0, 20000.0, 50000.0]:
    zs, gammas = zero_side(a, N_ZEROS)
    ps = prime_side(a, X_PRIME)
    h0, h1, arch = arch_side(a)
    # rearranged: zero_side = h0 + h1 - arch - prime_side  (WeilBridge's form)
    rhs = h0 + h1 - arch - ps
    dev = zs - rhs
    print(f"\n  a={a}:")
    print(f"    zero_side (sum phi(gamma), {N_ZEROS} zeros) = {float(zs):.10f}")
    print(f"    h(0)={float(h0):.6f}  h(1)={complex(h1)}  arch_term={float(arch):.6f}")
    print(f"    prime_side (X<={X_PRIME}) = {float(ps):.10f}")
    print(f"    rhs = h0+h1-arch-prime_side = {complex(rhs)}")
    print(f"    zero_side - rhs (should -> 0 as N_ZEROS, X_PRIME -> inf) = {complex(dev)}")
    report['widths'].append({
        'a': a, 'zero_side': float(zs.real), 'h0': float(h0), 'h1_re': float(h1.real),
        'h1_im': float(h1.imag), 'arch_term': float(arch), 'prime_side': float(ps.real),
        'rhs_re': float(rhs.real), 'rhs_im': float(rhs.imag),
        'deviation_re': float(dev.real), 'deviation_im': float(dev.imag),
    })

report['runtime_seconds'] = float(time.time() - T0)
with open(os.path.join(OUTDIR, "200_weil_positivity_from_test_gaussian.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/200_weil_positivity_from_test_gaussian.json  (%.0fs)" % report['runtime_seconds'])
