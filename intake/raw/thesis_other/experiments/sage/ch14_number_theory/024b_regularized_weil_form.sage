#!/usr/bin/env sage
"""
024b_regularized_weil_form.sage

Receipt 024 showed the naive Weil form Q (prime sum + boundary +
naive archimedean) is negative-definite at level-167 primes due to
a 1/x singularity in the archimedean integrand 1/(2 sinh(x/2)).

This script uses CCM 2025 eq 3.4's REGULARIZED archimedean piece:
   W_R(f) = (log 4π + γ)·f(1)
            + ∫_1^∞ (f(x) + f^♯(x) − (2/x)·f(1)) · dx / (x − x⁻¹)
where f^♯(x) := x⁻¹·f(x⁻¹).

For the regularized version, the (2/x)·f(1) subtraction cancels the
1/x divergence at x → 1 (where the kernel 1/(x − x⁻¹) has a pole).

For the bilinear form on Gaussians h_k(x) = exp(−α_k x²):
  - h_i * h_j is a Gaussian (closed form)
  - But we need to evaluate this for any x, including its f^♯
  - The Mellin/Fourier transform side gives boundary terms

CCM also uses a different non-archimedean form (eq 3.3):
   W_p(f) = log p · Σ_{m≥1} (f(p^m) + f^♯(p^m))

So f is evaluated at p^m DIRECTLY (not at m·log(p)). This is a
different convention from Weil's original — uses multiplicative
coordinates u ∈ ℝ⁺* rather than additive x = log(u).

We follow CCM eq 3.2-3.4 fully:
  W(f) = ∫_0^∞ f(x) dx + ∫_0^∞ f^♯(x) dx − Σ_v W_v(f)
where W_p as above and W_R as above.

For PSD test: Q[i,j] = W(h_i * h_j ∘ exp), the bilinear form
applied to Gaussians (parametrized in multiplicative variable u).

Use u = exp(x), so Gaussian on ℝ in x becomes Gaussian on ℝ⁺* in u:
  h_k(u) := exp(−α_k (log u)²) — peaked at u=1.
Then h_k^♯(u) = u⁻¹ · h_k(1/u) = u⁻¹ · exp(−α_k (log u)²) = h_k(u)/u.

So f^♯ is just f/u for these specific functions (since h is symmetric
under u → 1/u up to a factor 1/u). Use this to simplify.
"""
from mpmath import (mp, mpf, sqrt, log, exp, pi, sinh, cosh, quad,
                    eigsy, matrix as mpmatrix, nstr, euler)

mp.dps = 30
N = 5
ALPHAS = [mpf(1) / (k + 1) for k in range(N)]
EULER_GAMMA = euler

PRIME_SETS = {
    "P_level167 (Ogg)":   [2, 3, 5, 7, 11, 13],
    "P_<= 30":            [2, 3, 5, 7, 11, 13, 17, 19, 23, 29],
    "P_<= 100":           [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                           47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
}


def gauss_log_u(alpha_i, alpha_j, u):
    """
    (h_i * h_j)(u) where h_k(u) = exp(-alpha_k (log u)^2).
    Convolution in u-coordinate (multiplicative). Use change of variable
    x = log u: integration is over x ∈ ℝ, and we use the closed-form
    Gaussian convolution there:
       (exp(-alpha_i x^2) * exp(-alpha_j x^2))(y) = sqrt(pi/(alpha_i+alpha_j))
                                                   * exp(-alpha_i*alpha_j*y^2/(alpha_i+alpha_j))
    Then evaluate at y = log u.
    """
    s = alpha_i + alpha_j
    return sqrt(pi / s) * exp(-(alpha_i * alpha_j) * log(u) * log(u) / s)


def f_sharp(f, u):
    """f^♯(u) := u^(-1) f(1/u)."""
    return f(1 / u) / u


def gauss_at_1(alpha_i, alpha_j):
    """(h_i * h_j)(1) = sqrt(pi/(alpha_i+alpha_j)) since log(1) = 0."""
    return sqrt(pi / (alpha_i + alpha_j))


def boundary_integral_0_inf(alpha_i, alpha_j):
    """
    ∫_0^∞ (h_i * h_j)(u) du
    Using change of variable u = exp(x), du = exp(x) dx:
    = ∫_{-∞}^{∞} (h_i*h_j)(exp(x)) exp(x) dx
    = sqrt(pi/(alpha_i+alpha_j)) · ∫_{-∞}^{∞} exp(-alpha_i*alpha_j*x^2/(alpha_i+alpha_j) + x) dx
    = sqrt(pi/(alpha_i+alpha_j)) · sqrt(pi · (alpha_i+alpha_j) / (alpha_i*alpha_j))
      · exp(1/(4 * alpha_i*alpha_j/(alpha_i+alpha_j)))
    = (pi / sqrt(alpha_i * alpha_j)) · exp((alpha_i+alpha_j) / (4 * alpha_i * alpha_j))

    (matches ĥ(1) from receipt 024.)
    """
    s = alpha_i + alpha_j
    return (pi / sqrt(alpha_i * alpha_j)) * exp(s / (4 * alpha_i * alpha_j))


def fsharp_integral_0_inf(alpha_i, alpha_j):
    """
    ∫_0^∞ (h_i*h_j)^♯(u) du = ∫_0^∞ u^(-1)·(h_i*h_j)(1/u) du
    Sub v = 1/u, dv = -du/u^2, so du/u = -dv/v:
    = ∫_0^∞ (h_i*h_j)(v) · dv/v
    where dv/v is the Haar measure.
    Using x = log v:
    = ∫_{-∞}^∞ (h_i*h_j)(exp(x)) dx
    = sqrt(pi/(alpha_i+alpha_j)) · ∫ exp(-alpha_i*alpha_j*x^2/(alpha_i+alpha_j)) dx
    = sqrt(pi/(alpha_i+alpha_j)) · sqrt(pi (alpha_i+alpha_j)/(alpha_i*alpha_j))
    = pi / sqrt(alpha_i * alpha_j)

    (matches ĥ(0) from receipt 024.)
    """
    return pi / sqrt(alpha_i * alpha_j)


def W_R(alpha_i, alpha_j):
    """
    CCM eq 3.4 archimedean regularized form:
       W_R(f) = (log 4π + γ)·f(1)
                + ∫_1^∞ (f(x) + f^♯(x) − (2/x)·f(1)) · dx / (x − x^(-1))
    For f = h_i * h_j Gaussian convolution.
    """
    f_at_1 = gauss_at_1(alpha_i, alpha_j)
    prefactor = (log(4 * pi) + EULER_GAMMA) * f_at_1

    def f(u):
        return gauss_log_u(alpha_i, alpha_j, u)

    def integrand(u, f1=f_at_1):
        return (f(u) + f_sharp(f, u) - 2 * f1 / u) / (u - 1/u)

    # Integral from 1 to ∞. Near u = 1, integrand has a finite limit
    # (verified analytically — (2/x)f(1) subtraction cancels the 1/x pole).
    # Start at u = 1 + epsilon to avoid the 0/0 form numerically.
    arch = quad(integrand, [mpf("1.0001"), 50])

    return prefactor + arch


def W_p(alpha_i, alpha_j, p):
    """
    CCM eq 3.3 non-archimedean form:
       W_p(f) = log p · Σ_{m≥1} (f(p^m) + f^♯(p^m))
    """
    lp = log(mpf(p))
    s = mpf(0)
    m = 1
    while True:
        pm = mpf(p) ** m
        f_pm = gauss_log_u(alpha_i, alpha_j, pm)
        fs_pm = f_sharp(lambda u, ai=alpha_i, aj=alpha_j: gauss_log_u(ai, aj, u), pm)
        term = f_pm + fs_pm
        if abs(term * lp) < mpf(10) ** (-30):
            break
        s += term
        m += 1
        if m > 100:
            break
    return lp * s


def build_Q_regularized(primes, N):
    dim = int(N)
    Q = mpmatrix(dim, dim)

    for i in range(dim):
        ai = ALPHAS[i]
        for j in range(i, dim):
            aj = ALPHAS[j]

            # CCM eq 3.2: W(f) = ∫_0^∞ f dx + ∫_0^∞ f^♯ dx − Σ_v W_v(f)
            boundary = boundary_integral_0_inf(ai, aj) + fsharp_integral_0_inf(ai, aj)

            arch = W_R(ai, aj)

            prime_total = mpf(0)
            for p in primes:
                prime_total += W_p(ai, aj, p)

            val = boundary - arch - prime_total
            Q[i, j] = val
            if i != j:
                Q[j, i] = val

    return Q


def report(label, Q):
    eigs = sorted(list(eigsy(Q, eigvals_only=True)))
    print(f"  smallest mu = {nstr(eigs[0], 12):>22}")
    print(f"  largest mu  = {nstr(eigs[-1], 12):>22}")
    for k, e in enumerate(eigs):
        print(f"    {k+1:>2}: {nstr(e, 12)}")
    print(f"  PSD? {eigs[0] > -mpf(10)**(-10)}")
    return eigs[0]


print("=" * 72)
print("CCM eq 3.4 REGULARIZED Weil form on Gaussian basis")
print(f"  N = {N}, alphas = [1/(k+1)] for k=0..{N-1}")
print(f"  dps = {mp.dps}")
print("=" * 72)

results = {}
for label, primes in PRIME_SETS.items():
    print(f"\n--- {label} ({len(primes)} primes) ---")
    Q = build_Q_regularized(primes, N)
    mu = report(label, Q)
    results[label] = mu

print()
print("=" * 72)
print("Summary: smallest eigenvalue with CCM eq 3.4 regularization")
print("=" * 72)
for label, mu in results.items():
    sign = "POSITIVE" if mu > 0 else "NEGATIVE"
    print(f"  {label:>25s}  mu = {nstr(mu, 10):>20}  [{sign}]")

print()
print("Reading:")
print("  - mu >= 0 at every cutoff: CCM's regularization restores Weil positivity")
print("    on this Gaussian basis at level-167 primes. The 1/x singularity was")
print("    the culprit; proper handling fixes it.")
print("  - mu < 0 at some cutoff: regularization helps but doesn't fully close")
print("    the gap. The framework's σ-localization (ζ in Eisenstein) is needed")
print("    for a deeper structural fix.")
