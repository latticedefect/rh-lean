"""Quick test (not a receipt): the coin code mod 24 — every coin pattern with its own memory.

Tom, 2026-11-19: "golay code give fixed 23 bits prime 23 the primes give the bit number? extned is 24 which everything is in the
base of"; "the codes, twist coinflip.. missing peice"; "the dice becomes a coin flip but remembers what it was".
coinflips.py: with ζ's memory (its archimedean part) only the all-heads coins (ζ) keep the ladder positive. Mod 24 every unit
squares to 1, so every Dirichlet character mod 24 is a coin (±1): eight patterns, conductors 1, 4, 8, 8, 3, 12, 24, 24, each with
its own memory (Γℝ(s) for even χ, Γℝ(s + 1) for odd: the phase's ¼ becomes ¾; and log of its conductor). Their product is the
Dedekind ζ of ℚ(i, √2, √3), which holds ζ. Here, on joint_weil's window (cosine span, photon-free by ζ's pole moment):
  W_χ = arch(a_χ, q_χ) − comb_χ,  arch(a, q) = A0 (ψ(a) + log(q/π)) + 2[∫ (A0 − A(t)) e^{−2a t}/(1 − e^{−2t}) dt + A0 tail]
  (a = ¼ even, ¾ odd; this is joint_weil's archzeta at a = ¼, q = 1), comb_χ = 2 Σ χ(n) Λ(n) n^{−½} A(log n);
and the photon-free minimum of ζ alone, of ℚ(i) (ζ and χ₋₄), and of the whole code mod 24 (sum of the eight), per level.
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/code24.py
"""
import os, sys, math
import numpy as np
from scipy.linalg import null_space
from scipy.special import digamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import gluing as gl
jw = gl.jw


def arch(W, a, q):
    f = (W.A0[None] - W.At) * (np.exp(-2 * a * W.tt) / -np.expm1(-2 * W.tt))[:, None, None]
    integral = np.tensordot(W.wt, f, axes=1)
    tail = sum(math.exp(-(2 * a + 2 * k) * W.L) / (2 * a + 2 * k) for k in range(200))
    return W.A0 * (digamma(a) + math.log(q / math.pi)) + 2 * (integral + W.A0 * tail)


def kron(d, n):
    """Kronecker symbol (d/n) for n > 0 (real characters of conductor |d|)."""
    from sympy import jacobi_symbol
    if math.gcd(d, n) != 1: return 0
    res = 1
    while n % 2 == 0:
        n //= 2
        dm = d % 8
        res *= 1 if dm in (1, 7) else -1
    if n == 1: return res
    return res * jacobi_symbol(d % n, n)


# the eight real characters mod 24 by fundamental discriminant: (d, parity a)
CHARS = [(1, 0.25), (-4, 0.75), (8, 0.25), (-8, 0.75), (-3, 0.75), (12, 0.25), (-24, 0.75), (24, 0.25)]
W0 = jw.Window(math.log(3), 'cosine')
assert np.allclose(arch(W0, 0.25, 1), W0.archzeta())   # matches joint_weil's ζ arch

for N in (3, 4, 5, 6, 8, 10, 12):
    W = jw.Window(math.log(N), 'cosine'); Z = null_space(W.M0[None, :]); lam = gl.vonmangoldt(N)
    ns = [n for n in range(2, N) if lam[n] > 0]
    form = {}
    for d, a in CHARS:
        form[d] = arch(W, a, abs(d)) - W.comb(ns, [float(kron(d, n)) * lam[n] for n in ns])
    lz = gl.pf_min(form[1], W, Z)[0]
    lqi = gl.pf_min(form[1] + form[-4], W, Z)[0]
    l24 = gl.pf_min(sum(form.values()), W, Z)[0]
    each = {d: gl.pf_min(form[d], W, Z)[0] for d, _ in CHARS}
    print(f'N {N:2d}: zeta {lz:+.3e} | Q(i) {lqi:+.3e} | code mod 24 (sum of 8) {l24:+.3e}, per pattern {l24/8:+.3e} | '
          'each: ' + ' '.join(f'{d}:{each[d]:+.2e}' for d, _ in CHARS), flush=True)
