"""Quick test (not a receipt): how the primes share one window — does each prime's cost add, or is it absorbed?

Tom, 2026-11-19: "Yes, look at the gluing". frob_gram.py: Grams of characters multiply over the primes, the Weil form adds over
them (−Σ_ℓ comb_ℓ); the additive door (each prime its own positive square, the archimedean part the budget) is refuted from
x = 2.6 (`2026-11-17_additive_overdraft`). Here, with joint_weil's window (cosine span, the photon-free windows ĝ(i/2) = 0 by
the pole moment M₀·c = 0), at levels N = 3 … 12:
  λ(S) = the photon-free minimum of Arch_ζ − Σ_{ℓ ∈ S} comb_ℓ (comb_ℓ = all powers of ℓ below N), against the L² norm;
  each prime's solo cost  c_ℓ = λ(∅) − λ({ℓ});   the additive prediction  λ(∅) − Σ_ℓ c_ℓ;   the true λ(all);
  at the true minimiser g*: Arch(g*) and each comb_ℓ(g*), and the overlap of the solo minimisers with g*.
If λ(all) is far above the additive prediction, the primes' costs are absorbed by the shared window: that is the gluing.
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/gluing.py
"""
import os, sys, math, importlib.util
import numpy as np
from scipy.linalg import eigh, null_space
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..', '..'))
R24 = os.path.join(ROOT, 'intake', 'raw', 'research', 'sage_2026-10-24')
def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _load('joint_weil', os.path.join(R24, 'joint_weil', 'joint_weil.py'))


def vonmangoldt(nmax):
    lam = np.zeros(nmax + 1)
    for q in range(2, nmax + 1):
        if all(q % d for d in range(2, int(q ** 0.5) + 1)):
            n = q
            while n <= nmax: lam[n] = math.log(q); n *= q
    return lam


def pf_min(B, W, Z):
    Bz = Z.T @ B @ Z; Nz = Z.T @ W.Nm @ Z
    ev, V = eigh(0.5 * (Bz + Bz.T), Nz)
    return float(ev[0]), Z @ V[:, 0]


for N in (3, 4, 5, 6, 8, 10, 12):
    W = jw.Window(math.log(N), 'cosine')
    Z = null_space(W.M0[None, :])
    A = W.archzeta(); lam = vonmangoldt(N)
    primes = [q for q in range(2, N) if lam[q] > 0 and all(q % d for d in range(2, int(q ** 0.5) + 1))]
    comb = {}
    for q in primes:
        ns = [n for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q]
        comb[q] = W.comb(ns, [lam[n] for n in ns])
    lam0, g0 = pf_min(A, W, Z)
    solo = {q: pf_min(A - comb[q], W, Z) for q in primes}
    lam_all, gs = pf_min(A - sum(comb.values()), W, Z)
    cost = {q: lam0 - solo[q][0] for q in primes}
    additive = lam0 - sum(cost.values())
    nrm = float(gs @ W.Nm @ gs)
    at = {q: float(gs @ comb[q] @ gs) / nrm for q in primes}
    ov = {q: float(abs(gs @ W.Nm @ solo[q][1]) / math.sqrt(nrm * float(solo[q][1] @ W.Nm @ solo[q][1]))) for q in primes}
    print(f'N {N:2d}: lambda(no primes) {lam0:+.4e}; solo cost per prime ' + ', '.join(f'{q}: {cost[q]:+.3e}' for q in primes) +
          f';  additive prediction {additive:+.4e};  true lambda(all) {lam_all:+.4e}', flush=True)
    print(f'       at g*: Arch {float(gs @ A @ gs) / nrm:+.4e}, comb ' + ', '.join(f'{q}: {at[q]:+.3e}' for q in primes) +
          ';  overlap of each solo minimiser with g*: ' + ', '.join(f'{q}: {ov[q]:.3f}' for q in primes), flush=True)


print('\nleave one prime out (all the others kept):', flush=True)
for N in (4, 5, 6, 8, 10, 12):
    W = jw.Window(math.log(N), 'cosine'); Z = null_space(W.M0[None, :]); A = W.archzeta(); lam = vonmangoldt(N)
    primes = [q for q in range(2, N) if lam[q] > 0 and all(q % d for d in range(2, int(q ** 0.5) + 1))]
    comb = {q: W.comb([n for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q],
                      [lam[n] for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q]) for q in primes}
    full = pf_min(A - sum(comb.values()), W, Z)[0]
    loo = {q: pf_min(A - sum(c for p, c in comb.items() if p != q), W, Z)[0] for q in primes}
    # and each prime counted twice (an extra copy of its comb)
    dbl = {q: pf_min(A - sum(comb.values()) - comb[q], W, Z)[0] for q in primes}
    print(f'N {N:2d}: all {full:+.3e} | without ' + ', '.join(f'{q}: {loo[q]:+.3e}' for q in primes) +
          ' | one prime doubled ' + ', '.join(f'{q}: {dbl[q]:+.3e}' for q in primes), flush=True)
