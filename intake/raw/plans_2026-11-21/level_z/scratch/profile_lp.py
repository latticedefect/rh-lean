# Quick test (not a receipt). Every reading of the "plaquette" Z (reduced cycles, link phases, a signed pair of products)
# gives Z = prod_d d^{R(d)} for a signed integer distance profile R: log Z = sum_d R(d) log d, v_p(Z) = sum_k D_{p^k},
# D_q = sum_{j>=1} R(jq). Z is a valid auxiliary for the Gz door with no knowledge of the primes when
# D_q >= m (x/q - 1)^+ for every integer q >= 2 (then every v_p >= 0, so Z is an integer, and m Sz(x) <= log Z).
# The door gives Gz(x) <= E/m, E = log Z - m (x log x - (1+gamma) x).
# Unrestricted, the LP's optimum is the Moebius profile, with E = m Gz exactly (its dual is unique: y_q = Lambda(q)); that
# profile needs the primes to evaluate. Here R is restricted to B piecewise-linear hats on knots spaced L*T/B integers apart,
# too coarse to see individual integers, so log Z is a smooth sum computable without primes. m = 1, x = xi * L.
import numpy as np, sys
from scipy.optimize import linprog
GAMMA = 0.5772156649015329

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]

def Gz(x, P):
    tot = 0.0
    for p in P:
        if p > x: break
        lp = np.log(p); q = p
        while q <= x:
            tot += lp * (x / q - 1); q *= p
    return tot - x * np.log(x) + (1 + GAMMA) * x

def hats(t, B, T):
    knots = np.linspace(0, T, B + 1); w = T / B
    return np.maximum(0.0, 1 - np.abs(t[:, None] - knots[None, :]) / w)        # shape (len t, B+1)

def setup(L, T, B):
    dmax = int(T * L)
    d = np.arange(1, dmax + 1)
    H = hats(d / L, B, T)                         # R(d) = H a
    obj = (H * np.log(d)[:, None]).sum(axis=0)    # log Z = obj . a
    qs = np.arange(2, dmax + 1)
    C = np.zeros((len(qs), B + 1))
    for i, q in enumerate(qs):
        C[i] = H[q - 1::q].sum(axis=0)            # D_q = sum_j R(jq)
    return qs, C, obj

def solve(L, T, B, xi, sign, P):
    qs, C, obj = setup(L, T, B)
    x = xi * L
    rhs = np.maximum(x / qs - 1, 0.0)
    bounds = [(0, None)] * (B + 1) if sign else [(None, None)] * (B + 1)
    bounds[-1] = (0, 0)                           # R vanishes at t = T
    r = linprog(obj, A_ub=-C, b_ub=-rhs, bounds=bounds, method='highs')
    if r.status != 0:
        return None
    E = r.fun - (x * np.log(x) - (1 + GAMMA) * x)
    return x, E, Gz(x, P), r.x

if __name__ == "__main__":
  P = primes_upto(20000)
  L, T = 3000, 2.5
  print(f"L = {L}, T = {T}; Vandermonde (positive-definite) optimum c* = 0.008289; sin autocorrelation 0.00859")
  print(f"{'B':>4} {'sign':>7} {'best xi':>8} {'x':>7} {'E':>10} {'c = E/x':>9} {'Gz(x)':>8} {'(E - Gz)/x':>11}")
  for B in [5, 10, 20, 40, 80]:
      for sign in [True, False]:
          best = None
          for xi in np.linspace(0.30, 1.20, 37):
              s = solve(L, T, B, xi, sign, P)
              if s and (best is None or s[1] / s[0] < best[1] / best[0]):
                  best = (s[0], s[1], s[2], xi)
          x, E, g, xi = best
          print(f"{B:>4} {('R>=0' if sign else 'signed'):>7} {xi:>8.3f} {x:>7.0f} {E:>10.3f} {E / x:>9.5f} {g:>8.3f} {(E - g) / x:>11.5f}",
                flush=True)
