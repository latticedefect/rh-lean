#!/usr/bin/env python3
"""arch_enclosure helper (stdlib only): the polynomial inequalities behind the rho_m comparisons.
For each comparison  L <= R  among A^-(2m+1) and rho_m (A) it forms the numerator of R-L over the common denominator
D = A^p * prod_{i=-M..M}(A+i), shifts A = 5 + s and prints the coefficients (all >= 0 means `positivity` closes it)."""
from fractions import Fraction as F

def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def pscale(a, c):
    return [c * x for x in a]

def ppow(a, k):
    r = [F(1)]
    for _ in range(k):
        r = pmul(r, a)
    return r

def lin(i):  # A + i
    return [F(i), F(1)]

def prod_range(lo, hi):
    r = [F(1)]
    for i in range(lo, hi + 1):
        r = pmul(r, lin(i))
    return r

def shift(poly, a0):  # A = a0 + s
    r = [F(0)]
    base = [F(a0), F(1)]
    pw = [F(1)]
    for c in poly:
        r = padd(r, pscale(pw, c))
        pw = pmul(pw, base)
    return r

# terms: ('pow', k) = A^-k ; ('rho', m) = rho_m
def num_for(terms, M, p):
    """terms: list of (coef, kind, idx) representing sum coef*f ; returns numerator over D = A^p * prod_{-M..M}(A+i)"""
    D = pmul(ppow([F(0), F(1)], p), prod_range(-M, M))
    N = [F(0)]
    for c, kind, idx in terms:
        if kind == 'pow':
            # D / A^idx
            part = pmul(ppow([F(0), F(1)], p - idx), prod_range(-M, M))
        else:
            part = pmul(ppow([F(0), F(1)], p), prod_range(-M, M)) 
            # divide by prod_{-idx..idx}: multiply the rest
            rest = [F(1)]
            for i in range(-M, M + 1):
                if abs(i) > idx:
                    rest = pmul(rest, lin(i))
            part = pmul(ppow([F(0), F(1)], p), rest)
        N = padd(N, pscale(part, F(c)))
    return N

def report(name, terms, M, p):
    N = num_for(terms, M, p)
    S = shift(N, 5)
    while S and S[-1] == 0:
        S.pop()
    neg = [i for i, c in enumerate(S) if c < 0]
    print(f"{name}: degree {len(S)-1}, negative shifted coefficients at {neg}")
    return S

if __name__ == "__main__":
    # R - L >= 0
    report("r3a: A^-3 - (rho1 - rho2)", [(1, 'pow', 3), (-1, 'rho', 1), (1, 'rho', 2)], 2, 3)
    report("r3b: (rho1 - rho2 + 5 rho3) - A^-3", [(1, 'rho', 1), (-1, 'rho', 2), (5, 'rho', 3), (-1, 'pow', 3)], 3, 3)
    report("r5a: A^-5 - (rho2 - 5 rho3)", [(1, 'pow', 5), (-1, 'rho', 2), (5, 'rho', 3)], 3, 5)
    report("r5b: rho2 - A^-5", [(1, 'rho', 2), (-1, 'pow', 5)], 2, 5)
    report("r7a: A^-7 - (rho3 - 14 rho4)", [(1, 'pow', 7), (-1, 'rho', 3), (14, 'rho', 4)], 4, 7)
    report("r7b: rho3 - A^-7", [(1, 'rho', 3), (-1, 'pow', 7)], 3, 7)
    report("r9: rho4 - A^-9", [(1, 'rho', 4), (-1, 'pow', 9)], 4, 9)
    report("r3c: A^-3 - ... (a3 <= rho1)", [(1, 'rho', 1), (-1, 'pow', 3)], 1, 3)
