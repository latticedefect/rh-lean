#!/usr/bin/env python3
"""Conditioning of the monomial Gram matrix of hM: G_jk = 2 a^{2j+2k+1}/(2j+2k+1), j,k < 45, a = log(2.99)/2.
Exact Fraction arithmetic (a replaced by the rational 0.5476366937).  Shows why a witness must be built in a
Legendre-type basis (G diagonal) and then transported: in the monomial basis the pivots of G alone span
~100 orders of magnitude."""
from fractions import Fraction
import math
a = Fraction(5476366937, 10**10)
n = 45
G = [[2 * a ** (2*j + 2*k + 1) / (2*j + 2*k + 1) for k in range(n)] for j in range(n)]
A = [r[:] for r in G]
piv = []
for k in range(n):
    d = A[k][k]; piv.append(d)
    for i in range(k + 1, n):
        f = A[i][k] / d
        for j in range(k + 1, n):
            A[i][j] -= f * A[k][j]
lg = [math.log10(p.numerator) - math.log10(p.denominator) for p in piv]
print("log10 of LDL pivots of the monomial Gram (j = 0..44):")
print(" ".join(f"{x:.1f}" for x in lg))
print(f"largest pivot 10^{max(lg):.1f}, smallest 10^{min(lg):.1f}; ratio 10^{max(lg)-min(lg):.1f}")
# Legendre check: pivots of G in the monomial basis are the norms of the monic orthogonal polys on [-a,a]
# (even part); the Legendre-normalised G is the identity (condition number 1).
