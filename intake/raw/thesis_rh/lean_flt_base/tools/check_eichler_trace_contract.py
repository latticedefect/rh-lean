#!/usr/bin/env python3
"""Exact rational probe of the current RHClose trace-formula contract.

This reproduces the finite sums in BrandtEichlerTrace.lean. It is a
computational receipt, not a Lean proof or a corrected trace formula.
"""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / "lean_rh_final/RHClose/BrandtEichlerTrace.lean"


@lru_cache(None)
def reduced_forms(discriminant):
    result = []
    # Literal bounds and predicates from hurwitzClassNumber.
    for a in range(1, discriminant + 1):
        for b in range(-discriminant, discriminant + 1):
            numerator = b * b + discriminant
            c = numerator // (4 * a)
            if numerator % (4 * a) or not abs(b) <= a <= c:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            weight = (Fraction(1, 2) if b == 0 and a == c else
                      Fraction(1, 3) if b == a and a == c else Fraction(1))
            result.append((a, b, c, weight))
    return result


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def probe(p, n):
    assert prime(p) and prime(n) and p != n
    rank = p // 12 + int(p % 3 == 2) + int(p % 4 == 3)
    assert rank == 1
    terms = []
    total = Fraction(0)
    for s in range(-2 * n, 2 * n + 1):
        if s * s > 4 * n:
            continue
        discriminant = 4 * n - abs(s) ** 2
        if discriminant == 0:
            term = Fraction(p - 1, 24)
        else:
            h = sum((form[3] for form in reduced_forms(discriminant)), Fraction(0))
            symbol = pow((-discriminant) % p, (p - 1) // 2, p)
            if symbol == p - 1:
                symbol = -1
            term = h * Fraction(1 - symbol, 2)
        total += term
        if term:
            terms.append({"s": s, "discriminant": discriminant, "term": str(term)})
    # In dimension one, the good-prime Ward row-sum identity fixes the trace.
    ward_trace = n + 1
    return {
        "level": p, "index": n, "rank_from_ssH_eq": rank,
        "formula_trace": str(total), "rank_one_ward_trace": ward_trace,
        "difference": str(total - ward_trace), "terms": terms,
    }


if __name__ == "__main__":
    result = {
        "status": "exact rational computation; not kernel checked",
        "source": str(SOURCE), "source_sha256": sha256(SOURCE.read_bytes()).hexdigest(),
        "cases": [probe(5, 19), probe(7, 37)],
        "discriminant_75_forms": [
            [a, b, c, str(weight)] for a, b, c, weight in reduced_forms(75)
        ],
    }
    print(json.dumps(result, indent=2))
