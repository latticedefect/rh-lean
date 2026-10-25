#!/usr/bin/env sage
"""
Receipt 185b: LIOUVILLE q = -1/√p vs LEE-YANG ZERO RADII

At s=1/2: the Liouville factor evaluates Z_p at q = -p^{-1/2}.
|q| = 1/√p. Receipt 184 found Lee-Yang zeros cluster at |q| = 1/√2.
At p=2: |q| = 1/√2 EXACTLY — on the zero circle.
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 185b — LIOUVILLE q vs LEE-YANG RADII")
    print("=" * 74)

    print("\n  %5s  %10s  %10s  %10s  %10s" %
          ("p", "q=-1/√p", "|q|", "1/√2", "|q| - 1/√2"))
    print("  " + "-" * 48)

    inv_sqrt2 = 1.0 / math.sqrt(2)

    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
              53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 107, 167]:
        q = -1.0 / math.sqrt(p)
        diff = abs(q) - inv_sqrt2
        tag = " <-- EXACT" if abs(diff) < 1e-10 else ""
        print("  %5d  %10.6f  %10.6f  %10.6f  %+10.6f%s" %
              (p, q, abs(q), inv_sqrt2, diff, tag))

    print("\nDONE")
