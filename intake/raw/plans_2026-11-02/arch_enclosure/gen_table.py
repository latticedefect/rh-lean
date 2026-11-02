#!/usr/bin/env python3
"""arch_enclosure: emit the 12-digit unit-mesh step table (Lean list literals) for ArchEnclosure.lean, Part 9.
loTab[i] = floor(lowerK(i) * 1e12)/1e12,  hiTab[i] = ceil(upperK(i) * 1e12)/1e12, i = 0..45 (exact Fractions)."""
import math
from fractions import Fraction as F
from node_table import lowerupper

def fl(x):
    return math.floor(x * 10**12)

def ce(x):
    return math.ceil(x * 10**12)

lo, hi = [], []
for t in range(46):
    l, h = lowerupper(t)
    lo.append(fl(l)); hi.append(ce(h))
def lit(xs):
    return "[" + ", ".join(f"({x} : ℚ) / 10 ^ 12" for x in xs) + "]"
print("def loTab : List ℚ :=\n  " + lit(lo))
print("def hiTab : List ℚ :=\n  " + lit(hi))
