"""colour_cells (quick test, 2026-11-18; Tom: "show me a 197 level as well please it shouldn't be golden but I think its the
electron", "but the electron should have a defect a colour defect", "and it sits right inbetween 191 and 199"): the special
cells of every record level, read off the Lean data, against the thesis's colour-defect table.

Data: the 58 prime levels `c<q> : BrandtCert n` of Definitions/Def_RH_Tower_FillM8.lean (T_2 = B on the n supersingular classes
mod q, masses m_i = 6/|Aut_i/±1|), parsed by scripts/cuspview.levels.  For each level, from the Lean data alone:
  - the omega cell: the class of mass 2 (j = 0, Aut of order 6, CM by Z[omega]);
  - the i cell: the class of mass 3 (j = 1728, CM by Z[i]); it has one self-loop of T_2 (1 + i has norm 2);
  - the sqrt(-7) cell: the class with two self-loops ((1 +- sqrt(-7))/2, the two primes above 2);
  - the sqrt(-2) cell: a class of mass 6 with one self-loop (sqrt(-2) has norm 2).
Checked against the congruences that put each CM j among the supersingular ones (p inert or ramified in the CM field):
omega iff p = 2 mod 3, i iff p = 3 mod 4, sqrt(-7) iff (-7|p) = -1, sqrt(-2) iff (-2|p) = -1; and tr T_2 = number of loops.
So the pattern is a function of p mod 168 (168 = 3 * 8 * 7).
The thesis (thesis_other/04_substrate/chapter.md, "Colour balance and the shed", receipt 132) reads omega, i, sqrt(-7) as the
three force rings: the vacuum 167 sheds one of each (balanced), the electron level 197 the omega cell alone ("the colour ring
alone"), 263 omega and i, 349 sqrt(-7) and its cover; 191 sheds {omega, i}, 199 {sqrt(-7), i}.  Those readings are the
thesis's; this script checks only which cells each level has.
Pure Python, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/colour_cells.py
"""
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[os.pardir] * 5))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
os.chdir(ROOT)
from cuspview import levels  # noqa: E402


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def cells(lv):
    """The special cells of one level from its Lean data: {name: class index or None}, and the loop count."""
    n, m, B = lv['n'], lv['m'], lv['B']
    loops = [B[i][i] for i in range(n)]
    om = [i for i in range(n) if m[i] == 2]
    ii = [i for i in range(n) if m[i] == 3]
    s7 = [i for i in range(n) if loops[i] == 2]
    s2 = [i for i in range(n) if loops[i] == 1 and m[i] == 6]
    assert len(om) <= 1 and len(ii) <= 1 and len(s7) <= 1 and len(s2) <= 1, lv['q']
    assert all(loops[i] in (0, 1, 2) for i in range(n)), lv['q']
    assert all(loops[i] == 1 for i in ii), lv['q']                    # the i cell has its one loop
    assert all(loops[i] == 0 for i in om), lv['q']                    # Z[omega] has no element of norm 2
    c = {'ω': om[0] if om else None, 'i': ii[0] if ii else None, '√−7': s7[0] if s7 else None, '√−2': s2[0] if s2 else None}
    return c, sum(loops)


if __name__ == '__main__':
    L, bad, _ = levels()
    assert not bad
    rows, small = [], []
    for lv in L:
        q = lv['q']
        if q <= 13:       # j = 0, 1728, -3375, 8000 are not distinct mod q (1728 - 8000 = -2^7 7^2, 8000 + 3375 = 5^3 7 13, ...)
            small.append(q)
            continue
        c, tr = cells(lv)
        rule = {'ω': q % 3 == 2, 'i': q % 4 == 3, '√−7': leg(-7, q) == -1, '√−2': leg(-2, q) == -1}
        have = {k: v is not None for k, v in c.items()}
        assert have == rule, (q, have, rule)
        assert tr == have['i'] + 2 * have['√−7'] + have['√−2'], (q, tr)
        rows.append((q, lv['n'], [k for k in ('ω', 'i', '√−7') if have[k]], have['√−2'], tr))
    print(f'levels {small} left out (the CM j-invariants collide mod q). {len(rows)} levels: the ω cell (mass 2), the i cell (mass 3, one loop), the √−7 cell (two loops) and the √−2 cell '
          f'(mass 6, one loop) are present exactly by the congruences (p mod 3, 4, 7, 8), and tr T₂ = loops, at every level.')
    by = {}
    for q, n, ring, s2, tr in rows:
        by.setdefault(tuple(ring), []).append(q)
    for k in sorted(by, key=lambda k: (-len(k), k)):
        print(f"  {{{', '.join(k) or '—'}}}: {by[k]}")
    print('\n| q | classes | q mod 168 | force-ring cells (ω, i, √−7) | √−2 cell | tr T₂ |')
    for q, n, ring, s2, tr in rows:
        if q in (23, 29, 31, 163, 167, 191, 193, 197, 199, 211, 263):
            print(f"| {q} | {n} | {q % 168} | {', '.join(ring) or 'none'} | {'yes' if s2 else ''} | {tr} |")
