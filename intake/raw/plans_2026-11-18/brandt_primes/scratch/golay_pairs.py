"""golay_pairs (quick test, 2026-11-18; Tom: "isn't there more pairs from the golay code", "and hamming"): which levels pair with the Golay prime
23, and how many pairs the 58 record levels have, under three rules, from the record's T₂ data (Definitions/Def_RH_Tower_FillM8.lean
via scripts/cuspview.levels; Fricke sectors and exact polynomial division via scripts/brandtview):
  join      every T₂ block of q, with its Fricke sign, divides q′'s (the rule of map23_67 and dag/viewer/brandt.html);
  unsigned  every T₂ block of q divides q′'s whole cusp polynomial, Fricke sign ignored (a T₂-equivariant map, not Fricke's);
  share     q and q′ have a cusp block in common (any sign): an eigenline of q has a twin at q′.
Pure Python, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/golay_pairs.py"""
import os, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[os.pardir] * 5))
sys.path.insert(0, os.path.join(ROOT, 'scripts')); os.chdir(ROOT)
from cuspview import levels  # noqa: E402
from brandtview import sectors, pdiv, blocks_of  # noqa: E402


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


L, bad, _ = levels()
S, cusp, blk = {}, {}, {}
for l in L:
    q, sec = l['q'], sectors(l)
    ev = pdiv(sec[1]['poly'], [1, -3])           # the even sector without the photon x − 3
    S[q] = {1: ev, -1: sec[-1]['poly']}
    cusp[q] = pmul(ev, sec[-1]['poly'])
    roots_e = [r for r in sec[1]['roots']]
    roots_e.remove(min(roots_e, key=lambda r: abs(r - 3)))
    blk[q] = {(tuple(b['c']), sg)
              for sg, (p, rs) in ((1, (ev, roots_e)), (-1, (sec[-1]['poly'], sec[-1]['roots']))) for b in blocks_of(p, rs)}
qs = sorted(S)
join = [(a, b) for a in qs for b in qs if a < b and a != 13 and all(pdiv(S[b][sg], S[a][sg]) is not None for sg in (1, -1))]
uns = [(a, b) for a in qs for b in qs if a < b and a != 13 and pdiv(cusp[b], cusp[a]) is not None]
share = [(a, b) for a in qs for b in qs if a < b and {x[0] for x in blk[a]} & {x[0] for x in blk[b]}]
print(f'{len(qs)} levels; joins (signed): {len(join)} {join}')
print(f'unsigned (T₂ only, Fricke ignored): {len(uns)} {uns}')
print(f'levels sharing a cusp block with some other level: {len(share)} pairs')
g23 = [b for b in qs if b != 23 and {x[0] for x in blk[23]} & {x[0] for x in blk[b]}]
print(f'23 (Golay prime) shares its block with: {[(b, sorted("even" if s == 1 else "odd" for (p, s) in blk[b] if p in {x[0] for x in blk[23]})) for b in g23]}')
print('23 blocks:', blk[23])
print('Hamming (QR mod 7, D = 8): level 7 is not among the record levels; X₀(7) has genus 0, so its Brandt module is the photon alone'
      ' (one class), like level 13 here, and it maps into every level with nothing else to match.')
print('13 blocks:', blk[13], '(photon only)')
