import sys
sys.path.insert(0, '/private/tmp/claude-501/s/824713970963/scratchpad/dig2/constants')
from grammar_test import *
for qlist, label in ((Q_G1,'G1'),(Q_G2,'G2')):
    A, vals = grammar(qlist)
    for tgt, nm in ((mp.mpf(2)/3,'2/3'), (1/mp.sqrt(72),'1/sqrt72'), (mp.mpf(9)/8,'9/8'), (mp.mpf(1)/4,'1/4')):
        names = [n for n,x in vals if abs(x - tgt) < mp.mpf('1e-30')]
        print(label, nm, len(names), names[:12])
    # count simple rationals p/r with p,r<=20 hit exactly
    from fractions import Fraction
    fr = set(Fraction(p,r) for p in range(1,21) for r in range(1,21))
    vs = set(mp.nstr(x,20) for n,x in vals)
    hitfr = [f for f in fr if mp.nstr(mp.mpf(f.numerator)/f.denominator,20) in vs]
    print(label, 'simple rationals p/r (p,r<=20) exactly present:', len(hitfr), 'of', len(fr))
