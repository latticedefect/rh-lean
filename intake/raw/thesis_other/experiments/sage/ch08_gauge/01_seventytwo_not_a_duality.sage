# =============================================================================
# Chapter 8 §8.3 — the 72/72 count coincidence is NOT a duality (negative result).
# =============================================================================
# Old-thesis §5.5 "Negative results": the neutral sector (72 roots) and the
# colored-integer sector (12 B3 + 60 mixed = 72) have the same count, but there
# is no natural coordinate bijection between them — the swap (0↔3,1↔4,2↔5)
# preserves E8 yet maps only 60/72 neutral roots to colored. Both 72s are forced
# by the C3 action on the 112 integer roots through structurally DIFFERENT
# constraints; the coincidence is arithmetic, not a symmetry.
#
# Convention (from legacy paper_gold/verification/83_duality_gravity_channels.sage):
# C3 = 3-cycle on coords (0,1,2) only; neutral = C3-fixed; colored = moved.
# TIER: computation-grade negative result (honest catch).
# =============================================================================

roots = []
for i in range(8):
    for j in range(i+1, 8):
        for si in [1,-1]:
            for sj in [1,-1]:
                v = vector(QQ,8); v[i]=si; v[j]=sj; roots.append(v)
from itertools import product as iprod
for signs in iprod([QQ(1)/2, QQ(-1)/2], repeat=8):
    if sum(1 for s in signs if s<0) % 2 == 0:
        roots.append(vector(QQ, signs))
assert len(roots) == 240
idx = {tuple(r): i for i,r in enumerate(roots)}

def c3(v):
    w = vector(QQ,8); w[0]=v[1]; w[1]=v[2]; w[2]=v[0]
    for i in range(3,8): w[i]=v[i]
    return w
neutral = set(i for i in range(240) if tuple(c3(roots[i]))==tuple(roots[i]))
colored = set(range(240)) - neutral

def classify(i):
    r = roots[i]
    if r[0] in [QQ(1)/2, QQ(-1)/2]:
        return 'spinor_N' if i in neutral else 'half_C'
    nz = [k for k in range(8) if r[k]!=0]; lo,hi = min(nz),max(nz)
    if hi <= 2: return 'B3'
    if lo >= 3: return 'D5'
    return 'mixed'

n_D5 = sum(1 for i in neutral if classify(i)=='D5')
n_sp = sum(1 for i in neutral if classify(i)=='spinor_N')
colored_int = [i for i in colored if classify(i) in ['B3','mixed']]
n_B3 = sum(1 for i in colored if classify(i)=='B3')
n_mix = sum(1 for i in colored if classify(i)=='mixed')
print("neutral (C3-fixed):", len(neutral), "= D5", n_D5, "+ spinor", n_sp)
print("colored integer:", len(colored_int), "= B3", n_B3, "+ mixed", n_mix)
assert len(neutral)==72 and n_D5==40 and n_sp==32
assert len(colored_int)==72 and n_B3==12 and n_mix==60

def swap(v):  # 0<->3, 1<->4, 2<->5, fix 6,7
    w = vector(QQ,8)
    w[0]=v[3]; w[1]=v[4]; w[2]=v[5]; w[3]=v[0]; w[4]=v[1]; w[5]=v[2]; w[6]=v[6]; w[7]=v[7]
    return w
rootset = set(tuple(r) for r in roots)
assert all(tuple(swap(r)) in rootset for r in roots)   # swap preserves E8
n_to_c = sum(1 for i in neutral if idx[tuple(swap(roots[i]))] in colored)
print("swap (0<->3,1<->4,2<->5) preserves E8: 240/240")
print("  maps neutral -> colored:", n_to_c, "/ 72   (NOT 72 -> no bijection)")
assert n_to_c == 60
print("\nNEGATIVE RESULT confirmed: 72=72 is an arithmetic coincidence, not a duality (60/72).")
