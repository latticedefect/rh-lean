"""make_jobs_post (NOT registered; post-hoc follow-up, after the registered tiers S, B, O were read).  Usage: python3 make_jobs_post.py <receipt dir>
P1: finer sqrt(2)-ladder of delta around c_H = 2, 3, 5, 11; P2: coarser ladder around 17, 41 at larger a; P3: onset scan at fractional c."""
import sys
R = sys.argv[1]
def J(a): return f"{int(40 + 30 * a)},{int(60 + 30 * a)}"
def line(c, a): return f"{c:.5f} 1 {a:g} {J(a)} {R}/data_post/c{c:.5f}_a{a:g}.json"
seen = set()
def emit(c, a):
    k = (round(c, 5), a)
    if k in seen: return
    seen.add(k); print(line(c, a))
for cH, kmax in ((2, 16), (3, 16), (5, 16), (11, 21)):
    for k in range(kmax + 1):
        d = 0.0005 * 2 ** (k / 2)
        for s in (1, -1):
            for a in (2, 2.5, 3, 3.5): emit(cH + s * d, a)
for cH in (17, 41):
    for k in range(19):
        d = 0.005 * 2 ** (k / 2)
        for s in (1, -1):
            for a in (3, 3.5, 4): emit(cH + s * d, a)
for c in (25.2, 25.5, 25.8, 33.2, 33.5, 33.8, 41.2, 41.5, 41.8, 50.5, 60.5):
    for i in range(8): emit(c, 2.75 + 0.25 * i)
