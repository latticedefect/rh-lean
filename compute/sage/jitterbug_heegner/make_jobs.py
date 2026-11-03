"""make_jobs (registered: compute/receipts/2026-11-03_jitterbug_heegner/proposal.md).  Usage: python3 make_jobs.py <receipt dir> <S|B|O>
Prints job lines '<c> 1 <a> <J1,J2> <out.json>' for compute/sage/jitterbug/jitterbug.py (t = 1: Q = x^2 + xy + c y^2)."""
import sys
R, tier = sys.argv[1], sys.argv[2]
HEEG = (1, 2, 3, 5, 11, 17, 41)
def J(a): return f"{int(40 + 30 * a)},{int(60 + 30 * a)}"
def line(c, a, d): return f"{c:.3f} 1 {a:g} {J(a)} {R}/{d}/c{c:.3f}_a{a:g}.json"
if tier == 'S':
    cs = sorted({1 + 0.25 * i for i in range(21)} | {11.0, 17.0, 41.0})
    for c in cs:
        for a in (1, 1.5, 2, 2.5):
            print(line(c, a, 'data'))
elif tier == 'B':
    deltas = [0.005, 0.01, 0.02, 0.04, 0.08, 0.16, 0.32, 0.64, 1.28]
    seen = set()
    for cH in HEEG:
        cs = [float(cH)]
        for d in deltas:
            cs.append(cH + d)
            if cH - d >= 1 - 1e-12: cs.append(cH - d)
        for c in cs:
            for a in ((2, 2.5, 3) if c != cH else (3,)):
                k = (round(c, 3), a)
                if k in seen: continue
                seen.add(k); print(line(c, a, 'data_band'))
elif tier == 'O':
    for c in (1.5, 2.5, 4.5, 7.5, 12.5, 20.5, 33.5):
        for i in range(11):
            print(line(c, 0.75 + 0.25 * i, 'data_onset'))
