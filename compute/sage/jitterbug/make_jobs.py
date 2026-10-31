"""make_jobs: write the job list for the registered grid (stdout). Usage: python3 make_jobs.py <receipt dir> [extra]"""
import sys
R = sys.argv[1]
extra = len(sys.argv) > 2
A = (3.0, 3.5, 4.0) if extra else (1, 1.5, 2, 2.5)
for c, n, step in ((1, 21, 0.05), (2, 11, 0.1)):
    for i in range(n):
        t = i * step
        for a in A:
            print(f"{c} {t:.2f} {a} {int(40 + 30 * a)},{int(60 + 30 * a)} {R}/data/c{c}_t{t:.2f}_a{a}.json")
