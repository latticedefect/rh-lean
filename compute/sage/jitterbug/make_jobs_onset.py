"""make_jobs_onset (NOT registered; post-hoc follow-up to the grid): fine t near the two arithmetic points of path A, a in {2, 2.5, 3}.
Usage: python3 make_jobs_onset.py <receipt dir>"""
import sys
R = sys.argv[1]
ts = [0.005, 0.01, 0.02, 0.03, 0.04, 0.06, 0.08]
ts = ts + [round(1 - x, 3) for x in ts]
for t in sorted(ts):
    for a in (2, 2.5, 3):
        print(f"1 {t:.3f} {a} {int(40 + 30 * a)},{int(60 + 30 * a)} {R}/data_onset/c1_t{t:.3f}_a{a}.json")
