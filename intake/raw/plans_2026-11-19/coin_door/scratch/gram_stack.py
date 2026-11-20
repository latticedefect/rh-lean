"""Quick test (not a receipt): does the memory stack? Tom, 2026-11-20: "yeah its the memory and they stack".
The phase theta (the memory) passes n*pi at the Gram point g_n. Gram's law: (-1)^n Z(g_n) > 0, i.e. the coin flips once in
each Gram interval, so the flips stack up to theta(T)/pi + 1 ~ N(T) (the owed count). Rosser blocks: runs of Gram intervals
between two "good" Gram points; Rosser's rule: a block of k intervals holds k sign changes (the missed flip is paid inside
the block). Measured for n < NMAX: the share of good Gram points, blocks with fewer sign changes than intervals (unpaid),
and sign changes of Z found against floor(theta/pi) + 1. mpmath (siegelz, grampoint), 15 processes.
Run: sage -python intake/raw/plans_2026-11-19/coin_door/scratch/gram_stack.py"""
import mpmath as mp
from multiprocessing import Pool
NMAX = 20000
SUB = 8                      # sign samples inside each Gram interval to count flips


def interval(n):
    mp.mp.dps = 20
    a, b = mp.grampoint(n - 1), mp.grampoint(n)
    za = mp.siegelz(a)
    zs = [mp.siegelz(a + (b - a) * k / SUB) for k in range(1, SUB + 1)]
    flips = sum(1 for u, v in zip([za] + zs[:-1], zs) if u * v < 0)
    return n, float(zs[-1]), flips


if __name__ == '__main__':
    with Pool(15) as pool:
        rows = sorted(pool.map(interval, range(1, NMAX + 1), chunksize=200))
    good = [((-1) ** n) * z > 0 for n, z, _ in rows]
    print(f"Gram points g_1 .. g_{NMAX}: Gram's law holds at {sum(good) / len(good):.1%}")
    # Rosser blocks between consecutive good Gram points
    idx = [n for (n, _, _), g in zip(rows, good) if g]
    fl = {n: f for n, _, f in rows}
    unpaid = 0; blocks = 0; maxk = 0
    for a, b in zip(idx, idx[1:]):
        k = b - a; blocks += 1; maxk = max(maxk, k)
        if sum(fl[m] for m in range(a + 1, b + 1)) < k:
            unpaid += 1
    print(f"Rosser blocks: {blocks}, longest {maxk} intervals, blocks with fewer flips than intervals: {unpaid}")
    print(f"sign changes of Z in (g_0, g_{NMAX}]: {sum(f for _, _, f in rows)} against the {NMAX} Gram intervals")
