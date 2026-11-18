# zeros.py -- quick test (zero_side_minima, 2026-11-17): the ordinates of the first N zeros of zeta, mpmath.zetazero at
# 45 digits, 4 processes. Usage: sage -python zeros.py <N0> <N1> <out.json>   (zeros N0..N1 inclusive, appended/merged)
import sys, json, os, time
from multiprocessing import get_context


def _one(n):
    import mpmath as mp
    mp.mp.dps = 45
    return n, mp.nstr(mp.zetazero(n).imag, 45)


if __name__ == '__main__':
    n0, n1, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    have = json.load(open(out)) if os.path.exists(out) else {}
    todo = [n for n in range(n0, n1 + 1) if str(n) not in have]
    t0 = time.time()
    with get_context('spawn').Pool(4) as pool:
        for k, (n, g) in enumerate(pool.imap_unordered(_one, todo, chunksize=8)):
            have[str(n)] = g
            if k % 500 == 0: print(f'{k}/{len(todo)} {time.time() - t0:.0f}s', flush=True)
    json.dump(dict(sorted(have.items(), key=lambda t: int(t[0]))), open(out, 'w'), indent=0)
    print(f'done {len(have)} zeros, {time.time() - t0:.0f}s')
