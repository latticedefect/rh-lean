"""
mnode_check.sage (2026-09-27)
Mval/2^200 +- Merr/2^200 (engine_mirror.py, mirror of RHClose/MNode.lean) against
m(tau) - mu = Re psi(1/4 + i tau/2) - Re psi(1/4 + 45i/2) + sqrt2 log2 (1 - cos(tau log 2)) (mpmath, 60 digits).
"""
import mpmath as mp
import engine_mirror as e
mp.mp.dps = 60
S = mp.mpf(2) ** 200
def ak(t): return mp.re(mp.digamma(mp.mpf(1)/4 + 1j * t / 2))
for (P, Q) in [(0, 1), (3, 16), (7, 1), (3 * 2**68 + 12345, 2**68), (45, 1), (1234567, 27500)]:
    t = mp.mpf(P) / Q
    ex = ak(t) - ak(45) + mp.sqrt(2) * mp.log(2) * (1 - mp.cos(t * mp.log(2)))
    v, er = e.Mval(P, Q), e.Merr(P, Q)
    dev = abs(ex - mp.mpf(v) / S)
    print(f"tau={mp.nstr(t, 10)} m-mu={mp.nstr(ex, 22)} dev={mp.nstr(dev, 4)} Merr={mp.nstr(mp.mpf(er) / S, 4)} inside={dev <= mp.mpf(er) / S}")
