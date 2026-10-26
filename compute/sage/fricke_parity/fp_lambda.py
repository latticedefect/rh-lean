"""fp_lambda.py -- (i)(b): zeros of the two Fricke-sector functions Lambda_pm = Lambda_S pm Lambda_D on the level's line Re s = 1.
On Re s = 1, Lambda_D(1+it) = conj Lambda_S(1+it) (Lambda_S(s) = eps Lambda_D(2-s), real rows), so Lambda_+ = 2 Re Lambda_S and
Lambda_- = 2i Im Lambda_S there.  Lambda_S by the approximate functional equation with split A (mpmath):
  Lambda_S(s) = sum S(n)(X/n)^s Gamma(s, nA/X) + eps sum D(n)(X/n)^{2-s} Gamma(2-s, n/(AX)),  X = sqrt(p)/2pi.
eps is fixed by A-independence (A = 1 vs 1.25).  Usage: sage -python fp_lambda.py p T step NPROC -> fpl_<p>.json"""
import sys, os, json, math, time
import multiprocessing as mpc
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
p = int(sys.argv[1]); T = float(sys.argv[2]); STEP = float(sys.argv[3]); NPROC = int(sys.argv[4])
mp.mp.dps = 40
A = json.load(open(os.path.join(HERE, 'fpa_%d.json' % p)))
S = A['rows']['S']; D = A['rows']['D']
X = mp.sqrt(p) / (2 * mp.pi)
NMAX = min(len(S) - 1, int(float(X) * (math.pi * T / 2 + 60)))
T0 = time.time()


def lam(s, Asplit=1, eps=1):
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NMAX + 1):
        if S[n] != 0: tot += S[n] * (X / n) ** s * mp.gammainc(s, n * Asplit / X)
        if D[n] != 0: tot += eps * D[n] * (X / n) ** (2 - s) * mp.gammainc(2 - s, n / (Asplit * X))
    return tot


def work(t):
    mp.mp.dps = 40
    return t, lam(mp.mpc(1, t))


if __name__ == '__main__':
    res = {'p': p, 'NMAX': NMAX, 'T': T, 'step': STEP}
    s0 = mp.mpc(0.8, 3.1)
    chk = {}
    for eps in (1, -1):
        a1 = lam(s0, 1, eps); a2 = lam(s0, mp.mpf(1.25), eps)
        chk[eps] = float(abs(a1 - a2) / abs(a1))
    eps = min(chk, key=chk.get)
    res['A-independence rel. diff for eps = +1 / -1'] = [chk[1], chk[-1]]
    res['eps'] = eps
    print('p=%d NMAX=%d  A-independence: eps=+1 %.2e, eps=-1 %.2e' % (p, NMAX, chk[1], chk[-1]), flush=True)
    assert eps == 1, "Fricke sign not +1"
    ts = [STEP * (k + 0.5) for k in range(int(T / STEP))]
    with mpc.get_context('fork').Pool(NPROC) as pool:
        vals = pool.map(work, ts, chunksize=8)
    vals.sort()
    re = [float(mp.re(v)) for _, v in vals]; im = [float(mp.im(v)) for _, v in vals]
    args = [float(mp.arg(v)) for _, v in vals]
    # unwrap
    un = [args[0]]
    for a in args[1:]:
        d = a - (un[-1] % (2 * math.pi) if False else 0)
        prev = un[-1]
        k = round((prev - a) / (2 * math.pi))
        cand = a + 2 * math.pi * k
        un.append(cand)
    def sign_changes(x, upto):
        return sum(1 for i in range(1, len(x)) if ts[i] <= upto and x[i - 1] * x[i] < 0)
    def Nsm(Tv, C):
        return float((Tv * mp.log(mp.sqrt(C) / (2 * mp.pi)) + mp.im(mp.loggamma(mp.mpc(1, Tv)))) / mp.pi)
    tab = []
    for Tv in (5, 10, 15, 20, 25, 30):
        if Tv > T: continue
        idx = max(i for i in range(len(ts)) if ts[i] <= Tv)
        tab.append(dict(T=Tv, zeros_Lambda_plus=sign_changes(re, Tv), zeros_Lambda_minus=sign_changes(im, Tv),
                        darg_over_pi=(un[idx] - un[0]) / math.pi, Nsm_p=Nsm(Tv, p), Nsm_108=Nsm(Tv, 108)))
        print(tab[-1], flush=True)
    res['table'] = tab
    res['seconds'] = time.time() - T0
    json.dump(res, open(os.path.join(HERE, 'fpl_%d.json' % p), 'w'), indent=1)
    print('done %.1fs' % (time.time() - T0))
