# Shared helpers for level_explicit (2026-10-24). Pure numpy/scipy; data from ../brandt_rows (via fz_common) and
# ../forward_zeros/zeros_<p>.json, ../joint_weil/lfun_zeros.json, dual_<p>.json (le_dual.py).
import sys, os, math, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "forward_zeros")); sys.path.insert(0, os.path.join(HERE, "..", "joint_weil"))
import numpy as np
from fz_common import load, QR, band_alpha

def logderiv_coeffs(a):
    """c with -P'/P = sum c(n) n^-s for P = sum a(n) n^-s, a(1) != 0: c = (a log) * a^{-1}, by
    c(n) a(1) = a(n) log n - sum_{d | n, d < n} c(d) a(n/d)."""
    M = len(a) - 1
    c = np.zeros(M + 1); acc = np.zeros(M + 1)
    lg = np.log(np.maximum(np.arange(M + 1), 1))
    for n in range(1, M + 1):
        c[n] = (a[n] * lg[n] - acc[n]) / a[1]
        if c[n] != 0.0 and 2 * n <= M:
            k = M // n
            acc[2 * n::n][:k - 1] += c[n] * a[2:k + 1]
    return c

def a_eta(M):
    """coefficients of eta(6z) eta(18z) = q prod (1-q^6n)(1-q^18n), n <= M (weight 1, level 108; = L(eta))."""
    # Euler: prod(1-x^n) = sum_k (-1)^k x^{k(3k-1)/2}
    def pent(step, M):
        e = np.zeros(M + 1)
        k = 0
        while True:
            done = True
            for kk in ((k, -k) if k else (0,)):
                m = step * kk * (3 * kk - 1) // 2
                if m <= M: e[m] += (-1) ** abs(kk); done = False
            if done and k > 0: break
            k += 1
        return e
    A = pent(6, M); B = pent(18, M)
    C = np.convolve(A, B)[:M]           # coefficient of q^(n-1)
    out = np.zeros(M + 1); out[1:] = C[:M]
    return out

def zeros_level(p):
    Z = json.load(open(os.path.join(HERE, "..", "forward_zeros", "zeros_%d.json" % p)))
    strip = [complex(z["re"], z["im"]) for z in Z["eta"]["zeros"] for _ in range(z["mult"])]
    triv = [complex(z["re"], z["im"]) for z in Z["triv"]["zeros"] for _ in range(z["mult"])]
    far = []
    fn = os.path.join(HERE, "dual_%d.json" % p)
    if os.path.exists(fn):
        for z in json.load(open(fn))["far_zeros"]:
            if z["src"] != "dirichlet": continue
            s = complex(z["s_re"], abs(z["s_im"]))
            if s.real < -0.993 + 1e-6 or all(abs(s - u) > 1e-6 for u in strip):
                if s.real < -0.98: far.append(s)
    return strip, far, triv

def lfun_zeros_eta():
    return np.array(json.load(open(os.path.join(HERE, "..", "joint_weil", "lfun_zeros.json")))["zeros"]["L_eta"])
