"""fp_part0.py -- Part 0 (sector algebra) and (i)c (comb coefficients per sector) of fp_analyze.py, lines 5-127 of that file as the agent wrote them,
with FOUR edits marked "(edit n)" (paths, no rows list in the output) and a tail (verdict rule) added at packaging.  Written at packaging, not by the agent.
Usage: FP_OUT=<folder holding fpb_<p>.npz> sage -python fp_part0.py p   -> FP_OUT/fp_exact_<p>.json, fp_exact_<p>.log
Run by compute/sage/fricke_parity.sage after it has built the Brandt columns."""
import sys, os, json, math, time
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.environ['FP_OUT']      # (edit 1) the folder fricke_parity.sage built fpb_<p>.npz in; outputs go there too
p = int(sys.argv[1])
T0 = time.time()
LOG = open(os.path.join(OUT, 'fp_exact_%d.log' % p), 'w')       # (edit 2)
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
OM = complex(-0.5, math.sqrt(3) / 2)
Z = np.load(os.path.join(OUT, 'fpb_%d.npz' % p))                 # (edit 3)
H = int(Z['H']); N = int(Z['N']); N0 = int(Z['N0']); K = int(Z['K']); u = Z['u']; CM = [int(x) for x in Z['CM']]
colset = [int(x) for x in Z['colset']]; Wmap = {int(a): int(b) for a, b in Z['Wmap']}
cols = [tuple(c) for c in Z['cols']]; colidx = {c: i for i, c in enumerate(cols)}
B2, B3 = Z['B2'], Z['B3']
SM = {b: Z['SM_%d' % b] for b in colset}; Y = {b: Z['Y_%d' % b] for b in colset}
R = {}
for a in colset:
    for b in colset: R[(a, b)] = Z['R_%d_%d' % (a, b)]
K4 = len(R[(colset[0], colset[0])]) - 1
Ui = 1 / u
out = {'p': p, 'H': H, 'N': N, 'N0': N0, 'K': K}
log('p = %d  H = %d  N = %d  N0 = %d  K = %d  K4 = %d  columns %s  W on columns %s' % (p, H, N, N0, K, K4, colset, Wmap))

# ---------------------------------------------------------------- rows (class-supported vectors on colset)
def vec(coef):     # dict class -> coefficient
    return coef
def Wv(coef):
    return {Wmap[b]: c for b, c in coef.items()}
def add(c1, c2, s=1):
    d = dict(c1)
    for b, c in c2.items(): d[b] = d.get(b, 0) + s * c
    return d
def scale(c1, s): return {b: s * c for b, c in c1.items()}
def row(c1, c2):    # n -> P1* M(n) P2, n = 0..K4
    r = np.zeros(K4 + 1, complex)
    for a, x in c1.items():
        for b, y in c2.items():
            if x != 0 and y != 0: r += np.conj(x) * y * R[(a, b)]
    return r
def ycols(coef, j):     # M(n)P with weight column j (projection) -> H-vector
    v = np.zeros(H, complex)
    for b, c in coef.items():
        if c != 0: v += c * Y[b][:, j]
    return v
def ysmall(coef, n):
    v = np.zeros(H, complex)
    for b, c in coef.items():
        if c != 0: v += c * SM[b][:, n]
    return v
P_eta = {CM[k]: OM ** k for k in range(3)}
P_0 = {CM[k]: 1.0 for k in range(3)}
ctl = [b for b in colset if b not in CM]
a_fix = [b for b in ctl if Wmap[b] == b][0]; bb = [b for b in ctl if Wmap[b] != b]; bb = sorted(bb)[0]
P_R = {a_fix: 1.0, bb: OM, Wmap[bb]: OM ** 2}
rowsets = {}
for name, P in (('eta', P_eta), ('R', P_R), ('0', P_0)):
    WP = Wv(P)
    Pp = scale(add(P, WP), 0.5); Pm = scale(add(P, WP, -1), 0.5)
    rowsets[name] = {'all': P, '+': Pp, '-': Pm, 'W': WP}

# ---------------------------------------------------------------- Part 0: sector algebra
S = row(P_eta, P_eta); D = row(P_eta, Wv(P_eta))
sp = row(rowsets['eta']['+'], rowsets['eta']['+']); sm = row(rowsets['eta']['-'], rowsets['eta']['-'])
# a_eta from eta(6z)eta(18z)
M_ = K4 + 1
ser = np.zeros(M_ + 1); ser[0] = 1
def mulfac(ser, k):
    out = ser.copy(); out[k:] -= ser[:-k] if k > 0 else 0; return out
for k in range(6, M_ + 1, 6): ser = mulfac(ser, k)
for k in range(18, M_ + 1, 18): ser = mulfac(ser, k)
a_eta = np.zeros(M_ + 1); a_eta[1:] = ser[:-1]
diffs = np.abs(sp - sm)
firstdiff = int(np.argmax(diffs > 1e-9 * np.max(np.abs(S[:N0 + 50])))) if np.any(diffs > 1e-9) else None
P0 = {
 'S(1), D(1), s+(1), s-(1)': [S[1].real, D[1].real, sp[1].real, sm[1].real],
 'max |Im S|, |Im D| (n<=K4)': [float(np.max(np.abs(S.imag))), float(np.max(np.abs(D.imag)))],
 'max_{n<N} |S(n) - 6 a_eta(n)|': float(np.max(np.abs(S[1:N] - 6 * a_eta[1:N]))),
 'first n with S(n) != 6 a_eta(n)': int(1 + np.argmax(np.abs(S[1:] - 6 * a_eta[1:K4 + 1]) > 1e-9)),
 'max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|': [float(np.max(np.abs(S - sp - sm))), float(np.max(np.abs(D - (sp - sm))))],
 'max_{n<N0} |s+(n) - s-(n)|': float(np.max(diffs[:N0])), 'first n with s+ != s-': firstdiff,
 'first n with D != 0': int(np.argmax(np.abs(D) > 1e-9)),
 'D(N0..N0+9)/D(N0)': [float((D[n] / D[N0]).real) for n in range(N0, N0 + 10)] if abs(D[N0]) > 0 else None,
}
# W P0 = P0, and sector orthogonality on vectors
wp0 = Wv(P_0); P0['W P0 == P0'] = all(abs(wp0.get(b, 0) - P_0.get(b, 0)) < 1e-15 for b in set(wp0) | set(P_0))
yp = ysmall(rowsets['eta']['+'], min(5, N)); ym = ysmall(rowsets['eta']['-'], min(7, N))
P0['<S(5)e+, S(7)e->_E / norms'] = float(abs(np.vdot(yp, Ui * ym)) / math.sqrt(abs(np.vdot(yp, Ui * yp)) * abs(np.vdot(ym, Ui * ym)) + 1e-300))
out['part0'] = P0
for k, v in P0.items(): log('[0]', k, ':', v)
# (edit 4: the rows list of fp_analyze is not written here)

# ---------------------------------------------------------------- (i)c: comb (log-derivative) coefficients per sector
def logderiv_coeffs(a, nmax):
    """c with -F'/F = sum c(n) n^-s for F = sum a(n) n^-s, a(1) != 0:  c * a = a log  (Dirichlet convolution)."""
    a = np.asarray(a[:nmax + 1], float); c = np.zeros(nmax + 1)
    alog = a * np.log(np.maximum(np.arange(nmax + 1), 1))
    for n in range(2, nmax + 1):
        s = alog[n]
        d = 1
        divs = []
        for d in range(1, int(math.isqrt(n)) + 1):
            if n % d == 0:
                divs.append(d)
                if d != n // d: divs.append(n // d)
        for d in divs:
            if d < n: s -= c[d] * a[n // d]
        c[n] = s / a[1]
    return c
nmx = min(K4, 4 * N0 + 20)
cS = logderiv_coeffs(S.real, nmx); cp = logderiv_coeffs(sp.real, nmx); cm = logderiv_coeffs(sm.real, nmx)
# Lambda_eta from a_eta
ce = logderiv_coeffs(a_eta, nmx)
Pi = {'max_{n<N0} |c_+ - c_-|': float(np.max(np.abs(cp[:N0] - cm[:N0]))),
      'max_{n<N0} |c_+ - Lambda_eta|': float(np.max(np.abs(cp[:N0] - ce[:N0]))),
      'max_{n<N0} |c_S - Lambda_eta|': float(np.max(np.abs(cS[:N0] - ce[:N0]))),
      'first n with c_+ != c_-': int(np.argmax(np.abs(cp - cm) > 1e-8)),
      'c_+(N0), c_-(N0), Lambda_eta(N0), c_S(N0)': [float(cp[N0]), float(cm[N0]), float(ce[N0]), float(cS[N0])]}
out['part_i_comb'] = Pi
for k, v in Pi.items(): log('[i]', k, ':', v)


# ---- packaging tail (not the agent's): write the json and apply the verdict rule for THIS part only; never set by hand ----
out['part0'] = P0
out['part_i_comb'] = Pi
core = [P0['max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|'][0] < 1e-11, P0['max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|'][1] < 1e-11,
        P0['max_{n<N0} |s+(n) - s-(n)|'] < 1e-13, P0['first n with s+ != s-'] == N0, P0['first n with D != 0'] == N0,
        P0['first n with S(n) != 6 a_eta(n)'] == N0, P0['W P0 == P0'] is True, abs(P0['S(1), D(1), s+(1), s-(1)'][2] - 3) < 1e-12,
        abs(P0['S(1), D(1), s+(1), s-(1)'][3] - 3) < 1e-12, Pi['max_{n<N0} |c_+ - c_-|'] < 1e-13]
out['verdict_part0'] = 'holds' if all(core) else 'FAILS'
out['seconds'] = time.time() - T0
json.dump(out, open(os.path.join(OUT, 'fp_exact_%d.json' % p), 'w'), indent=1, default=float)
log('IDENTITY (part 0) at p = %d: %s ; S(N0), D(N0), s+(N0), s-(N0) = %s' % (p, out['verdict_part0'], [float(S[N0].real), float(D[N0].real), float(sp[N0].real), float(sm[N0].real)]))
