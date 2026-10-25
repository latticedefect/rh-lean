"""
251_born_krein_m_extension.sage (2026-08-31) — stress-test H-250: does the
flip-sign x Petersson assembly STAY positive as the shift m grows?
A_BK(m;2) = Sum_{j=1..14} sgn(a_j(2)) * L-hat(f_j,m;2) / ||f_j||^2, m=1..30.
Self-contained: re-expands all 14 embeddings, RS Petersson weights (X=4000),
flip signs, L-hat Hann-tapered T=3000. Reports krein_x_petersson,
krein_sign, petersson sign vectors over m=1..30.
"""
import json, os
from math import cos, pi

p = 167; s = 2
M_MAX = 30
X_NORM = 4000
T_HANN = 3000
N_MAX = max(X_NORM, T_HANN + M_MAX) + 2
OUT = 'sage/_out/251_born_krein_m_extension.json'
os.makedirs('sage/_out', exist_ok=True)

NF = list(Newforms(p, 2, names='a'))
forms = []
for oi, f in enumerate(NF):
    K = f.hecke_eigenvalue_field(); d = K.degree()
    qexp = f.qexp(N_MAX + 1)
    cK = [K(0)] + [qexp[n] for n in range(1, N_MAX + 1)]
    for ei, emb in enumerate(K.complex_embeddings()):
        a = [0.0] * (N_MAX + 1)
        for n in range(1, N_MAX + 1):
            a[n] = float(emb(cK[n]).real())
        forms.append({'orbit': int(oi), 'emb_idx': int(ei), 'a': a})
    print('orbit %d deg %d expanded' % (oi, d))
assert len(forms) == 14

# RS Petersson weight + flip sign
for fm in forms:
    a = fm['a']
    S = sum(a[n] * a[n] for n in range(1, X_NORM + 1))
    fm['C'] = float(S / X_NORM**2)
    fm['w_pet'] = float(1.0 / fm['C'])
    fm['flip'] = int(sign(a[2]))

def Lhat_hann(a, m):
    T = T_HANN
    Lp = sum(a[n] * a[n + m] / float(n)**s * (0.5 * (1.0 + cos(pi * n / T)))
             for n in range(1, T - m))
    Lm = sum(a[n] * a[n - m] / float(n)**s * (0.5 * (1.0 + cos(pi * n / T)))
             for n in range(m + 1, T - m))
    return float(Lp - Lm)

M_LIST = list(range(1, M_MAX + 1))
for fm in forms:
    fm['Lhat'] = {m: Lhat_hann(fm['a'], m) for m in M_LIST}

def assemble(wf):
    return [float(sum(wf(fm) * fm['Lhat'][m] for fm in forms)) for m in M_LIST]

A_kp = assemble(lambda fm: fm['flip'] * fm['w_pet'])
A_ks = assemble(lambda fm: float(fm['flip']))
A_pe = assemble(lambda fm: fm['w_pet'])

def signs(A): return [int(sign(v)) for v in A]

res = {'p': int(p), 's': int(s), 'M_max': int(M_MAX), 'T_hann': int(T_HANN),
       'X_norm': int(X_NORM),
       'forms': [{'orbit': fm['orbit'], 'emb_idx': fm['emb_idx'],
                  'C': fm['C'], 'flip': fm['flip']} for fm in forms],
       'krein_x_petersson': {'A': A_kp, 'signs': signs(A_kp),
                             'definite': bool(len(set(signs(A_kp))) == 1),
                             'min': float(min(A_kp)), 'argmin_m': int(A_kp.index(min(A_kp)) + 1)},
       'krein_sign': {'A': A_ks, 'signs': signs(A_ks),
                      'definite': bool(len(set(signs(A_ks))) == 1)},
       'petersson': {'A': A_pe, 'signs': signs(A_pe),
                     'definite': bool(len(set(signs(A_pe))) == 1)}}
json.dump(res, open(OUT, 'w'), indent=1)

print('=== A(m;2) over m=1..%d ===' % M_MAX)
for nm in ['krein_x_petersson', 'krein_sign', 'petersson']:
    sg = res[nm]['signs']
    npos = sum(1 for x in sg if x > 0); nneg = sum(1 for x in sg if x < 0)
    tag = 'SIGN-DEFINITE' if res[nm]['definite'] else 'indefinite (%d+/%d-)' % (npos, nneg)
    print('  %-18s %s' % (nm, tag))
print('krein_x_petersson signs:', res['krein_x_petersson']['signs'])
print('krein_x_petersson min = %.4g at m=%d' %
      (res['krein_x_petersson']['min'], res['krein_x_petersson']['argmin_m']))
print('krein_x_petersson values:', ['%+.3g' % v for v in A_kp])
print('saved', OUT)
