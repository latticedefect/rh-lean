# Model T: the literal "lift and shift": OpenAI's full Part-II LP (openai_param_lp.sage) with OpenAI's sextic constants
# swapped for Brandt values, every other constraint kept. Flags:
#   brandt=None : only z0 / kappa / lam swapped
#   brandt={...}: also the Brandt structure: level exponent P >= 1 + 2h/3 (window, row count h = (3/2)log|D|max),
#                 dimension loss (P - h)_+/2 (sieve diagonal p against h rows), sieve exponent loss (s-1)max(P,1)/2,
#                 complementarity M + l >= 1 (a nonzero Fricke dual on window rows is never shorter than the probe)
import json, time
t0 = time.time()
load('openai_param_lp.sage')
out = []
def go(label, **kw):
    par = Par(**kw)
    sol, viol, pts = solve(par)
    rec = {'label': label, 'params': {k: str(v) for k, v in kw.items()}, 'theta': str(sol['th']), 'theta_float': float(sol['th']),
           'viol': float(viol), 'point': {k: float(v) for k, v in sol.items()}, 'binding': binding(sol, par, pts)}
    out.append(rec)
    print('%-58s theta = %.7f  viol %.1e  point %s\n     binding: %s' % (label, rec['theta_float'], viol,
          ', '.join('%s=%.4f' % kv for kv in rec['point'].items()), '; '.join(rec['binding'])))
    import sys; sys.stdout.flush()
go('OpenAI (z0=1/6) [sanity]')
for z0 in [0, QQ(1)/3, QQ(1)/2]:
    go('z0=%s, OpenAI structure otherwise' % z0, z0=z0)
for z0 in [0, QQ(1)/6, QQ(1)/3, QQ(1)/2]:
    for s in [1, QQ(3)/4, QQ(1)/2, 0]:
        go('z0=%s, Brandt structure, s=%s' % (z0, s), z0=z0, brandt={'s': QQ(s)})
for z0 in [QQ(1)/3, QQ(1)/2]:
    go('z0=%s, Brandt structure, s=1, no complementarity' % z0, z0=z0, brandt={'s': QQ(1), 'complementarity': False})
for z0 in [QQ(1)/3]:
    for lam in [QQ(1)/16, QQ(1)/8]:
        go('z0=%s, Brandt structure, s=1, lam=%s' % (z0, lam), z0=z0, lam=lam, brandt={'s': QQ(1)})
json.dump(out, open('brandt_template.json', 'w'), indent=1)
print('runtime %.1fs' % (time.time() - t0))
