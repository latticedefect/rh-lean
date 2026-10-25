# Model B: the Brandt-row probe as an exact LP (PPL), all lengths in units of log x (x = probe length).
# See RESULTS.md section 2 for the derivation of every constraint. Variables:
#   th  boundary;  q = log|D|_max;  P = log p;  r = log(row count);  a = log(amplification multiplicity of the target row)
#   dl  = log of the sieve constant Delta in  sum_r |J_r|^2 <= Delta * ||b||^2   (||b||^2 = x: log 1)
#   g   = log of the row-collision (Gram top eigenvalue) factor
# Constraints (expr >= 0):
#   window      P - 1 - q            (Deuring window p/|D| >= x for every row)
#   count       3q/2 - r             (sum_{|D|<=Q} h(D) ~ c Q^{3/2}; a subfamily may be used)
#   amp         z r - a,  r - a      (z = multiplicity exponent of the target among the rows)
#   sieve       variant-dependent lower bounds for dl (s = sieve exponent on (p + K), K = x)
#   collision   g, g - r + P         (more than ~p CM vectors on ~p/12 classes must collide)
#   low         th - (r + dl + g + 1)/2 + a - lam_low       (Cauchy-Schwarz over rows x sieve, signal amplified by A)
#   floor       th - 1/2 - kappa r + a - lam_high           (every row has zeros near 1/2: R = all rows, cost kappa)
#   DH bins     rows with a zero at Re = ak cost kappa*2(1-ak) r + ak <= a + th for ak in [1/2, th] (density-hypothesis
#               counts R^{2(1-ak)}). Linear in ak, so only the endpoints matter: ak = 1/2 is the floor bin, ak = th is
#               2 kappa (1-th) r <= a (bilinear). Since a enters only with + sign, a = z r at the optimum, and the top bin
#               is the disjunction  r = 0  OR  th >= 1 - z/(2 kappa).  We solve both branches exactly and take the min.
#   euler       th - theta_euler    (optional: Euler-clause wall of the "L, not 1/L" factor, = 2/3, lnot1L.sage)
import json, time, sys
VARS = ['th', 'q', 'P', 'r', 'a', 'dl', 'g']
def V(**kw):
    v = {k: QQ(0) for k in ['1'] + VARS}
    for k, c in kw.items(): v[k] = QQ(c)
    return v
def add(*vs):
    out = V()
    for v in vs:
        for k in out: out[k] += v[k]
    return out
def sc(c, v): return {k: QQ(c)*v[k] for k in v}

def constraints(s=1, z=0, kappa=1, variant='opt', lam_low=0, lam_high=0, theta_euler=None, dh='A'):
    s, z, kappa, lam_low, lam_high = QQ(s), QQ(z), QQ(kappa), QQ(lam_low), QQ(lam_high)
    C = []
    C += [('q>=0', V(q=1)), ('r>=0', V(r=1)), ('a>=0', V(a=1)), ('g>=0', V(g=1))]
    C.append(('window P>=1+q', V(P=1, q=-1, **{'1': -1})))
    C.append(('count r<=3q/2', V(q=QQ(3)/2, r=-1)))
    C.append(('amp a<=z r', V(r=z, a=-1)))
    C.append(('amp a<=r', V(r=1, a=-1)))
    if variant == 'opt':        # weight-1 normalized rows, Bessel (orthonormal rows), DI diagonal p: Delta=(p+x)^s
        C.append(('sieve dl>=sP', V(dl=1, P=-s)))
        C.append(('sieve dl>=s', V(dl=1, **{'1': -s})))
        C.append(('collision g>=r-P', V(g=1, r=-1, P=1)))
    elif variant == 'DI':       # DI in the operator's weight-2 normalization: extra factor K = x (the sqrt n of T(n))
        C.append(('sieve dl>=sP+1', V(dl=1, P=-s, **{'1': -1})))
        C.append(('sieve dl>=s+1', V(dl=1, **{'1': -s - 1})))
        C.append(('collision g>=r-P', V(g=1, r=-1, P=1)))
    elif variant == 'Lean':     # RowSieve exactly as stated in BrandtProbe.lean: (p+K)^{1+eps} ||a||^2 * sum_r cm_r^2
        C.append(('sieve dl>=sP+r', V(dl=1, P=-s, r=-1)))
        C.append(('sieve dl>=s+r', V(dl=1, r=-1, **{'1': -s})))
    elif variant == 'deligne':  # pointwise Deligne d(n) sqrt n cm (rows_short_sum_trivial): |J_r| <= x^{3/2}
        C.append(('sieve dl>=r+2', V(dl=1, r=-1, **{'1': -2})))
    elif variant == 'deligne_w1':  # pointwise on the window, |a_eta(n)| <= d(n): |J_r| <= x
        C.append(('sieve dl>=r+1', V(dl=1, r=-1, **{'1': -1})))
    else:
        raise ValueError(variant)
    C.append(('low', V(th=1, r=-QQ(1)/2, dl=-QQ(1)/2, g=-QQ(1)/2, a=1, **{'1': -QQ(1)/2 - lam_low})))
    C.append(('floor bin (a=1/2, all rows)', V(th=1, r=-kappa, a=1, **{'1': -QQ(1)/2 - lam_high})))
    if dh == 'A':      # branch A: no family (r = 0)
        C.append(('branch A: r<=0', V(r=-1)))
    elif dh == 'B' and kappa > 0:   # branch B: top DH bin 2 kappa (1-th) r <= z r  =>  th >= 1 - z/(2 kappa)
        C.append(('top DH bin th>=1-z/(2kappa)', V(th=1, **{'1': -(1 - z/(2*kappa))})))
    if theta_euler is not None:
        C.append(('euler clause th>=%s' % theta_euler, V(th=1, **{'1': -QQ(theta_euler)})))
    return C

def solve(C):
    p = MixedIntegerLinearProgram(maximization=False, solver='ppl')
    x = p.new_variable(real=True)
    for nm, v in C:
        p.add_constraint(v['1'] + sum(v[k]*x[k] for k in VARS) >= 0)
    for k in ['P', 'dl']:
        p.add_constraint(x[k] >= -100)
    p.set_objective(x['th'])
    val = p.solve()
    sol = {k: QQ(p.get_values(x[k])) for k in VARS}
    return QQ(val), sol

def certificate(C, th_star):
    """Exact Farkas certificate: y >= 0 with sum y_i expr_i == th - th_star identically."""
    p = MixedIntegerLinearProgram(maximization=False, solver='ppl')
    y = p.new_variable(real=True, nonnegative=True)
    target = V(th=1, **{'1': -th_star})
    for k in ['1'] + VARS:
        p.add_constraint(sum(C[i][1][k]*y[i] for i in range(len(C))) == target[k])
    p.set_objective(sum(y[i] for i in range(len(C))))
    p.solve()
    ys = {C[i][0]: QQ(p.get_values(y[i])) for i in range(len(C)) if p.get_values(y[i]) != 0}
    # verify exactly
    tot = V()
    for i in range(len(C)):
        yi = QQ(p.get_values(y[i]))
        if yi: tot = add(tot, sc(yi, C[i][1]))
    assert all(tot[k] == target[k] for k in tot), 'certificate failed'
    return ys

def binding(C, sol):
    out = []
    for nm, v in C:
        if v['1'] + sum(v[k]*sol[k] for k in VARS) == 0: out.append(nm)
    return out

def run(label, cert=False, **kw):
    best = None
    for br in ['A', 'B']:
        C_ = constraints(dh=br, **kw)
        th_, sol_ = solve(C_)
        if best is None or th_ < best[0]: best = (th_, sol_, C_, br)
    th, sol, C, branch = best
    rec = {'label': label, 'params': {k: str(v) for k, v in kw.items()}, 'theta': str(th), 'theta_float': float(th),
           'branch': branch, 'point': {k: str(v) for k, v in sol.items()}, 'binding': binding(C, sol)}
    if cert: rec['certificate'] = {k: str(v) for k, v in certificate(C, th).items()}
    return rec

if __name__ == '__main__' or True:
    t0 = time.time()
    R = {}
    # (ii) trivial (Deligne) bound
    R['ii'] = [run('Deligne pointwise (weight 2, d(n)sqrt n)', cert=True, variant='deligne', z=z) for z in [0, QQ(1)/3, QQ(1)/2]] + \
              [run('Deligne on the window (weight 1, d(n))', cert=True, variant='deligne_w1', z=z) for z in [0, QQ(1)/3, QQ(1)/2]]
    # (iii) Deshouillers-Iwaniec, s = 1 (+eps)
    R['iii'] = []
    for var in ['opt', 'DI', 'Lean']:
        for z in [0, QQ(1)/3, QQ(1)/2]:
            R['iii'].append(run('DI s=1, variant %s' % var, cert=True, variant=var, s=1, z=z))
    # (iv) theta(s), variant opt (the most favourable normalization), z in {0, 1/3, 1/2}
    R['iv'] = []
    for z in [0, QQ(1)/3, QQ(1)/2]:
        for k in range(0, 13):
            s = QQ(k)/8
            R['iv'].append(run('s-grid', variant='opt', s=s, z=z))
    # s needed for targets (exact: theta(s) = (1+s)/2 on z <= 1/2 + s/3; verified by LP at the claimed s)
    R['iv_targets'] = []
    for tgt in [QQ(7)/8, QQ(5)/6, QQ(2)/3, QQ(1)/2]:
        s_star = 2*tgt - 1
        for z in [0, QQ(1)/3, QQ(1)/2]:
            rec = run('target %s' % tgt, cert=True, variant='opt', s=s_star, z=z)
            rec['target'] = str(tgt); rec['s_needed'] = str(s_star); rec['attained'] = (QQ(rec['theta']) == tgt)
            R['iv_targets'].append(rec)
    # (v) the "L, not 1/L" loss swept (low-side and high-side additive), with and without the 2/3 Euler wall
    R['v'] = []
    for lam in [0, QQ(1)/16, QQ(1)/8, QQ(1)/4]:
        for s in [1, QQ(1)/2, QQ(1)/4, 0]:
            R['v'].append(run('lam_low=%s' % lam, variant='opt', s=s, z=QQ(1)/3, lam_low=lam, theta_euler=QQ(2)/3))
            R['v'].append(run('lam_high=%s' % lam, variant='opt', s=s, z=QQ(1)/3, lam_high=lam, theta_euler=QQ(2)/3))
    # (vi) with and without the Hecke-square gain; z sweep: what amplification would be needed at s = 1
    R['vi'] = []
    for z in [0, QQ(1)/6, QQ(1)/3, QQ(1)/2, QQ(2)/3, QQ(5)/6, QQ(7)/8, QQ(11)/12, 1]:
        for kappa in [1, QQ(1)/2, 0]:
            R['vi'].append(run('z=%s kappa=%s' % (z, kappa), cert=(kappa == 1), variant='opt', s=1, z=z, kappa=kappa))
    json.dump(R, open('brandt_lp.json', 'w'), indent=1)
    def show(rec): print('  %-45s %-60s theta = %-10s (%.6f) [%s] r=%s P=%s a=%s  binding: %s' % (rec['label'],
        ','.join('%s=%s' % kv for kv in rec['params'].items()), rec['theta'], rec['theta_float'], rec['branch'],
        rec['point']['r'], rec['point']['P'], rec['point']['a'], '; '.join(rec['binding'])))
    for key in ['ii', 'iii', 'iv_targets', 'vi']:
        print('==', key); [show(r) for r in R[key]]
    print('== iv (s grid, theta)'); 
    for z in ['0', '1/3', '1/2']:
        print('  z=%s:' % z, ' '.join('s=%s:%s' % (r['params']['s'], r['theta']) for r in R['iv'] if r['params']['z'] == z))
    print('== v'); [show(r) for r in R['v']]
    print('runtime %.1fs' % (time.time() - t0))
