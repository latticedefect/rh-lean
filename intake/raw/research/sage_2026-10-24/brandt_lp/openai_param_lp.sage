# Parametric copy of OpenAI's full Part-II LP (openai_full_lp.sage = full_lp.sage of theta_star_sage, variant 'paper').
# Every constraint is OpenAI's; the structural constants that the Brandt family could change are parameters:
#   z0     theta gain per unit row length h (OpenAI 1/6): low base 1 - z0*h + b/12, high-side coefficient of h: -z0
#   kappa  cross-row cost multiplying the row exponent R in every high-side bin (OpenAI 1: rows bounded one by one)
#   gram   Gram cost coefficient of b (OpenAI 1/12) ; gramlen  Gram length coefficient (OpenAI 11/6)
#   lam    extra additive low-side loss (the "L, not 1/L" sweep)
#   brandt dict of extra Brandt-structure constraints (see brandt_template.sage); None = pure OpenAI
# With (z0, kappa, gram, gramlen, lam) = (1/6, 1, 1/12, 11/6, 0) and brandt=None this IS full_lp.sage 'paper'.
QQ_ = QQ
def Pw(y): return (7 + 18*y + 8*y^2)/9
def Dw(y): return (37 + 34*y)/18
def Rstar(de, y):
    J = (QQ_(5)/6 - de)*Dw(y) + de*Pw(y)
    t = 1 + de*Pw(y)/(2*J)
    return QQ_(1)/6 + (QQ_(5)/6 - de)*t

class Par:
    def __init__(self, z0=QQ_(1)/6, kappa=1, gram=QQ_(1)/12, gramlen=QQ_(11)/6, lam=0, brandt=None, smallrow_zc=QQ_(17)/50):
        self.z0, self.kappa, self.gram, self.gramlen, self.lam = QQ_(z0), QQ_(kappa), QQ_(gram), QQ_(gramlen), QQ_(lam)
        self.brandt = brandt; self.zc = QQ_(smallrow_zc)

def Ehigh_coeffs(de, q, R, par):
    a = (1 + de)/2
    k = par.kappa*R + de/2 - par.z0          # OpenAI: R + de/2 - 1/6
    return (a + k, -k, -a, -(1 - a) - (de/2 - q) + k)

LOWNAMES = ['0', '(1+3l-2M)/4', '(3+5l-6M)/12', 'M+l-1', 'l-M/2', '(3l-1)/2', '(M+4l-2)/3']
def build(points, par, solver='ppl', want_program=False):
    p = MixedIntegerLinearProgram(maximization=False, solver=solver)
    x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = 1 - par.z0*h + par.gram*b + par.lam          # OpenAI: 5/6 - ell/6 + M/12 = 1 - h/6 + b/12
    extra = 0
    if par.brandt is not None:
        P = x['P']; g = x['g']; d = x['d']
        B = par.brandt
        # level exponent P (log p / log x), window p/|D| >= x with row count h = (3/2) log|D|max  =>  P >= 1 + 2h/3
        p.add_constraint(P >= 1 + 2*h/3)
        # dimension of the level-p space ~ p: Cauchy-Schwarz over h-rows against a sieve whose diagonal is p
        p.add_constraint(g >= 0); p.add_constraint(g >= P - h)
        # sieve exponent s: extra (s-1)*max(P,1)/2 over the template's linear sieve (negative = credit if s < 1)
        p.add_constraint(d == (B['s'] - 1)*P/2)     # P >= 1 always here, so max(P,1) = P; s < 1 is credited
        if B.get('complementarity', True):
            # window/dual complementarity: a nonzero Fricke dual on window rows forces dual length >= forward length
            p.add_constraint(M + ell >= 1)
        extra = g/2 + d
    for nm, br in zip(LOWNAMES, [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]):
        p.add_constraint(th >= base + br/2 + extra)
    p.add_constraint(b >= 0)
    p.add_constraint(par.gramlen*b <= ly - ell)
    p.add_constraint(M >= 2*ell)
    p.add_constraint(ly >= ell)
    p.add_constraint(lx >= ell)
    p.add_constraint(ell >= 0)
    p.add_constraint(7*h <= 37*ell)
    p.add_constraint(h*(par.zc - par.z0) <= ly/2)
    for q in [0, QQ_(1)/100]:
        c = Ehigh_coeffs(QQ_(1)/50, q, 1, par)
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    for (de, y) in points:
        q = (QQ_(1)/2 - y)*de
        c = Ehigh_coeffs(de, q, Rstar(de, y), par)
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    p.set_objective(th)
    p.solve()
    v = p.get_values(x)
    keys = ['th','lx','ly','ell'] + (['P','g','d'] if par.brandt is not None else [])
    return {k: v[k] for k in keys}

def Fmax(sol, par, nde=400, ny=100):
    lx, ly, ell = RDF(sol['lx']), RDF(sol['ly']), RDF(sol['ell'])
    best = (-1e9, None)
    for i in range(nde+1):
        de = RDF(1/50) + (RDF(5/6) - RDF(1/50))*i/nde
        for j in range(ny+1):
            y = RDF(0.5)*j/ny
            q = (0.5 - y)*de
            c = Ehigh_coeffs(de, q, Rstar(de, y), par)
            val = c[0] + c[1]*lx + c[2]*ly + c[3]*ell
            if val > best[0]: best = (val, (i, j, nde, ny))
    return best

def solve(par, maxit=40):
    pts = [(QQ_(1)/50 + (QQ_(5)/6 - QQ_(1)/50)*i/20, QQ_(j)/4) for i in range(21) for j in range(3)]
    for it in range(maxit):
        sol = build(pts, par)
        fm, (i, j, nde, ny) = Fmax(sol, par)
        viol = fm - RDF(sol['th'])
        if viol <= 1e-12: break
        de = QQ_(1)/50 + (QQ_(5)/6 - QQ_(1)/50)*QQ_(i)/nde; y = QQ_(j)/(2*ny)
        pts.append((de, y))
    return sol, viol, pts

def binding(sol, par, pts, tol=1e-9):
    th, lx, ly, ell = [sol[k] for k in ['th','lx','ly','ell']]
    b = ly-lx; h = 1+ell-lx; M = lx+ly
    out = []
    extra = 0
    if par.brandt is not None:
        P, g, d = sol['P'], sol['g'], sol['d']; extra = g/2 + d
        if abs(P - (1 + 2*h/3)) < tol: out.append('window P = 1 + 2h/3')
        if g > tol and abs(g - (P - h)) < tol: out.append('dimension g = P - h')
        if d != 0: out.append('sieve exponent term d = (s-1)P/2 = %.4f' % float(d))
        if par.brandt.get('complementarity', True) and abs(M + ell - 1) < tol: out.append('complementarity M + l = 1')
    base = 1 - par.z0*h + par.gram*b + par.lam
    for nm, br in zip(LOWNAMES, [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]):
        if abs(th - base - br/2 - extra) < tol: out.append('low branch ' + nm)
    if abs(par.gramlen*b - (ly - ell)) < tol: out.append('Gram length')
    if abs(7*h - 37*ell) < tol: out.append('prime supply')
    if abs(h*(par.zc - par.z0) - ly/2) < tol: out.append('small rows')
    if abs(lx - ell) < tol: out.append("X' >= 1")
    if abs(M - 2*ell) < tol: out.append('Q >= 1')
    if abs(b) < tol: out.append('b >= 0')
    if ell < tol: out.append('ell >= 0')
    for q in [0, QQ_(1)/100]:
        c = Ehigh_coeffs(QQ_(1)/50, q, 1, par)
        if abs(c[0] + c[1]*lx + c[2]*ly + c[3]*ell - th) < tol: out.append('floor bin q=%s' % q)
    for (de, y) in pts:
        q = (QQ_(1)/2 - y)*de
        c = Ehigh_coeffs(de, q, Rstar(de, y), par)
        if abs(c[0] + c[1]*lx + c[2]*ly + c[3]*ell - th) < tol: out.append('high bin delta=%.6f y=%.3f' % (float(de), float(y)))
    return out
