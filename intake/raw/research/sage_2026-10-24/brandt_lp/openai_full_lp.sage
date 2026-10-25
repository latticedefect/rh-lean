# VERBATIM COPY of research/side_sessions/local_5eddc4d7-5776-4215-a456-ec01877936b0/theta_star_sage/full_lp.sage
# (copied 2026-10-24 for brandt_lp/; unchanged below this header). Running it prints OpenAI's theta* (variant 'paper').
# OpenAI's FULL Part-II system with the boundary theta and the lengths free.
# Unknowns: th, lx, ly, ell.  b = ly-lx, h = 1+ell-lx, M = lx+ly.
import sys
QQ_ = QQ
def Pw(y): return (7 + 18*y + 8*y^2)/9
def Dw(y): return (37 + 34*y)/18
def Rstar(de, y):
    J = (QQ_(5)/6 - de)*Dw(y) + de*Pw(y)
    t = 1 + de*Pw(y)/(2*J)
    return QQ_(1)/6 + (QQ_(5)/6 - de)*t
# E(h) + th, linear in (lx, ly, ell) for fixed (de, y):  returns coefficient tuple (c0, c_lx, c_ly, c_ell)
def Ehigh_coeffs(de, q, R):
    a = (1 + de)/2
    k = R + de/2 - QQ_(1)/6          # coefficient of h
    # a - a ly - (1-a) ell - (de/2 - q) ell + h k,  h = 1 + ell - lx
    return (a + k, -k, -a, -(1 - a) - (de/2 - q) + k)

def build(points, variant, solver, extra=None):
    p = MixedIntegerLinearProgram(maximization=False, solver=solver)
    x = p.new_variable(real=True)
    th, lx, ly, ell = x['th'], x['lx'], x['ly'], x['ell']
    b = ly - lx; h = 1 + ell - lx; M = lx + ly
    base = QQ_(5)/6 - ell/6 + M/12
    if variant == 'paper':     # general row norm from lem:reflected-energy, z_a <= l'
        brs = [0, (1+3*ell-2*M)/4, (3+5*ell-6*M)/12, M+ell-1, ell - M/2, (3*ell-1)/2, (M+4*ell-2)/3]
    elif variant == 'tom':     # task's model: penalty (M-1)/2, loss (1+3l-2M)/8
        brs = [0, (1+3*ell-2*M)/4, M - 1]
    for br in brs:
        p.add_constraint(th >= base + br/2)
    p.add_constraint(b >= 0)
    p.add_constraint(11*b/6 <= ly - ell)          # Gram length
    p.add_constraint(M >= 2*ell)                  # Q >= 1 at d = l
    p.add_constraint(ly >= ell)
    p.add_constraint(lx >= ell)                   # X' >= 1 (stated in prop:probe-low)
    p.add_constraint(ell >= 0)
    p.add_constraint(7*h <= 37*ell)               # prime supply
    p.add_constraint(h*(QQ_(17)/50 - QQ_(1)/6) <= ly/2)   # small rows
    # floor bin
    for q in [0, QQ_(1)/100]:
        c = Ehigh_coeffs(QQ_(1)/50, q, 1)
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    if extra == 'intermediate':   # OpenAI's d <= 1/2 range with the no-slot count
        for de in [QQ_(1)/50, QQ_(5)/6]:
            a = (1+de)/2; q = de/2; R = QQ_(76)/75 - 2*de/3
            E = a + h*(QQ_(17)/50 - QQ_(1)/6) - a*ly - (1-a)*ell - (de/2-q)*ell + (R + de/2 - QQ_(17)/50)/2
            p.add_constraint(E <= th)
    for (de, y) in points:
        q = (QQ_(1)/2 - y)*de
        c = Ehigh_coeffs(de, q, Rstar(de, y))
        p.add_constraint(c[0] + c[1]*lx + c[2]*ly + c[3]*ell <= th)
    p.set_objective(th)
    p.solve()
    v = p.get_values(x)
    return {k: v[k] for k in ['th','lx','ly','ell']}

def Fmax(sol, nde=400, ny=100):
    lx, ly, ell = RDF(sol['lx']), RDF(sol['ly']), RDF(sol['ell'])
    best = (-1e9, None)
    for i in range(nde+1):
        de = RDF(1/50) + (RDF(5/6) - RDF(1/50))*i/nde
        for j in range(ny+1):
            y = RDF(0.5)*j/ny
            q = (0.5 - y)*de
            c = Ehigh_coeffs(de, q, Rstar(de, y))
            val = c[0] + c[1]*lx + c[2]*ly + c[3]*ell
            if val > best[0]: best = (val, (i, j, nde, ny))
    return best

def solve(variant, extra=None):
    pts = [(QQ_(1)/50 + (QQ_(5)/6 - QQ_(1)/50)*i/20, QQ_(j)/4) for i in range(21) for j in range(3)]
    for it in range(40):
        sol = build(pts, variant, 'ppl', extra)
        fm, (i, j, nde, ny) = Fmax(sol)
        viol = fm - RDF(sol['th'])
        if viol <= 1e-12: break
        de = QQ_(1)/50 + (QQ_(5)/6 - QQ_(1)/50)*QQ_(i)/nde; y = QQ_(j)/(2*ny)
        pts.append((de, y))
    return sol, viol, pts

for variant, extra in [('tom', None), ('paper', None), ('paper', 'intermediate')]:
    sol, viol, pts = solve(variant, extra)
    print(variant, extra, 'th* =', sol['th'], '~', RDF(sol['th']), 'viol', viol)
    print('   lx', sol['lx'], 'ly', sol['ly'], 'ell', sol['ell'],
          ' b', sol['ly']-sol['lx'], ' h', 1+sol['ell']-sol['lx'], ' M', sol['lx']+sol['ly'])
    sys.stdout.flush()
