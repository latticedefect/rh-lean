# Exact sup of the paper's reflected-energy exponent E_ref (lem:reflected-energy, eq. 4.6)
# minus M', over all dyad parameters allowed in the proof of lem:probe-row-norm,
# in GENERAL geometry (M', l') -- no use of M'+l'-1 = -3d.
# Variables: O,H,A0,N0,B0,S0,za,v,lb,el ; theta_N = eps = 0.
# E_ref = O/2 + max(H, v+lb) - S0 - B0 + za - u - lb - 2el/3 - (Td - y)/2,  y<=Td,
# u = min(v, za, (v+za)/3), Td = 2H + 2A0 + 2za - 1 - l' - N0 - 3B0.
# E_ref = max over 2x3 branches of linear forms -> sup = max of 6 LP optima.
def sup_excess(Mp, lp, verbose=False):
    best = None; arg = None
    for mx in ['H', 'v+lb']:
        for uu in ['v', 'za', '(v+za)/3']:
            p = MixedIntegerLinearProgram(maximization=True, solver='ppl')
            x = p.new_variable(real=True, nonnegative=True)
            O,H,A0,N0,B0,S0,za,v,lb,el = [x[i] for i in range(10)]
            Td = 2*H + 2*A0 + 2*za - 1 - lp - N0 - 3*B0
            y = v + 3*lb + el
            p.add_constraint(H + O <= Mp)
            p.add_constraint(2*A0 <= O)
            p.add_constraint(N0 <= A0)
            p.add_constraint(za <= lp)
            p.add_constraint(y <= Td)
            m = H if mx == 'H' else v + lb
            u = {'v': v, 'za': za, '(v+za)/3': (v+za)/3}[uu]
            obj = O/2 + m - S0 - B0 + za - u - lb - 2*el/3 - (Td - y)/2 - Mp
            p.set_objective(obj)
            try:
                val = p.solve()
            except Exception as e:
                val = None
            if verbose: print(mx, uu, val)
            if val is not None and (best is None or val > best):
                best = val; arg = (mx, uu)
    return best, arg

def formula(Mp, lp):
    c = [0, (1+3*lp-2*Mp)/4, (3+5*lp-6*Mp)/12, Mp+lp-1,
         min(lp - Mp/2, (3*lp-1)/2), (Mp+4*lp-2)/3]
    return max(c)

# check OpenAI geometry: M'=5/6-2d, l'=1/6-d
for d in [0, 1/24, 1/12, 1/6]:
    Mp = QQ(5/6) - 2*QQ(d); lp = QQ(1/6) - QQ(d)
    print('OpenAI d=%s' % d, sup_excess(Mp, lp))
# random checks against the closed form
import random
random.seed(int(1))
bad = 0
for k in range(300):
    Mp = QQ(random.randint(int(30), int(140)))/QQ(100)
    lp = QQ(random.randint(int(0), int(50)))/QQ(100)
    if 2*Mp + lp < 1:   # no retained dyad possible (Td<0): skip
        continue
    s, a = sup_excess(Mp, lp)
    f = formula(Mp, lp)
    if s != max(f, s if s < 0 else f) and s != f:
        # sup may be negative only if all branches negative; compare with max(f) where 0-branch needs Td>=0
        if s != f:
            bad += 1; print('mismatch', Mp, lp, s, a, f)
print('mismatches', bad)
# Tom's geometry and the 13/15 vertex
for (M, l) in [(1, 1/3), (4/5, 1/5), (5/6, 1/6)]:
    print('M=%s l=%s' % (M, l), sup_excess(QQ(M), QQ(l), verbose=True))
