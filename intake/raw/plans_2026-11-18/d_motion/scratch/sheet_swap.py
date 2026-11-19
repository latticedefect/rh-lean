"""Quick test (not a receipt): the jitterbug's two sheets and the swap between them.

Tom, 2026-11-18: "I know what the sheet swaps are now.. that are the 4 corners the miller planes changing in the jitterbug".

The jitterbug's 12 points are (0, ±x, ±y) and their cyclic shifts with x² − xy + y² = 1, the Eisenstein norm of the record
(RH.Lattice.ThermoPacking.enorm z = z₁² − z₁z₂ + z₂²; its integer points are the 6 units, Thermo47.eunits_card). Over each x the curve
has two sheets y± = (x ± √(4 − 3x²))/2 with y₊ + y₋ = x. This script checks, exactly where it can (sympy) and numerically otherwise:
  1. the sheet swap s(x, y) = (x, x − y) keeps the norm, swaps y₊ and y₋, and fixes only the branch points x = ±2/√3, y = x/2;
  2. s permutes the 6 Eisenstein units: the cuboctahedron (1, 1) goes to (1, 0), the octahedron (0, 1) to (0, −1);
  3. at the icosahedron x = 1/√2 the two sheets are φ/√2 and φ'/√2, so s there is the Galois swap √5 ↦ −√5; up to sign they are the
     roots of X² = 1 − X, the record's sheet pair (RH.SheetSwap.sheetPair: eigenvalues gold5⁻¹ and −gold5, exchanged by sigma);
  4. what s does to the {100} rectangle with corners (0, ±x, ±y): its sides go from 2x × 2y₊ to 2x × 2|y₋|;
  5. what the other sheet is at the icosahedron: the 12 points (0, ±x, ±y₋) are an icosahedron and the 8 rigid triangles (struts √2)
     join second neighbours, so they are faces of the great icosahedron.
Run: sage -python intake/raw/plans_2026-11-18/d_motion/scratch/sheet_swap.py
"""
import itertools, math, os
import sympy as sp

here = os.path.dirname(os.path.abspath(__file__))
L = []
x, y = sp.symbols('x y', real=True)
Q = lambda a, b: a ** 2 - a * b + b ** 2
s = lambda a, b: (a, a - b)

# 1. the swap keeps the norm and fixes y = x/2
L.append(f'1. Q(s(x, y)) - Q(x, y) = {sp.expand(Q(*s(x, y)) - Q(x, y))}')
yp, ym = (x + sp.sqrt(4 - 3 * x ** 2)) / 2, (x - sp.sqrt(4 - 3 * x ** 2)) / 2
L.append(f'   s maps y+ to y-: x - y+ - y- = {sp.simplify(x - yp - ym)}; y+ * y- = {sp.simplify(sp.expand(yp * ym))}')
fix = sp.solve([sp.Eq(y, x - y), sp.Eq(Q(x, y), 1)], [x, y])
L.append(f'   fixed points of s on the curve: {fix} (where 4 - 3x^2 = 0, the two sheets meet)')

# 2. the units
units = sorted((a, b) for a in range(-2, 3) for b in range(-2, 3) if Q(a, b) == 1)
L.append(f'2. integer points of Q = 1 (the Eisenstein units): {units}')
L.append('   s on them: ' + ', '.join(f'{u} -> {s(*u)}' for u in units) + f'; all land on units: {all(Q(*s(*u)) == 1 for u in units)}')
L.append('   on the jitterbug (x = 1 - twist): (1, 1) is the cuboctahedron, (0, 1) the octahedron; s(1, 1) = (1, 0), s(0, 1) = (0, -1)')

# 3. the icosahedron
phi, phic = (1 + sp.sqrt(5)) / 2, (1 - sp.sqrt(5)) / 2
x0 = 1 / sp.sqrt(2)
L.append(f'3. at x = 1/sqrt 2: y+ = ({sp.simplify(yp.subs(x, x0) * sp.sqrt(2))})/sqrt 2, '
         f'y- = ({sp.simplify(ym.subs(x, x0) * sp.sqrt(2))})/sqrt 2')
L.append(f'   y+ * sqrt 2 - phi = {sp.simplify(yp.subs(x, x0) * sp.sqrt(2) - phi)}, y- * sqrt 2 - phi\' = {sp.simplify(ym.subs(x, x0) * sp.sqrt(2) - phic)}: '
         'the sheets are phi and phi\', exchanged by sqrt 5 -> -sqrt 5')
X = sp.symbols('X')
r = sp.solve(sp.Eq(X * X, 1 - X), X)
L.append(f'   roots of X*X = 1 - X (RH.SheetSwap.sheetPair): {r}; minus the sheets: {[sp.simplify(-phi), sp.simplify(-phic)]}; '
         f'equal as sets: {set(sp.simplify(v) for v in r) == {sp.simplify(-phi), sp.simplify(-phic)}}')

# 4. the {100} rectangle
xp, yP, yM = float(x0), float(yp.subs(x, x0)), float(ym.subs(x, x0))
L.append(f'4. {{100}} rectangle, sheet +: {2 * xp:.6f} x {2 * yP:.6f} (ratio {yP / xp:.6f} = phi); '
         f'sheet -: {2 * xp:.6f} x {2 * abs(yM):.6f} (ratio {abs(yM) / xp:.6f} = 1/phi)')
L.append('   the swap keeps the side 2x and turns the golden rectangle from tall to wide: the 4 corners (0, ±x, ±y) move to (0, ±x, ±(x - y))')


# 5. the other sheet at the icosahedron
def pts(a, b):
    P = []
    for e2, e3 in itertools.product([-1, 1], repeat=2):
        v = (0.0, e2 * a, e3 * b)
        P += [v, (v[2], v[0], v[1]), (v[1], v[2], v[0])]
    return P


def tris(a, b):
    T = []
    for e1, e2, e3 in itertools.product([-1, 1], repeat=3):
        T.append([(0.0, e2 * a, e3 * b), (e1 * b, 0.0, e3 * a), (e1 * a, e2 * b, 0.0)])
    return T


for name, b in (('+', yP), ('-', yM)):
    P = pts(xp, b)
    d = sorted(set(round(math.dist(p, q), 6) for p, q in itertools.combinations(P, 2)))
    cnt = {v: sum(1 for p, q in itertools.combinations(P, 2) if abs(math.dist(p, q) - v) < 1e-6) for v in d}
    T = tris(xp, b)
    side = sorted(set(round(math.dist(t[i], t[j]), 6) for t in T for i, j in ((0, 1), (1, 2), (0, 2))))
    L.append(f'5. sheet {name}: 12 points, radius {math.sqrt(xp ** 2 + b ** 2):.6f}; pair distances {d} with counts {list(cnt.values())}; '
             f'rigid triangle sides {side}')
    if len(d) >= 2:
        L.append(f'   ratio of the second distance to the first: {d[1] / d[0]:.6f} (phi = {(1 + 5 ** 0.5) / 2:.6f}); the triangles use the '
                 f'{"first" if abs(side[0] - d[0]) < 1e-6 else "second"} distance: '
                 f'{"faces of the icosahedron" if abs(side[0] - d[0]) < 1e-6 else "faces of the great icosahedron"}')
out = '\n'.join(L)
print(out)
open(os.path.join(here, 'sheet_swap.out'), 'w', encoding='utf-8').write(out + '\n')
