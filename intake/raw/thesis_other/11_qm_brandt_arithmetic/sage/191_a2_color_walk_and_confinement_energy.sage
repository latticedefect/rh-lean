# =============================================================================
# 191_a2_color_walk_and_confinement_energy.sage
#
# Exact audit of Tom Blackburn's prism-cell rule:
#   if the neighboring color is red, the next channel is green or blue 50/50;
#   a (111) slice gives the six A2 color-transition nodes;
#   color balance is the zero-energy mode and persistent imbalance has linear cost.
#
# Only rational matrices of size at most 6x6 are used.
#
# Date: 2026-09-09
# =============================================================================

from sage.all import *
import json
import os

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


print("=" * 82)
print(" RECEIPT 191: 50/50 COLOR WALK, A2 HEXAGON, AND IMBALANCE ENERGY")
print("=" * 82)

here = os.path.dirname(__file__)
source_path = os.path.join(here, "_out", "190_prism_cell_color_transport.json")
with open(source_path) as handle:
    source = json.load(handle)

check("dependency is receipt 190", source["receipt"] == 190)
check("receipt 190 recorded a complete exact run",
      source["checks_passed"] == source["checks_total"] == 25)

# -----------------------------------------------------------------------------
# 1. Unique S3-symmetric, no-same-color, row-stochastic walk
# -----------------------------------------------------------------------------
I3 = identity_matrix(QQ, 3)
one = vector(QQ, [1, 1, 1])
J3 = one.column() * one.row()
P111 = J3 / 3
Q111 = I3 - P111
Pcolor = (J3 - I3) / 2

check("color walk is row stochastic", Pcolor * one == one)
check("color walk has no same-color hop", Pcolor.diagonal() == [0, 0, 0])
check("from red the two allowed colors have weights 1/2,1/2",
      list(Pcolor.row(0)) == [0, QQ(1) / 2, QQ(1) / 2])
check("the same 50/50 rule holds from every color",
      all(sorted([x for x in Pcolor.row(i) if x != 0]) == [QQ(1) / 2, QQ(1) / 2]
          for i in range(3)))

# Every S3-invariant matrix is aI+bJ.  Zero diagonal and row sum one force
# a=-1/2, b=1/2.  Verify the solved values explicitly.
constraint_matrix = matrix(QQ, [[1, 1], [1, 3]])
sol = constraint_matrix.solve_right(vector(QQ, [0, 1]))
check("S3 symmetry plus no self-hop and row sum uniquely force the walk",
      constraint_matrix.det() != 0 and sol == vector(QQ, [-QQ(1) / 2, QQ(1) / 2]))

check("color walk splits into balanced and imbalance projectors",
      Pcolor == P111 - Q111 / 2)
check("balanced color is the unique eigenvalue-one line",
      (Pcolor - I3).right_kernel() == span(QQ, [one]))
check("the transverse imbalance plane has eigenvalue -1/2",
      Pcolor * Q111 == -Q111 / 2)
check("color-walk spectrum is 1,-1/2,-1/2",
      Pcolor.charpoly() == (Pcolor.charpoly().parent().gen() - 1)
      * (Pcolor.charpoly().parent().gen() + QQ(1) / 2) ** 2)

# Closed form for every n-step color transfer.
n = var('n')
for m in range(0, 9):
    check("projector formula for P_color^%d" % m,
          Pcolor ** m == P111 + (-QQ(1) / 2) ** m * Q111)

# -----------------------------------------------------------------------------
# 2. The six directed color changes are exactly the A2 root hexagon
# -----------------------------------------------------------------------------
e = [vector(QQ, [1 if i == j else 0 for i in range(3)]) for j in range(3)]
a = e[0] - e[1]
b = e[0] - e[2]
c = e[1] - e[2]
roots = [a, b, c, -a, -b, -c]

check("there are six distinct directed color changes", len(set(tuple(r) for r in roots)) == 6)
check("every directed change lies in the (111) slice",
      all(r.dot_product(one) == 0 for r in roots))
check("every A2 transition node has squared norm two",
      all(r.dot_product(r) == 2 for r in roots))
check("the transition nodes span a rank-two plane", matrix(QQ, roots).rank() == 2)
check("successive nodes meet at 60 degrees",
      all(roots[i].dot_product(roots[(i + 1) % 6]) == 1 for i in range(6)))
check("opposite hexagon nodes are opposite color changes",
      all(roots[(i + 3) % 6] == -roots[i] for i in range(3)))
check("the six transition nodes have zero mean", sum(roots) == 0)

root_moment = sum(r.column() * r.row() for r in roots)
check("A2 hexagon second moment is 6 Q_111", root_moment == 6 * Q111)
check("stationary 1/6 transition moment resolves Q_111",
      root_moment / 6 == Q111)

# -----------------------------------------------------------------------------
# 3. Color balance is the unique zero of the normalized color energy
# -----------------------------------------------------------------------------
Lcolor = I3 - Pcolor
check("normalized color Laplacian is 3/2 Q_111", Lcolor == QQ(3) / 2 * Q111)
check("color energy has one balanced zero mode", Lcolor.right_kernel() == span(QQ, [one]))
check("color-energy spectrum is 0,3/2,3/2",
      Lcolor.charpoly() == Lcolor.charpoly().parent().gen()
      * (Lcolor.charpoly().parent().gen() - QQ(3) / 2) ** 2)

C = PolynomialRing(QQ, names=('r', 'g', 'b'))
r, g, bl = C.gens()
charge = vector(C, [r, g, bl])
energy = (charge.row() * matrix(C, Lcolor) * charge.column())[0, 0]
pair_difference_energy = ((r - g) ** 2 + (g - bl) ** 2 + (bl - r) ** 2) / 2
check("color energy is exactly the sum of pairwise imbalance squares",
      energy == pair_difference_energy)
check("balanced RGB has zero color energy", energy(r=1, g=1, b=1) == 0)
check("a pure red defect has unit local color energy", energy(r=1, g=0, b=0) == 1)
check("pure red, green and blue defects have equal energy",
      {energy(r=1, g=0, b=0), energy(r=0, g=1, b=0),
       energy(r=0, g=0, b=1)} == {1})

# If the same unbalanced defect is required on N consecutive cells and the
# action contains kappa c^T L c per cell, additivity gives a linear string cost.
N, kappa = var('N kappa')
single_defect_energy = energy(r=1, g=0, b=0)
check("persistent N-cell pure-color defect has linear additive cost",
      N * kappa * single_defect_energy == N * kappa)

# -----------------------------------------------------------------------------
# 4. Energy patterns on the six transition nodes
# -----------------------------------------------------------------------------
# The cyclic order above is a C6 hexagon.  Its Laplacian modes are the exact
# discrete phase/winding patterns available before any particle assignment.
A6 = matrix(QQ, 6, 6)
for i in range(6):
    A6[i, (i - 1) % 6] = 1
    A6[i, (i + 1) % 6] = 1
L6 = 2 * identity_matrix(QQ, 6) - A6
x = L6.charpoly().parent().gen()
check("hexagon energy spectrum is 0,1,1,3,3,4",
      L6.charpoly() == x * (x - 1) ** 2 * (x - 3) ** 2 * (x - 4))
check("hexagon has one constant zero-energy pattern", L6.right_kernel().dimension() == 1)

# Resolve the same spectrum by discrete winding number.  Reflection sends
# k to 6-k, producing the two conjugate/chiral doublets.
K6 = CyclotomicField(6)
z6 = K6.gen()
L6K = matrix(K6, L6)
fourier_vectors = []
fourier_energies = []
for k in range(6):
    vk = vector(K6, [z6 ** (k * m) for m in range(6)])
    Ek = 2 - z6 ** k - z6 ** (-k)
    fourier_vectors.append(vk)
    fourier_energies.append(Ek)
    check("hexagon winding k=%d has the exact Fourier energy" % k,
          L6K * vk == Ek * vk)

check("the six winding patterns form a complete basis",
      matrix(K6, fourier_vectors).rank() == 6)
check("ordered winding energies are 0,1,3,4,3,1",
      fourier_energies == [K6(v) for v in [0, 1, 3, 4, 3, 1]])

# -----------------------------------------------------------------------------
# 5. Boundary and output
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT: no same-color hop + S3 + normalization gives 50/50 to the other colors")
print("  EXACT: six directed color changes are the A2 hexagon in the (111) plane")
print("  EXACT: their stationary moment is Q_111, the magic-angle tight frame")
print("  EXACT: RGB balance is the unique zero-energy color line")
print("  EXACT: hexagon winding energies are 0,1,3,4,3,1 with k<->6-k pairs")
print("  CONDITIONAL: a defect maintained through N cells costs energy proportional to N")
print("  OPEN: assign the hexagon phase/energy patterns to the observed particle spectrum")

out_dir = os.path.join(here, "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "191_a2_color_walk_and_confinement_energy.json")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

payload = {
    "receipt": int(191),
    "dependency": "190_prism_cell_color_transport.json",
    "dependency_checks": "25/25",
    "color_walk": "P=(J-I)/2=P_111-(1/2)Q_111",
    "conditional_rule": "from each color, the other two occur with weights 1/2 and 1/2",
    "color_walk_spectrum": ["1", "-1/2", "-1/2"],
    "a2_nodes": "six directed changes e_j-e_i in the (111) plane",
    "a2_stationary_moment": "(1/6) sum_alpha alpha alpha^T=Q_111",
    "color_energy": "c^T(I-P)c=((r-g)^2+(g-b)^2+(b-r)^2)/2",
    "color_energy_spectrum": ["0", "3/2", "3/2"],
    "balanced_zero_mode": "span(1,1,1)",
    "persistent_defect_cost": "E_N=N kappa for a unit pure-color defect, conditional on additive local action",
    "hexagon_energy_spectrum": [int(0), int(1), int(1), int(3), int(3), int(4)],
    "hexagon_winding_energies": [int(0), int(1), int(3), int(4), int(3), int(1)],
    "hexagon_reflection_pairs": ["1<->5", "2<->4", "0 fixed", "3 fixed"],
    "open": "map the hexagon phase/winding patterns and Brandt energies to particle species and derive the local color energy from the microscopic action",
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
