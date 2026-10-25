# =============================================================================
# 190_prism_cell_color_transport.sage
#
# Is the pair variable of receipts 187--189 equivalently an intercell
# transporter carrying the prism cell's transverse color/chiral charge?
#
# The calculation is only 2x2 and 4x4 exact linear algebra.  It does not run
# a graph census or rebuild the Brandt module.
#
# Date: 2026-09-09
# Framework author: Tom Blackburn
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


def vec_col(M):
    """Column-major vectorization, compatible with Kronecker identities."""
    return vector(M.base_ring(), [M[i, j] for j in range(M.ncols())
                                  for i in range(M.nrows())])


def delta_lr(O_left, O_right):
    """Intertwining residual on vec(T)."""
    ring = O_left.base_ring()
    identity = identity_matrix(ring, 2)
    return (O_left.tensor_product(identity)
            - identity.tensor_product(O_right.transpose()))


print("=" * 82)
print(" RECEIPT 190: PRISM-CELL COLOR TRANSPORT AS THE GOLDEN PAIR VARIABLE")
print("=" * 82)

here = os.path.dirname(__file__)
source_path = os.path.join(here, "_out", "189_s3_e8_bond_action_and_polar_map.json")
with open(source_path) as handle:
    source = json.load(handle)

check("dependency is receipt 189", source["receipt"] == 189)
check("receipt 189 recorded a complete exact run",
      source["checks_passed"] == source["checks_total"] == 43)
check("receipt 189 bond Hessian has rank three", source["bond_rank"] == 3)

# The actual golden restriction extracted from B_2(167) in receipt 186.
K = QuadraticField(5, 's5')
s5 = K.gen()
I2 = identity_matrix(K, 2)
A = matrix(K, [[0, -1], [-1, -1]])
Zg = (2 * A + I2) / s5
J = matrix(K, [[0, -1], [1, 0]])
Xg = J * Zg

check("Z_g is a symmetric involution", Zg.transpose() == Zg and Zg ** 2 == I2)
check("X_g is a symmetric involution", Xg.transpose() == Xg and Xg ** 2 == I2)
check("the two transported channel axes span a noncommuting algebra",
      Zg * Xg + Xg * Zg == 0)

# -----------------------------------------------------------------------------
# 1. The pair residual is exactly an intertwining defect
# -----------------------------------------------------------------------------
P = PolynomialRing(K, names=('a', 'b', 'c', 'd'))
a, b, c, d = P.gens()
T = matrix(P, [[a, b], [c, d]])
IP = identity_matrix(P, 2)

for label, O in [('Z', matrix(P, Zg)), ('X', matrix(P, Xg))]:
    lhs = delta_lr(O, O) * vec_col(T)
    rhs = vec_col(T * O.transpose() - O.transpose() * T)
    check("Delta_%s vec(T) is exactly the channel intertwining defect" % label,
          lhs == rhs)

# Build the linear map from a transporter T to both commutators.  The column
# order is the column-major order used by vec_col.
basis_T = [matrix(K, [[1, 0], [0, 0]]),
           matrix(K, [[0, 0], [1, 0]]),
           matrix(K, [[0, 1], [0, 0]]),
           matrix(K, [[0, 0], [0, 1]])]

def commutator_column(E):
    return vector(K, list(vec_col(E * Zg - Zg * E))
                     + list(vec_col(E * Xg - Xg * E)))

L = matrix(K, 8, 4, [entry for row in zip(*[list(commutator_column(E))
                                            for E in basis_T]) for entry in row])
check("joint transporter-defect map has rank three", L.rank() == 3)
check("its zero-defect transporter space is one-dimensional",
      L.right_kernel().dimension() == 1)
check("identity transport lies in the zero-defect space",
      L * vec_col(I2) == 0)
check("both golden channel axes force T to be scalar identity transport",
      L.right_kernel() == span(K, [vec_col(I2)]))

# -----------------------------------------------------------------------------
# 2. Equality with the pair action and its unique normalized ray
# -----------------------------------------------------------------------------
DZ = delta_lr(Zg, Zg)
DX = delta_lr(Xg, Xg)
Hsync = (DZ.transpose() * DZ + DX.transpose() * DX) / 2

check("transport Hessian has rank three", Hsync.rank() == 3)
check("transport Hessian kernel is vec(I)",
      Hsync.right_kernel() == span(K, [vec_col(I2)]))
check("zero transport cost is the coevaluation ray",
      Hsync * (vec_col(I2) / sqrt(K(2))) == 0)

t = polygen(K, 't')
check("a scalar zero-defect transporter is orthogonal only at t=+/-1",
      set((t ** 2 - 1).roots(K, multiplicities=False)) == {K(-1), K(1)})
check("orientation does not distinguish the two orthogonal zero-defect transporters",
      I2.det() == (-I2).det() == 1
      and (-I2).transpose() * (-I2) == I2
      and L * vec_col(-I2) == 0)
identity_projector = vec_col(I2).column() * vec_col(I2).row() / 2
negative_identity_projector = vec_col(-I2).column() * vec_col(-I2).row() / 2
check("both normalized identity transporters define the same unit-trace rank-one projector",
      identity_projector == negative_identity_projector
      and identity_projector.trace() == 1
      and identity_projector ** 2 == identity_projector
      and identity_projector.rank() == 1)

# -----------------------------------------------------------------------------
# 3. Local-frame covariance: the channel is carried, not frozen globally
# -----------------------------------------------------------------------------
# Rotate the target cell frame by J.  Then O_right=J O_left J^T and T=J is
# the exact zero-defect link transporter for both axes.
for label, O_left in [('Z', Zg), ('X', Xg)]:
    O_right = J * O_left * J.transpose()
    residual = delta_lr(O_left, O_right)
    check("rotated-frame %s channel is transported exactly by T=J" % label,
          residual * vec_col(J) == 0)

check("the frame transporter preserves channel norm", J.transpose() * J == I2)
check("the frame transporter preserves orientation", J.det() == 1)

# An arbitrary charge coordinate q in the two-dimensional imbalance plane is
# passed to the target coordinates as q_right=T q_left.  For aligned frames
# T=I; for the rotated example T=J.  Verify this without selecting a charge.
Q = PolynomialRing(K, names=('q0', 'q1'))
q0, q1 = Q.gens()
q = vector(Q, [q0, q1])
IQ = identity_matrix(Q, 2)
JQ = matrix(Q, J)
check("aligned prism cells pass every color coordinate unchanged", IQ * q == q)
check("rotated prism cells pass every color coordinate covariantly",
      (JQ * q).dot_product(JQ * q) == q.dot_product(q))

# -----------------------------------------------------------------------------
# 4. Boundary and machine output
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT: psi=vec(T) converts each Ward residual into an intertwining defect")
print("  EXACT: preserving both golden channel axes forces T proportional to identity")
print("  EXACT: orthogonal zero-cost transport is T=+/-I; both preserve orientation")
print("  EXACT: both choices define the same Bell ray; positive trace selects I by convention")
print("  EXACT: changing the target prism frame determines its transporter up to sign")
print("  IDENTIFICATION: the two golden coordinates are the prism cell color/chiral charge")
print("  OPEN: derive the link transporter and its stiffness from the old scalar/Maxwell action")

out_dir = os.path.join(here, "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "190_prism_cell_color_transport.json")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

payload = {
    "receipt": int(190),
    "dependency": "189_s3_e8_bond_action_and_polar_map.json",
    "dependency_checks": "43/43",
    "pair_variable": "psi=vec(T), with T the intercell channel transporter",
    "intertwining_identity": "Delta_(O_L,O_R) vec(T)=vec(T O_L^T-O_R^T T)",
    "aligned_zero_cost_transport": "T=tI; real orthogonal zero-cost transport is +/-I, both orientation-preserving and defining the same Bell ray",
    "representative_convention": "tr(T)>0 selects I from +/-I; this is an additional convention, not a consequence of orientation",
    "rotated_frame_transport": "O_R=J O_L J^T is carried by T=+/-J, with the same pair ray",
    "transport_hessian_rank": int(3),
    "zero_cost_pair_ray": "vec(I)/sqrt(2)",
    "physical_identification": "the transported two-coordinate charge is the prism cell transverse color/chiral charge",
    "remaining_open": [
        "derive the link transporter as microscopic prism-boundary data",
        "derive its stiffness and coupling to the scalar/Maxwell/gravity action",
        "derive the laboratory two-cell composition and detector dynamics",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
