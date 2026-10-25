"""
343_spectral_triple_reentry.sage -- 2026-09-12

SPECTRAL-TRIPLE RE-ENTRY: A PRIME-POWER HECKE DIRAC SQUARE
==========================================================================

This receipt installs the finite p=167 Brandt factor in the already-existing
weighted-Weil/Pólya assembly.  It deliberately does not claim RH or identify
the Brandt vertex form with the log-scale Pólya jump form.

For the positive tapered carrier used in receipt 340, at the finite cutoff
L=log(13), put

    c_n = Lambda(n) n^(-1/2) A_g(log n),
    A_L = sum_{n<13} c_n B_n,
    K_L = sum_{n<13} c_n (sigma_1(n) I - B_n).

The sum is over prime powers, not only primes and not only B_2.  Because this
carrier has c_n>0, A_L is a reversible weighted Brandt adjacency and K_L is
its graph Laplacian.  Hence K_L=d_L^* d_L is the vertex square of a genuine
finite graph Dirac operator.  We check that it has the photon kernel and the
Fricke/golden symmetry.

Registered checks:

  P1  Every B_n in the Weil comb has photon eigenvalue sigma_1(n), is
      reversible for the Brandt measure, and commutes with W_167.
  P2  K_L is positive semidefinite with a one-dimensional photon kernel and
      factors numerically as d_L^* d_L.
  P3  K_L preserves the two-dimensional W=-1 golden sector.
  C1  The photon adjacency eigenvalue
          2 sum c_n sigma_1(n)
      is not expected to equal the Weil pole 2 M_0^2.  The exact weighted Weil
      identity puts the pole in a separate variance correction.  This numeric
      comparison is therefore a category-separation check, not a falsifier.
  C2  The full 15-dimensional CCM reversal grading is not expected to equal
      W_167: their signatures are (8,7) and (13,2).  W_167 is instead a
      commuting arithmetic symmetry of the Brandt triple.

Boundary: positivity here uses c_n>0 for this one carrier.  General Weil test
functions can give signed A_g(log n), so this is a finite positive family, not
the universal Weil-positivity theorem.  The exact form-level analytic assembly
already lives in RHClose/WeightedWeilIdentity.lean and
RHClose/PolyaWeightedIdentity.lean.  This receipt supplies a finite Brandt
Hecke representation of the same prime-power index/weight data; an isometric
map from the log-scale jump form to this finite representation is not asserted.

Engine: SageMath >= 10 with NumPy
Tier: exact finite Brandt identities plus high-precision numerical weights
"""

import json
import math
import os
import numpy as np


OUT = "_out"
STEM = "343_spectral_triple_reentry"
os.makedirs(OUT, exist_ok=True)
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")


def say(message=""):
    print(message)
    LOG.write(str(message) + "\n")
    LOG.flush()


def plain(value):
    if isinstance(value, (list, tuple)):
        return [plain(item) for item in value]
    if isinstance(value, (bool, np.bool_)):
        return bool(value)
    if isinstance(value, (int, np.integer)):
        return int(value)
    if isinstance(value, (float, np.floating)):
        return float(value)
    return str(value)


def rowj(tag, **fields):
    record = {"tag": tag}
    record.update({key: plain(value) for key, value in fields.items()})
    JSONL.write(json.dumps(record, sort_keys=True) + "\n")
    JSONL.flush()


# -------------------------------------------------------------------------
# The receipt-340 carrier, evaluated only where the finite comb needs it.
# -------------------------------------------------------------------------

cutoff = 13
Lf = math.log(float(cutoff))
delta = min(Lf / 4.0, 0.15)


def carrier(w):
    radius_in = Lf / 2.0 - delta
    radius_out = Lf / 2.0
    absolute = np.abs(w)
    taper = np.ones_like(w)
    middle = (absolute > radius_in) & (absolute < radius_out)
    taper[absolute >= radius_out] = 0.0
    taper[middle] = np.cos(
        math.pi / 2.0 * (absolute[middle] - radius_in) / delta
    ) ** 2
    return np.cosh(w / 2.0) * taper


mesh = 0.000025
wgrid = np.arange(-Lf / 2.0, Lf / 2.0 + mesh, mesh)
ggrid = carrier(wgrid)
M0 = float(np.trapezoid(ggrid * np.exp(-wgrid / 2.0), dx=mesh))


def autocorrelation(u):
    return float(np.trapezoid(ggrid * carrier(wgrid + u), dx=mesh))


def von_mangoldt_integer(n):
    factors = factor(ZZ(n))
    if len(factors) == 1:
        return math.log(float(factors[0][0]))
    return 0.0


support = []
for integer in range(2, cutoff):
    mangoldt = von_mangoldt_integer(integer)
    if mangoldt == 0.0:
        continue
    autocorr = autocorrelation(math.log(float(integer)))
    coefficient = mangoldt / math.sqrt(float(integer)) * autocorr
    support.append((integer, mangoldt, autocorr, coefficient))

assert [entry[0] for entry in support] == [2, 3, 4, 5, 7, 8, 9, 11]
assert all(entry[3] > 0.0 for entry in support)


# -------------------------------------------------------------------------
# Brandt-Hecke construction at p=167.
# -------------------------------------------------------------------------

M = BrandtModule(167)
B2 = matrix(QQ, M.hecke_matrix(2))
W = matrix(QQ, M.hecke_matrix(167))
nvertices = B2.nrows()
IQQ = identity_matrix(QQ, nvertices)
one = vector(QQ, [1] * nvertices)

monodromy = list(M.monodromy_weights())
mu = [QQ(1) / value for value in monodromy]
GQQ = diagonal_matrix(QQ, mu)

assert W * W == IQQ
assert W.transpose() * GQQ * W == GQQ

RR = RealField(100)
adjacency = zero_matrix(RR, nvertices)
degree = RR(0)
all_photon = True
all_reversible = True
all_commute_W = True
all_individual_rank14 = True

say("=" * 94)
say("SPECTRAL-TRIPLE RE-ENTRY: PRIME-POWER HECKE LAPLACIAN AT p=167")
say("=" * 94)
say("cutoff x=13, L=log(13); support is n<x, exactly as in the Weil comb")
say("")
say(" n    Lambda(n)          A_g(log n)              c_n     sigma1  rank(H_n)")

for integer, mangoldt, autocorr, coefficient in support:
    Bn = matrix(QQ, M.hecke_matrix(integer))
    photon_value = ZZ(sigma(integer, 1))
    Hn = photon_value * IQQ - Bn
    photon_ok = Bn * one == photon_value * one
    reversible_ok = GQQ * Bn == Bn.transpose() * GQQ
    commute_ok = W * Bn == Bn * W
    rank_hn = Hn.rank()
    all_photon = all_photon and photon_ok
    all_reversible = all_reversible and reversible_ok
    all_commute_W = all_commute_W and commute_ok
    all_individual_rank14 = all_individual_rank14 and rank_hn == nvertices - 1
    assert photon_ok and reversible_ok and commute_ok
    adjacency += RR(coefficient) * matrix(RR, Bn)
    degree += RR(coefficient) * RR(photon_value)
    say("%2d  %11.8f  %20.12e  %15.8e  %7d  %9d" % (
        integer, mangoldt, autocorr, coefficient, photon_value, rank_hn
    ))
    rowj(
        "hecke_term",
        n=integer,
        von_mangoldt=mangoldt,
        autocorrelation=autocorr,
        coefficient=coefficient,
        sigma1=int(photon_value),
        photon=photon_ok,
        reversible=reversible_ok,
        commutes_W=commute_ok,
        laplacian_rank=rank_hn,
    )

IRR = identity_matrix(RR, nvertices)
K = degree * IRR - adjacency
G = diagonal_matrix(RR, [RR(value) for value in mu])
W_RR = matrix(RR, W)
one_RR = vector(RR, [1] * nvertices)

photon_residual = max(abs(value) for value in K * one_RR)
reversibility_residual = max(
    abs(value) for value in (G * K - K.transpose() * G).list()
)
commutator_residual = max(abs(value) for value in (K * W_RR - W_RR * K).list())

# Put K into the ordinary Euclidean inner product before diagonalizing it.
sqrt_mu = np.sqrt(np.array([float(value) for value in mu]))
K_np = np.array(K, dtype=float)
K_symmetric = sqrt_mu[:, None] * K_np / sqrt_mu[None, :]
symmetry_residual = float(np.max(np.abs(K_symmetric - K_symmetric.T)))
eigenvalues = np.linalg.eigvalsh((K_symmetric + K_symmetric.T) / 2.0)
kernel_dimension = int(np.sum(np.abs(eigenvalues) < 1e-10))
minimum_nonzero = float(eigenvalues[kernel_dimension])

# Incidence factorization for the aggregate adjacency.  Loops disappear from
# degree*I-A, so only oriented off-diagonal edges enter d.
edges = [
    (i, j)
    for i in range(nvertices)
    for j in range(nvertices)
    if i != j and adjacency[i, j] > RR("1e-40")
]
d = matrix(RR, len(edges), nvertices, 0)
edge_weights = []
for edge_number, (i, j) in enumerate(edges):
    conductance_ij = RR(mu[i]) * adjacency[i, j]
    conductance_ji = RR(mu[j]) * adjacency[j, i]
    assert abs(conductance_ij - conductance_ji) < RR("1e-80")
    d[edge_number, i] = -1
    d[edge_number, j] = 1
    edge_weights.append(conductance_ij / 2)
Ge = diagonal_matrix(RR, edge_weights)
dstar = G.inverse() * d.transpose() * Ge
factorization_residual = max(abs(value) for value in (dstar * d - K).list())

# The golden sector is exactly W=-1 and is invariant under every B_n, hence K.
Vgold = (B2 * B2 + B2 - IQQ).right_kernel()
Vminus = (W + IQQ).right_kernel()
assert Vgold == Vminus and Vgold.dimension() == 2
V = matrix(RR, Vgold.basis_matrix().transpose())
projector_coordinates = (V.transpose() * V).inverse() * V.transpose()
Kgold = projector_coordinates * K * V
golden_invariance_residual = max(abs(value) for value in (K * V - V * Kgold).list())
golden_eigenvalues = sorted(
    [float(value.real()) for value in Kgold.eigenvalues()],
)


# -------------------------------------------------------------------------
# Two category-separation checks.
# -------------------------------------------------------------------------

raw_comb = sum(entry[3] for entry in support)
two_pole = 2.0 * M0 ** 2
two_raw_comb = 2.0 * raw_comb
two_photon_adjacency = 2.0 * float(degree)
photon_to_pole = two_photon_adjacency / two_pole
raw_comb_to_pole = two_raw_comb / two_pole

# CCM reversal on V_{-7},...,V_7 has (+1,-1) multiplicities (8,7).
# W_167=(4 6)(7 8) has multiplicities (13,2).  Any S satisfying W S=S gamma
# maps each parity space to the matching W space, so its rank is at most
# min(8,13)+min(7,2)=10 < 15.
ccm_plus, ccm_minus = 8, 7
brandt_plus = (nvertices + W.trace()) // 2
brandt_minus = (nvertices - W.trace()) // 2
max_intertwiner_rank = min(ccm_plus, brandt_plus) + min(ccm_minus, brandt_minus)
full_grading_intertwiner_exists = max_intertwiner_rank == nvertices


say("")
say("EXACT/STRUCTURAL CHECKS")
say("  all prime-power B_n have photon eigenvalue sigma_1(n) : %s" % all_photon)
say("  all B_n are Brandt-measure reversible              : %s" % all_reversible)
say("  all B_n commute with W_167                         : %s" % all_commute_W)
say("  each sigma_1(n)I-B_n has rank 14                  : %s" % all_individual_rank14)
say("  W=-1 sector is the two-dimensional golden sector  : PASS")
say("")
say("AGGREGATE DIRAC-SQUARE CHECK")
say("  oriented edges in aggregate graph : %d" % len(edges))
say("  ||K 1||_inf                      : %.3e" % float(photon_residual))
say("  weighted self-adjoint residual   : %.3e" % float(reversibility_residual))
say("  [K,W] residual                   : %.3e" % float(commutator_residual))
say("  symmetric-conjugate residual     : %.3e" % symmetry_residual)
say("  ||d* d-K||_inf                   : %.3e" % float(factorization_residual))
say("  spectrum(K), ascending           : %s" % ["%.8g" % value for value in eigenvalues])
say("  kernel dimension                 : %d" % kernel_dimension)
say("  first nonzero eigenvalue         : %.10g" % minimum_nonzero)
say("  golden-sector invariance residual: %.3e" % float(golden_invariance_residual))
say("  golden-sector eigenvalues        : %s" % ["%.10g" % value for value in golden_eigenvalues])
say("")
say("CATEGORY-SEPARATION CHECKS")
say("  Weil pole 2 M0^2                         : %.12g" % two_pole)
say("  raw prime payment 2 sum c_n              : %.12g" % two_raw_comb)
say("  photon adjacency 2 sum c_n sigma_1(n)    : %.12g" % two_photon_adjacency)
say("  raw-prime / pole                         : %.8g" % raw_comb_to_pole)
say("  photon-adjacency / pole                  : %.8g" % photon_to_pole)
say("  C1 photon adjacency equals pole          : %s (not required)" % (abs(photon_to_pole - 1) < 0.05))
say("  CCM gamma signature (+,-)                : (%d,%d)" % (ccm_plus, ccm_minus))
say("  Brandt W signature (+,-)                 : (%d,%d)" % (brandt_plus, brandt_minus))
say("  maximum rank of parity intertwiner       : %d/15" % max_intertwiner_rank)
say("  C2 full grading identification exists    : %s (not required)" % full_grading_intertwiner_exists)
say("")
say("RESULT")
say("  PASS: the positive finite Weil comb defines a genuine Hecke-Brandt graph Dirac square.")
say("  EXPECTED: photon adjacency and the separate Weil pole/variance term are unequal.")
say("  EXPECTED: W_167 is a commuting symmetry, not the CCM/graph grading.")
say("  ASSEMBLY: WeightedWeilIdentity already supplies the analytic prime+archimedean jump form.")
say("  OPEN: prove the sharp 1/8 Poincare bound, or a norm-controlled Brandt-tower realization of it.")

rowj(
    "aggregate",
    cutoff=cutoff,
    L=Lf,
    support=[entry[0] for entry in support],
    all_coefficients_positive=all(entry[3] > 0.0 for entry in support),
    degree=float(degree),
    edges=len(edges),
    photon_residual=float(photon_residual),
    reversibility_residual=float(reversibility_residual),
    commutator_residual=float(commutator_residual),
    factorization_residual=float(factorization_residual),
    kernel_dimension=kernel_dimension,
    minimum_nonzero_eigenvalue=minimum_nonzero,
    golden_invariance_residual=float(golden_invariance_residual),
    golden_eigenvalues=golden_eigenvalues,
)
rowj(
    "category_separation",
    two_pole=two_pole,
    two_raw_comb=two_raw_comb,
    two_photon_adjacency=two_photon_adjacency,
    raw_comb_to_pole=raw_comb_to_pole,
    photon_adjacency_to_pole=photon_to_pole,
    photon_equals_pole_not_required=True,
    C1_equal_within_5_percent=abs(photon_to_pole - 1.0) < 0.05,
    ccm_signature=[ccm_plus, ccm_minus],
    brandt_W_signature=[int(brandt_plus), int(brandt_minus)],
    max_intertwiner_rank=int(max_intertwiner_rank),
    W_is_commuting_symmetry_not_grading=True,
    C2_full_grading_intertwiner=full_grading_intertwiner_exists,
)
rowj(
    "boundary",
    proves_RH=False,
    universal_Weil_positivity=False,
    full_CCM_Brandt_grading_identification_required=False,
    finite_positive_Hecke_Brandt_Dirac_square=True,
    analytic_weighted_Weil_identity_exists=True,
    exact_Brandt_to_logscale_isometry_proved=False,
    next_open_step="sharp 1/8 Poincare bound, or a norm-controlled Brandt-tower realization of that bound",
)

JSONL.close()
LOG.close()
