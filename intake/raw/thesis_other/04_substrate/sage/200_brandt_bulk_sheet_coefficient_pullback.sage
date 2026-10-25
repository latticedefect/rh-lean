"""Receipt 200: pull the existing Brandt/bulk actions back to sheet modes.

This receipt asks whether receipts 180, 189, and 194 derive the physical
coefficients required by the released-face calculation in receipt 199.  It
separates what the existing actions fix (symmetry, rank, sign, and functional
dependence) from the missing field map and normalization.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def load_json(path):
    return json.loads(path.read_text())


r180 = load_json(ROOT / "11_qm_brandt_arithmetic/sage/_out/180_involution_energy_ricci_compression.json")
r186 = load_json(ROOT / "11_qm_brandt_arithmetic/sage/_out/186_brandt_golden_sector_bell_derivation.json")
r189 = load_json(ROOT / "11_qm_brandt_arithmetic/sage/_out/189_s3_e8_bond_action_and_polar_map.json")
r194 = load_json(HERE / "_out/194_perfect_square_maxwell_bianchi_completion.json")
r199 = load_json(HERE / "_out/199_face_deformation_sheet_stability.json")

check("receipt_180_dependency_passes", r180["all_pass"])
check("receipt_186_dependency_passes", r186["checks_passed"] == r186["checks_total"])
check("receipt_189_dependency_passes", r189["checks_passed"] == r189["checks_total"])
check("receipt_194_dependency_passes", r194["all_pass"])
check("receipt_199_dependency_passes", r199["all_pass"])
check("Brandt_pair_Hessian_has_rank_three", r189["bond_rank"] == 3)
check("Brandt_pair_Hessian_has_one_ground_ray", r189["ground_kernel_dimension"] == 1)

# Reconstruct receipt 189's exact Hessian from the actual restricted Brandt
# operator, rather than inferring its spectrum from rank alone.
K5.<sqrt_five> = QuadraticField(5)
A = matrix(K5, r186["restricted_operator"])
I2 = identity_matrix(K5, 2)
Zg = (2*A + I2) / sqrt_five
quarter_turn = matrix(K5, [[0, -1], [1, 0]])
Xg = quarter_turn * Zg


def delta(operator):
    return operator.tensor_product(I2) - I2.tensor_product(operator.transpose())


Hactual = (delta(Zg).transpose()*delta(Zg) + delta(Xg).transpose()*delta(Xg))/2
x = Hactual.charpoly().parent().gen()
check("actual_Brandt_pair_spectrum_is_0_2_2_4",
      Hactual.charpoly() == x*(x-2)**2*(x-4))

# In an orthonormal eigenbasis the normalized Brandt pair Hessian has spectrum
# {0,2,2,4}.  Let psi(q)=psi_0+J q be any linear displacement-to-pair-field
# map.  The pullback force and Hessian are
#
#   f_pair = kappa J^T H_sync psi_0,
#   K_pair = kappa J^T H_sync J.
#
# Taking the existing action about its stated coevaluation ground ray makes
# H_sync psi_0=0, hence f_pair=0 for every J: no rim prestress is generated.
P = PolynomialRing(QQ, names=(
    "j00", "j01", "j02", "j10", "j11", "j12",
    "j20", "j21", "j22", "j30", "j31", "j32",
))
js = P.gens()
J = matrix(P, 4, 3, js)
Hsync = diagonal_matrix(P, [0, 2, 2, 4])  # exact spectral normal form of Hactual
psi0 = vector(P, [1, 0, 0, 0])
pullback_tadpole = J.transpose() * Hsync * psi0
pullback_hessian = J.transpose() * Hsync * J

check("centered_Brandt_ground_has_zero_pair_gradient", Hsync * psi0 == 0)
check("every_linear_sheet_pullback_has_zero_prestress", pullback_tadpole == 0)
check("pair_pullback_rank_is_at_most_three", pullback_hessian.rank() <= 3)

# The physical coefficient is kappa times the square of the (unspecified)
# displacement-field conversion.  Rescaling that conversion changes the
# effective spring constant while preserving every finite Brandt identity.
S = PolynomialRing(QQ, names=("kappa", "c_f", "gamma_R", "omega_2", "c_h"))
kappa, c_f, gamma_R, omega_2, c_h = S.gens()
kf_effective = kappa * c_f**2
Gamma_rate = c_h * gamma_R * omega_2**2

check("field_map_rescaling_changes_effective_rim_stiffness",
      kf_effective.subs({c_f: 2*c_f}) == 4*kf_effective)
check("Ricci_loading_is_even_in_compression_frequency",
      Gamma_rate.subs({omega_2: -omega_2}) == Gamma_rate)
check("free_Ricci_coupling_rescales_the_loading_rate",
      Gamma_rate.subs({gamma_R: 2*gamma_R}) == 2*Gamma_rate)

# The most direct equality guess allowed by S3 symmetry, k_f=k_s, is not a
# derivation and is mechanically wrong.  Receipt 199 gives the doublet product
# in units k_s=1.  Its sign is negative at k_f/k_s=1 and 2; it first becomes
# positive above sqrt(3)+5/3.  The choice 4 is stable but is not selected by
# the Brandt spectrum without choosing J and a common normalization.
K.<root_three> = QuadraticField(3)


def doublet_product(ratio):
    return (6 - 3*root_three)*ratio - (1 + root_three)


critical_ratio = root_three + K(5)/3
check("equal_rim_and_spoke_stiffness_buckles", doublet_product(1) == 5 - 4*root_three and doublet_product(1) < 0)
check("twice_spoke_rim_stiffness_still_buckles", doublet_product(2) == 11 - 7*root_three and doublet_product(2) < 0)
check("four_times_spoke_rim_stiffness_is_in_stable_region", doublet_product(4) == 23 - 13*root_three and doublet_product(4) > 0)
check("receipt_199_threshold_is_exact", doublet_product(critical_ratio) == 0)

# Receipt 194 contains a one-dimensional scalar residual.  It locks
# coefficients within that perfect square but cannot determine the relative
# normalization of the independent rank-three pair term.
check("scalar_perfect_square_is_rank_one", matrix(QQ, [[1]]).rank() == 1)
check("scalar_square_cannot_replace_pair_Hessian", matrix(QQ, [[1]]).rank() != Hsync.rank())

data = {
    "receipt": 200,
    "question": "Do the existing Brandt and bulk actions derive the released-sheet coefficients?",
    "pullback": {
        "field_map": "psi(q)=psi_0+J q",
        "pair_force": "f_pair=kappa J^T H_sync psi_0",
        "pair_hessian": "K_pair=kappa J^T H_sync J",
        "existing_ground": "H_sync psi_0=0, hence f_pair=0 for every J",
        "effective_rim_scale": "k_f^eff=kappa c_f^2",
        "conditional_Ricci_rate": "Gamma_rate=c_h gamma_R omega_2^2",
    },
    "derived_from_existing_dynamics": [
        "S3/E8 symmetry makes the three rim-channel weights equal",
        "the normalized pair quadratic form has rank three and one ground ray",
        "the conditional Ricci loading rate is even and nonnegative for c_h gamma_R>=0",
        "the scalar perfect square locks coefficients only inside its rank-one residual",
    ],
    "not_derived": [
        "the nonzero equilibrium rim prestress; the existing centered pair action gives zero tadpole",
        "the ratio k_f/k_s; kappa, the map J, and its physical normalization are unspecified",
        "the physical height stiffness Gamma; receipt 180 assumes gamma_R and supplies a flow rate, not a sheet potential",
        "a map from the 15-state Brandt/bulk variables to the four-site deformation tangent",
    ],
    "mechanical_consequence": {
        "equal_stiffness_guess": "k_f/k_s=1 gives 5-4 sqrt(3)<0 and buckles",
        "twice_stiffness_guess": "k_f/k_s=2 gives 11-7 sqrt(3)<0 and buckles",
        "stable_example_not_derived": "k_f/k_s=4 gives 23-13 sqrt(3)>0",
        "exact_threshold": "k_f/k_s>sqrt(3)+5/3",
    },
    "minimal_missing_data": [
        "a displacement-to-Brandt/bulk field map J with physical units",
        "a common action normalization tying kappa to the spoke stiffness k_s",
        "a strained background psi_0 or explicit linear coupling producing the rim tadpole",
        "a height-to-Ricci potential coupling fixing Gamma rather than only a conditional flow rate",
    ],
    "conclusion": (
        "The current Brandt/bulk dynamics derives symmetry, rank, and conditional sign, "
        "but not the three required numerical coefficients.  Its centered ground state "
        "provably cannot generate the required prestress."
    ),
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

out_path = OUT / "200_brandt_bulk_sheet_coefficient_pullback.json"
out_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "conclusion": data["conclusion"],
    "output": str(out_path),
}, indent=2))
