from sage.all import *
from pathlib import Path
import hashlib
import json


checks = []
data = {}


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    checks.append(name)
    print("PASS " + name, flush=True)


module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
dimension = brandt.nrows()
metric = diagonal_matrix(QQ, [1 / QQ(weight) for weight in module.monodromy_weights()])
identity = identity_matrix(QQ, dimension)
constant = vector(QQ, [1] * dimension)
laplacian = 3 * identity - brandt
mass = (constant * metric).dot_product(constant)
stationary = metric * constant / mass
ward_projector = constant.column() * stationary.row()

check("fifteen Brandt states", dimension == 15)
check("reversible metric", metric * brandt == brandt.transpose() * metric)
check("row-sum Ward identity", laplacian * constant == 0)
check("unique constant kernel", laplacian.rank() == 14)
check("normalized stationary measure", sum(stationary) == 1 and all(weight > 0 for weight in stationary))
check("Ward projector is idempotent", ward_projector^2 == ward_projector)
check("left and right Ward kernels", laplacian * ward_projector == 0 and ward_projector * laplacian == 0)
check("no single-site stationary weight equals backbone duty",
      all(weight != QQ(1)/137 for weight in stationary))
check("every nonempty site-selection gate exceeds backbone duty in this measure",
      min(stationary) > QQ(1)/137)
data["stationary_weights"] = [str(weight) for weight in stationary]

conductance = metric * brandt
edges = [(first, second) for first in range(dimension) for second in range(first + 1, dimension)
         if conductance[first, second] != 0]
edge_stiffness = zero_matrix(QQ, dimension)
protected_tangents = True
for first, second in edges:
    difference = vector(QQ, [int(slot == first) - int(slot == second) for slot in range(dimension)])
    edge_form = difference.column() * difference.row()
    edge_stiffness += conductance[first, second] * edge_form
    deformation = metric.inverse() * edge_form
    protected_tangents = protected_tangents and (
        deformation * constant == 0 and ward_projector * deformation == 0
        and deformation * ward_projector == 0
        and (laplacian * deformation + deformation * laplacian) * constant == 0)
check("actual Brandt quadratic action equals sum of edge differences", edge_stiffness == metric * laplacian)
check("every reversible edge-weight tangent has zero finite Ward transition", protected_tangents)
data["edge_count"] = len(edges)

phase, electron_phase, photon_phase = var("phase electron_phase photon_phase")
electron_inertia, photon_inertia, coupling, total_rate = var("electron_inertia photon_inertia coupling total_rate")
assume(electron_inertia > 0, photon_inertia > 0, coupling > 0)
partition = total_rate * (1 + cos(phase)) / 2
partition_average = integral(partition, phase, -pi, pi) / (2*pi)
check("existing cosine rate partition averages to one half", (partition_average - total_rate/2).simplify_full() == 0)

potential = coupling * (1 - cos(electron_phase - photon_phase))
check("relative-phase coupling preserves common shift",
      (potential.diff(electron_phase) + potential.diff(photon_phase)).simplify_full() == 0)
stiffness = matrix(SR, [[potential.diff(first).diff(second).subs({electron_phase:0, photon_phase:0})
                         for second in [electron_phase, photon_phase]]
                        for first in [electron_phase, photon_phase]])
inertia = diagonal_matrix(SR, [electron_inertia, photon_inertia])
evolution = inertia.inverse() * stiffness
check("common phase remains a zero mode", stiffness * vector(SR, [1,1]) == 0)
check("relative phase has positive squared frequency",
      (evolution.trace() - coupling*(1/electron_inertia + 1/photon_inertia)).simplify_full() == 0
      and evolution.det() == 0)
data["relative_phase"] = {
    "potential": str(potential),
    "mass_matrix": str(stiffness),
    "nonzero_frequency_squared": str(evolution.trace()),
    "scope": "two fixed-amplitude regions of an edge-phase action; identifying them as electron and photon is additional",
}

thermal_strength = var("thermal_strength")
relative_weight = exp(thermal_strength * cos(phase))
check("relative thermal weight remains even", relative_weight.subs(phase=-phase) == relative_weight)
check("uncoupled relative measure is uniform", relative_weight.subs(thermal_strength=0) == 1)
check("coupled relative measure need not be uniform", relative_weight.diff(phase).simplify_full() != 0)

half_width = var("half_width")
duty = integral(1/(2*pi), phase, -half_width, half_width)
check("uniform phase-window fraction", (duty-half_width/pi).simplify_full() == 0)
check("half-cycle acceptance yields one half", duty.subs(half_width=pi/2) == QQ(1)/2)
check("one in 137 needs specified angular width", duty.subs(half_width=pi/137) == QQ(1)/137)
check("another window is allowed by the same common symmetry", duty.subs(half_width=pi/5) == QQ(1)/5)
threshold = cos(pi/137)
data["target_width_diagnostic_only"] = {
    "half_width": "pi/137",
    "full_width_radians": str((2*pi/137).n(80)),
    "cosine_threshold": str(threshold.n(80)),
    "relative_energy_threshold_over_coupling": str((1-threshold).n(80)),
    "status": "values required by the target, not predictions",
}

modulus, radial_quadratic, radial_quartic = var("modulus radial_quadratic radial_quartic")
landau = -radial_quadratic*modulus^2/2 + radial_quartic*modulus^4/4
check("existing Landau potential does not select phase window", landau.diff(phase) == 0)

spectral = PolynomialRing(QQ, "spectral").gen()
characteristic = brandt.charpoly(spectral.parent().variable_name())
golden = spectral^2 + spectral - 1
check("golden factor persists in the tested matrix", characteristic % golden == 0)
logarithmic_radial_derivative = -1 + characteristic.derivative()/characteristic + 122/spectral
check("radial determinant action has no phase variable",
      logarithmic_radial_derivative.parent().variable_names() == ("spectral",))

data["status"] = "phase_measure_partly_derived_exchange_window_unselected"
data["checks_passed"] = len(checks)
data["checks"] = checks
data["source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
data["limits"] = [
    "no 137-state phase space or 1/137 gate imposed as a prediction",
    "common-phase Haar measure does not determine relative-phase occupation",
    "relative coupling retains a zero mode but introduces a coupling and inertia",
    "no photon emission rate or normalized QED matrix element derived",
    "zero Ward mixing concerns pure finite metric deformations, not every interaction",
]
output = Path(__file__).resolve().parent / "_out" / "duty_cycle_cell_action_test.json"
output.parent.mkdir(exist_ok=True)
output.write_text(json.dumps(data, indent=2) + "\n")
print(json.dumps(data, indent=2))
