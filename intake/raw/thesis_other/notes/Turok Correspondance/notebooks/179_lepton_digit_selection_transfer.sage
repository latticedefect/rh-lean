from sage.all import *
from pathlib import Path
from itertools import permutations, product
import json

directory = Path(__file__).resolve().parent
output = directory/"_out"
output.mkdir(exist_ok=True)
receipt = {}
lines = []


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


def encode_vector(value):
    return [str(entry) for entry in value]


constraints = matrix(QQ,[
    [1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],
    [1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
    [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],
    [1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1],
])
assert constraints.det() == -768
corners = constraints.matrix_from_rows([0,1,4,5,6,7])
identity = identity_matrix(QQ,8)
directions = [vector(QQ,[-1,-1,-1,0,1,1,1,0]),
              vector(QQ,[0,-1,-1,-1,0,1,1,1])]
assert all(corners*direction == 0 for direction in directions)
prior = json.loads((output/"177_perfect_square_digit_metric.json").read_text())
metrics = {"euclidean":identity}
for name,data in prior["golden_operators"].items():
    operator = matrix(QQ,data["operator"])
    assert operator**2+operator == identity and operator.is_symmetric()
    metrics[name+"_square"] = (3*identity-operator)**2
    metrics[name+"_ward_pair"] = 75*identity+8*operator
assert all(metric.is_positive_definite() for metric in metrics.values())
muon = vector(QQ,[0,-1,-22,35,9,-85,-53,116])
tau = vector(QQ,[0,-21,-34,-49,89,-103,-116,86])
muon_backbone = vector(QQ,[-1,0,0,0,0,0,0,0])
tau_backbone = vector(QQ,[-37,-74,-37,0,0,0,0,0])
muon_frustration = muon-muon_backbone
tau_frustration = tau-tau_backbone
assert list(muon_frustration) == [1,-1,-22,35,9,-85,-53,116]
assert list(tau_frustration) == [37,53,3,-49,89,-103,-116,86]
assert sum(muon_frustration) == sum(tau_frustration) == 0
electron_trace = (BrandtModule(197).hecke_matrix(2)**2).trace()
assert electron_trace == 53
assert muon_frustration[6] == -electron_trace
assert tau_frustration[1] == electron_trace
assert muon[7] == -tau_frustration[6] == 116
vacuum = BrandtModule(167).hecke_matrix(2)
tau_dimension = BrandtModule(349).dimension()
primary_values = {
    "muon_digits": [QQ(9),vacuum.trace()*tau_dimension],
    "muon_frustration": [QQ(9),vacuum.trace()*tau_dimension],
    "tau_digits": [fibonacci(11),2*(6**2+7)],
    "tau_frustration": [fibonacci(11),2*(6**2+7)],
}

cases = [
    ("alpha_control",vector(QQ,[1,-2,16,-8,-97,113,35,-26]),[(4,7)]),
    ("muon_digits",muon,[(4,7)]),
    ("tau_digits",tau,[(4,7)]),
    ("muon_frustration",muon_frustration,[(4,7),(3,6)]),
    ("tau_frustration",tau_frustration,[(4,7),(1,6)]),
]
for name,original,anchor_pairs in cases:
    corner_values = corners*original
    original_energies = {label:original*metric*original for label,metric in metrics.items()}
    case = dict(original=encode_vector(original),
                rhs=encode_vector(constraints*original),
                corners=encode_vector(corner_values),
                sum=str(sum(original)),
                integer_E8_member=bool(sum(original) % 2 == 0),
                energies={label:str(value) for label,value in original_energies.items()},
                placement_tests=[])
    report(name+" sum, norm, E8", [case["sum"],case["energies"]["euclidean"],case["integer_E8_member"]])
    for first_anchor,second_anchor in anchor_pairs:
        values = [original[first_anchor],original[second_anchor]]
        if (first_anchor,second_anchor) == (4,7) and name in primary_values:
            assert values == primary_values[name]
        systems = []
        candidates = []
        for first_slot,second_slot in permutations(range(8),2):
            matrix_constraints = matrix(list(corners)+[identity[first_slot],identity[second_slot]])
            target = vector(QQ,list(corner_values)+values)
            row = dict(slots=[first_slot+1,second_slot+1])
            if matrix_constraints.rank() < 8:
                row["status"] = "inconsistent" if matrix_constraints.augment(target).rank()>matrix_constraints.rank() else "singular_consistent"
            else:
                solution = matrix_constraints.solve_right(target)
                integral = all(entry in ZZ for entry in solution)
                row.update(status="integer" if integral else "noninteger", digits=encode_vector(solution))
                if integral:
                    candidates.append((row["slots"],solution))
            systems.append(row)
        ranking_results = {}
        for label,metric in metrics.items():
            ranked = sorted([(solution*metric*solution,slots,solution) for slots,solution in candidates],
                            key=lambda row:row[0])
            smallest = ranked[0][0]
            minimizers = [(slots,solution) for energy,slots,solution in ranked if energy == smallest]
            ranking_results[label] = dict(
                original_energy=str(original_energies[label]), minimum_energy=str(smallest),
                canonical_minimizes=bool(original_energies[label] == smallest),
                minimizers=[dict(slots=slots,digits=encode_vector(solution)) for slots,solution in minimizers],
                lower_candidates=sum(energy < original_energies[label] for energy,slots,solution in ranked),
            )
        counts = {status:sum(row["status"]==status for row in systems)
                  for status in ["integer","noninteger","inconsistent","singular_consistent"]}
        if (first_anchor,second_anchor) == (4,7):
            assert counts["singular_consistent"] == 0
            assert counts["integer"] == 40 and counts["inconsistent"] == 16
            assert all(result["canonical_minimizes"] and len(result["minimizers"]) == 1
                       and result["minimizers"][0]["slots"] == [5,8]
                       for result in ranking_results.values())
        for result in ranking_results.values():
            result["canonical_minimizes_all_placements"] = (
                False if not result["canonical_minimizes"] else
                None if counts["singular_consistent"] else True)
        anchor_witnesses = {}
        for label,metric in metrics.items():
            options = []
            for first_step,second_step in product(range(-2,3),repeat=2):
                candidate = original+first_step*directions[0]+second_step*directions[1]
                if ([candidate[first_anchor],candidate[second_anchor]] == values
                        and all(-120 <= entry < 120 for entry in candidate)):
                    energy = candidate*metric*candidate
                    if energy < original_energies[label]:
                        options.append((energy,first_step,second_step,candidate))
            if options:
                witness = min(options,key=lambda row:row[0])
                assert corners*witness[3] == corner_values
                anchor_witnesses[label] = dict(energy=str(witness[0]),
                    parameters=[witness[1],witness[2]],digits=encode_vector(witness[3]))
                ranking_results[label]["canonical_minimizes_all_placements"] = False
        trial = dict(
            source_slots=[first_anchor+1,second_anchor+1], assigned_values=encode_vector(values),
            counts=counts, rankings=ranking_results, systems=systems,
            balanced_anchor_preserving_counterexamples=anchor_witnesses,
            scope="Corner values and anchor values are granted from the known array. Rankings compare full-rank integer solutions; any singular consistent families are explicitly counted, not silently discarded. A lower-energy full-rank witness already disproves global minimality.",
        )
        case["placement_tests"].append(trial)
        report(name+" anchors "+str(trial["source_slots"])+" counts",counts)
        report(name+" full-rank minima", {label:(row["canonical_minimizes"],row["minimum_energy"],row["minimizers"][0]["slots"])
                                for label,row in ranking_results.items()})
        if name == "alpha_control":
            assert all(row["canonical_minimizes"] for row in ranking_results.values())
    witnesses = {}
    for label,metric in metrics.items():
        options = []
        for first_step,second_step in product(range(-2,3),repeat=2):
            if first_step == second_step == 0:
                continue
            candidate = original+first_step*directions[0]+second_step*directions[1]
            if all(-120 <= entry < 120 for entry in candidate):
                energy = candidate*metric*candidate
                if energy < original_energies[label]:
                    options.append((energy,first_step,second_step,candidate))
        if options:
            best = min(options,key=lambda row:row[0])
            assert corners*best[3] == corner_values
            witnesses[label] = dict(energy=str(best[0]),parameters=[best[1],best[2]],digits=encode_vector(best[3]))
    case["corner_only_local_counterexamples"] = witnesses
    assert len(witnesses) == len(metrics)
    receipt[name] = case

receipt["status"] = "All assertions passed. Exact finite tests; inherited inputs explicit; no experimental target or mass fit used in ranking."
report("All assertions","PASS")
(output/"179_lepton_digit_selection_transfer.json").write_text(json.dumps(receipt,indent=2)+"\n")
(output/"179_lepton_digit_selection_transfer.txt").write_text("\n".join(lines)+"\n")
