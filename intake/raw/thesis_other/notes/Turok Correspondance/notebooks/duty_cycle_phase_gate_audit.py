from fractions import Fraction
from pathlib import Path
import hashlib
import json
import math


checks = []


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks.append(name)


def gate_test(state_count, open_count):
    uniform = [Fraction(1) for index in range(state_count)]
    gated = [amplitude if index < open_count else Fraction(0)
             for index, amplitude in enumerate(uniform)]
    duty = Fraction(open_count, state_count)
    inclusive_probability = sum(amplitude * amplitude for amplitude in gated) / state_count
    return_amplitude = sum(gated) / state_count
    return_probability = return_amplitude * return_amplitude
    check(f"N={state_count}, m={open_count}: inclusive probability is duty",
          inclusive_probability == duty)
    check(f"N={state_count}, m={open_count}: coherent return probability is duty squared",
          return_probability == duty * duty)
    check(f"N={state_count}, m={open_count}: remaining final-state weight is D(1-D)",
          inclusive_probability - return_probability == duty * (1 - duty))
    return duty, inclusive_probability, return_amplitude, return_probability


for state_count, open_count in [(2, 1), (15, 1), (137, 2), (144, 137)]:
    gate_test(state_count, open_count)

state_count = 137
duty, inclusive, coherent_amplitude, coherent_probability = gate_test(state_count, 1)
check("one resolved open phase: squared transition amplitude is 1/N",
      inclusive == Fraction(1, state_count))
permutation = [2 * phase + (1 - flag if phase == 0 else flag)
               for phase in range(state_count) for flag in [0, 1]]
check("conditional exchange is a norm-preserving permutation",
      sorted(permutation) == list(range(2 * state_count)))
check("conditional exchange is reversible",
      all(permutation[permutation[index]] == index for index in range(2 * state_count)))
exchange_amplitude = Fraction(3, 5)
stay_amplitude = Fraction(4, 5)
check("partial exchange control preserves norm", exchange_amplitude**2 + stay_amplitude**2 == 1)
check("partial exchange probability includes the opening strength",
      exchange_amplitude**2 * inclusive == Fraction(9, 25 * state_count))
check("projector gate cannot increase probability", 0 <= coherent_probability <= inclusive <= 1)
biased_duty = Fraction(2, state_count + 1)
check("same rank-one gate with biased occupation changes duty", biased_duty != duty)
check("retaining 137 of 144 states is not one in 137",
      Fraction(137, 144) != duty)
check("prime periods are not excluded by primality", math.lcm(1, 137) == 137)
check("specified matter-clock periods give 120", math.lcm(12, 30, 24) == 120)

beta = Fraction(137)
degree = Fraction(3)
walk_survival = degree / beta
check("B/beta row sum is 3/beta, not 1/beta", walk_survival == 3 * duty)
check("normalizing B/beta cancels beta", (1 / beta) / walk_survival == Fraction(1, 3))
check("adding a cemetery state gives absorption 1-3/beta", 1 - walk_survival == Fraction(134, 137))
check("backbone count is not full precision alpha denominator",
      Fraction('137.035999084') != state_count)

result = {
    "status": "conditional_gate_model_verified",
    "checks_passed": len(checks),
    "checks": checks,
    "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "assumptions": [
        "N orthogonal phase labels, uniform normalized initial superposition",
        "unit-strength projector gate open on m labels, with reversible conditional exchange dilation",
        "inclusive probability sums orthogonal final internal states",
        "coherent return postselects the original uniform internal state",
        "N=137 is a tested hypothesis, not a derived phase-space dimension",
        "partial opening gives an additional squared exchange-amplitude factor",
        "no cell Hamiltonian, emission kinematics, energy conservation law or physical rate is derived",
    ],
    "backbone_example": {
        "duty": str(duty),
        "inclusive_probability": str(inclusive),
        "resolved_open_state_amplitude": "1/sqrt(137)",
        "coherent_return_amplitude": str(coherent_amplitude),
        "coherent_return_probability": str(coherent_probability),
        "biased_occupation_probability": str(biased_duty),
        "normalized_walk_total_survival": str(walk_survival),
    },
    "scope": "Exact rational algebra; not an operator match to the Brandt spectrum or a QED derivation.",
}
output = Path(__file__).resolve().parent / "_out" / "duty_cycle_phase_gate_audit.json"
output.parent.mkdir(exist_ok=True)
output.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
