"""Exact finite sanity checks for the proposed ground-state/entropy comparison.

This is not a Lean proof or a model of zeta. The potential is explicitly chosen
to make the supplied positive vector null, then both sides of the proposed
identity are evaluated with rational arithmetic. It tests the normalization
and demonstrates why a positive null vector alone is insufficient.
"""
from fractions import Fraction as F
from pathlib import Path
import json


def check(jump, pole, phi, test):
    size = len(phi)
    assert all(value > 0 for value in pole + phi)
    assert all(jump[i][j] == jump[j][i] and jump[i][j] >= 0
               for i in range(size) for j in range(size))
    total = sum(pole[i] * phi[i] for i in range(size))
    weight = [pole[i] * phi[i] / total for i in range(size)]
    potential = [-(sum(jump[i][j] * (phi[i] - phi[j])
                       for j in range(size)) + 2 * pole[i] * total) / phi[i]
                 for i in range(size)]
    apply = lambda vector: [
        sum(jump[i][j] * (vector[i] - vector[j]) for j in range(size))
        + potential[i] * vector[i]
        + 2 * pole[i] * sum(pole[j] * vector[j] for j in range(size))
        for i in range(size)]
    assert apply(phi) == [0] * size
    vector = [phi[i] * test[i] for i in range(size)]
    image = apply(vector)
    quadratic = sum(vector[i] * image[i] for i in range(size))
    dirichlet = sum(jump[i][j] * phi[i] * phi[j]
                    * (test[i] - test[j]) ** 2
                    for i in range(size) for j in range(size)) / 2
    mean = sum(weight[i] * test[i] for i in range(size))
    variance = sum(weight[i] * test[i] ** 2 for i in range(size)) - mean ** 2
    assert quadratic == dirichlet - 2 * total ** 2 * variance
    rates = [[jump[i][j] * phi[i] * phi[j] / weight[i]
              for j in range(size)] for i in range(size)]
    assert all(weight[i] * rates[i][j] == weight[j] * rates[j][i]
               for i in range(size) for j in range(size))
    return dict(S=str(total), potential=list(map(str, potential)),
                variance=str(variance), dirichlet=str(dirichlet),
                required_gap=str(2 * total ** 2), quadratic=str(quadratic),
                identity_passed=True, detailed_balance_passed=True)


cases = {}
for coupling in [F(1), F(2), F(3)]:
    cases['two_sites_c_' + str(coupling)] = check(
        [[F(0), coupling], [coupling, F(0)]],
        [F(1), F(1)], [F(1), F(1)], [F(1), F(-1)])
cases['nonconstant_positive_phi'] = check(
    [[F(0), F(2), F(1, 3)], [F(2), F(0), F(5, 2)],
     [F(1, 3), F(5, 2), F(0)]],
    [F(1), F(3, 2), F(2, 3)], [F(1, 2), F(2), F(3)],
    [F(-1), F(3, 2), F(4)])
output = {'status': 'exact finite diagnostic only; not Lean verified',
          'identity': 'Q(phi*f) = D_phi(f) - 2*S^2*Var_nu(f)',
          'scope': 'Potential is chosen to impose H phi = 0. No zeta operator or continuum transfer is established.',
          'cases': cases}
path = Path(__file__).with_suffix('.json')
path.write_text(json.dumps(output, indent=2) + '\n')
print(json.dumps(output, indent=2))
