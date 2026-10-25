"""Exact finite rotation count on the 12 cuboctahedral kissing directions.

No Lean build, floating-point arithmetic, or claim of physical mode blocking.
The operator space consists of ordered pairs, not 144 independent amplitudes
on the original 12 sites. Standard library only.
"""
from collections import Counter
from itertools import permutations, product
from fractions import Fraction
from pathlib import Path
import json


checks = 0


def check(statement):
    global checks
    assert statement
    checks += 1


vertices = sorted({v for s in product((-1, 1), repeat=2)
                   for v in permutations((0,) + s)})
check(len(vertices) == 12)
index = {v: i for i, v in enumerate(vertices)}
groups = {"proper_rotations": [], "including_reflections": [],
          "fixed_oriented_111": []}
for p in permutations(range(3)):
    parity = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
    for signs in product((-1, 1), repeat=3):
        action = tuple(index[tuple(signs[k] * v[p[k]] for k in range(3))]
                       for v in vertices)
        check(sorted(action) == list(range(12)))
        groups["including_reflections"].append(action)
        if parity * signs[0] * signs[1] * signs[2] == 1:
            groups["proper_rotations"].append(action)
            if signs == (1, 1, 1):
                groups["fixed_oriented_111"].append(action)

expected = {"proper_rotations": (24, 7, 6),
            "including_reflections": (48, 5, 5),
            "fixed_oriented_111": (3, 48, 26)}
result = {"vertices": vertices, "groups": {}}
for name, group in groups.items():
    group_set = set(group)
    check(len(group_set) == len(group))
    for g in group:
        for h in group:
            check(tuple(g[h[i]] for i in range(12)) in group_set)
    remaining = set(product(range(12), repeat=2))
    orbits = []
    while remaining:
        i, j = min(remaining)
        orbit = {(g[i], g[j]) for g in group}
        check(orbit <= remaining)
        remaining -= orbit
        orbits.append(orbit)
    orbit_index = {pair: n for n, orbit in enumerate(orbits) for pair in orbit}
    transpose = [orbit_index[(j, i)] for orbit in orbits
                 for i, j in [min(orbit)]]
    check(all(transpose[transpose[n]] == n for n in range(len(orbits))))
    self_transpose = sum(n == t for n, t in enumerate(transpose))
    symmetric_rank = (len(orbits) + self_transpose) // 2
    skew_rank = (len(orbits) - self_transpose) // 2
    fixed = Counter(sum(i == g[i] for i in range(12)) for g in group)
    burnside = Fraction(sum(count * n * n for n, count in fixed.items()), len(group))
    check(burnside == len(orbits))
    check((len(group), len(orbits), symmetric_rank) == expected[name])
    check(sum(map(len, orbits)) == 144)
    # Exact group averaging on each matrix unit is the uniform orbit vector.
    # This proves the averaging matrix is symmetric, idempotent, and has
    # one rank-one orthogonal block per orbit, without numerical rank tests.
    for orbit in orbits:
        i, j = min(orbit)
        counts = Counter((g[i], g[j]) for g in group)
        check(set(counts) == orbit)
        check(all(Fraction(n, len(group)) == Fraction(1, len(orbit))
                  for n in counts.values()))
        check(len(orbit) * Fraction(1, len(orbit)) ** 2 == Fraction(1, len(orbit)))
    result["groups"][name] = {
        "order": len(group), "fixed_vertex_counts": dict(sorted(fixed.items())),
        "ordered_pair_orbit_sizes": sorted(map(len, orbits)),
        "invariant_operator_dimension": len(orbits),
        "complement_operator_dimension": 144 - len(orbits),
        "symmetric_real_invariant_dimension": symmetric_rank,
        "skew_real_invariant_dimension": skew_rank,
        "hermitian_real_invariant_dimension": symmetric_rank + skew_rank,
        "orbits": [sorted(orbit) for orbit in orbits],
    }

result["exact_checks_passed"] = checks
result["boundary"] = (
    "These are symmetry sectors of a 144-dimensional operator space. "
    "No physical blocking, alpha normalization, Hecke intertwiner, or RH limit is proved. "
    "The group choice and preservation of complex coherences matter."
)
out = Path(__file__).resolve().parent / "_out" / (Path(__file__).stem + ".json")
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(result, indent=2) + "\n")
for name, data in result["groups"].items():
    print(name, {k: v for k, v in data.items() if k != "orbits"})
print(f"{checks} exact checks passed; receipt: {out}")
