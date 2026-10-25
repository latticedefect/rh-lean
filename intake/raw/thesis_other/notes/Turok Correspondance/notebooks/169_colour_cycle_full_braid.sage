from sage.all import BraidGroup
import json

braid_group = BraidGroup(3)
first_generator, second_generator = braid_group.gens()
braid_turn = first_generator * second_generator
central_twist = braid_turn**3
half_twist = first_generator * second_generator * first_generator
checks = {
    "braid_relation": first_generator * second_generator * first_generator == second_generator * first_generator * second_generator,
    "central_twist_equals_half_twist_squared": central_twist == half_twist**2,
    "central_twist_nontrivial": central_twist != braid_group.one(),
    "central_twist_commutes_with_both_generators": all(central_twist * generator == generator * central_twist for generator in braid_group.gens()),
    "braid_turn_permutation_order_three": braid_turn.permutation().order() == 3,
    "central_twist_permutation_is_identity": central_twist.permutation().is_one(),
    "central_twist_exponent_sum_six": sum(1 if letter > 0 else -1 for letter in central_twist.Tietze()) == 6,
}
for name, passed in checks.items():
    if not passed:
        raise AssertionError(name)
print(json.dumps({
    "receipt": "169_colour_cycle_full_braid",
    "checks_passed": len(checks),
    "checks": {name: bool(passed) for name, passed in checks.items()},
    "central_twist": str(central_twist),
    "scope": "Exact abstract B3 checks. Nonzero exponent sum proves infinite order because exponent sum is a homomorphism to Z. No colour-singlet or physical-spin claim follows automatically.",
}, indent=2))
