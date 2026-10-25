from itertools import product

import sympy as sp


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    print(f"PASS: {name}")


identity = sp.eye(2)
golden = sp.Matrix([[0, -1], [-1, -1]])
rotation = sp.Matrix([[0, -1], [1, 0]])
axis_z = (2 * golden + identity) / sp.sqrt(5)
axis_x = rotation * axis_z
identity_pair = sp.eye(4)
tensor = sp.kronecker_product

local_chsh = {
    alice_zero * bob_zero + alice_zero * bob_one
    + alice_one * bob_zero - alice_one * bob_one
    for alice_zero, alice_one, bob_zero, bob_one in product([-1, 1], repeat=4)
}
check("deterministic CHSH vertices are exactly -2 and 2", local_chsh == {-2, 2})
mixture_weight = sp.symbols("mixture_weight", real=True)
mixture = mixture_weight * 2 + (1 - mixture_weight) * (-2)
check("convex mixtures fill [-2,2] rather than only the endpoints",
      mixture == 4 * mixture_weight - 2
      and mixture.subs(mixture_weight, sp.Rational(1, 2)) == 0)

check("rotation and metric-sign involution are distinct",
      rotation**2 == -identity and sp.simplify(axis_z**2) == identity)
check("golden axes are anticommuting symmetric involutions",
      axis_x.T == axis_x and axis_z.T == axis_z
      and sp.simplify(axis_x**2) == identity
      and sp.simplify(axis_x * axis_z + axis_z * axis_x) == sp.zeros(2))
casimir = tensor(axis_z, axis_z) + tensor(axis_x, axis_x) + tensor(rotation, rotation)
projector = (identity_pair + casimir) / 4
check("Casimir and negative-Casimir Hamiltonian have opposite spectra",
      casimir.eigenvals() == {3: 1, -1: 3}
      and (-casimir).eigenvals() == {-3: 1, 1: 3})
check("coevaluation is the Casimir top ray and Hamiltonian ground ray",
      projector**2 == projector and projector.rank() == 1
      and casimir * projector == 3 * projector)

vector_identity = sp.Matrix([1, 0, 0, 1])
vector_negative = -vector_identity
check("both orthogonal aligned transporters preserve orientation",
      identity.det() == (-identity).det() == 1
      and (-identity).T * (-identity) == identity)
check("the sign ambiguity leaves the Bell projector unchanged",
      vector_identity * vector_identity.T / 2 == projector
      and vector_negative * vector_negative.T / 2 == projector)
check("positive trace is an extra representative convention",
      sp.trace(identity) > 0 and sp.trace(-identity) < 0)

ones = sp.ones(3, 1)
color_walk = (ones * ones.T - sp.eye(3)) / 2
balanced = ones * ones.T / 3
check("color walk uses the all-ones matrix, not either golden operator",
      color_walk == balanced - (sp.eye(3) - balanced) / 2
      and color_walk.eigenvals() == {1: 1, -sp.Rational(1, 2): 2})

energies = [0, 1, 3, 4, 3, 1]
check("prime-to-six winding action preserves energies below 400",
      all(energies[prime * winding % 6] == energies[winding]
          for prime in sp.primerange(5, 400) for winding in range(6)))
check("winding-energy preservation fails at primes two and three",
      all(any(energies[prime * winding % 6] != energies[winding]
              for winding in range(6)) for prime in [2, 3]))
print("ALL 12 INTEGRATION CHECKS PASSED")
