# octavian_lift: the Čerednik–Drinfeld modification at `2` lifted to the octavians (2026-12-16)

Tom: "can lift to the octiavians", "I think its going to be new math I thought I proved some of it already", "Yes, build
it"; for the restriction to a Hurwitz line, "Yes, prove it".

**Lean:** namespace `RH.OctavianLift`, 55 theorems, standard axioms (`Axioms.lean`, `axioms.out`):
- `Vendor/Whole/Dec16/OctavianLift/OctavianLift.lean`, 26 theorems: the lift;
- `Vendor/Whole/Dec16/OctavianLift/HurwitzLine.lean`, 29 theorems: the restriction to a Hurwitz line.

**What it builds on.** Tom's octavians are in the tree as `Vendor/Nov01/Octavians.lean` (pipeline unit 40, from
`plans_2026-11-01/connect_groups/Octavians.lean`) with `Definitions/Def_RH_Lattice_Octavians.lean`. They provide:
- the octonion product of the thesis (`Oct.mul`) and the 8-square identity;
- the 240 unit octavians in doubled coordinates;
- the `E₈` simple roots `simpleRoots` with Gram matrix `2·C(E₈)`;
- coordinates in the simple roots (`coords`, `fromCoords`);
- `ofQuat_mul` (Hamilton's product on a quaternion line);
- `lattice_ring`.

## What is proved

| theorem | statement |
|---|---|
| `gMul_toVec`, `gMat_transpose_mul`, `det_gMat_sq`, `abs_det_gMat` | left multiplication by `1 + i` on doubled coordinates is the integer matrix `gMat`, with `gMatᵀ gMat = 2`, so `\|det gMat\| = 2⁴ = 16` |
| `rootMat_mul_transpose`, `cartan_mul_inv`, `det_rootMat_ne_zero` | the simple roots have Gram matrix `2·C(E₈)`, and `C(E₈)` is invertible over `ℤ`, so they are independent |
| `gMul_simpleRoots` | `(1 + i)·bᵢ` has integral coordinates in the simple roots (kernel check), so `1 + i` maps the octavian lattice into itself |
| `octBasis`, `imgBasis`, `octLat`, `imgLat`, `imgLat_le` | the octavian lattice `L` in `ℝ⁸` (true coordinates) and `L' = (1 + i)L ⊆ L` |
| `covolume_imgLat`, `relIndex_imgLat` | `covol L' = 16·covol L`, so `[L : L'] = 16 = 2⁴` |
| **`octInfMod`**, `octInfMod_down_up`, **`octInfMod_balancedInf`**, `octInfMod_not_balanced` | the modification with leg `2`, `down = 2⁴`, `up = 1` and scale `1/2`. It is balanced with `∞` as a leg (`covol(√(1/2)·L') = 2⁻⁴·16·covol L`) and not at the finite leg |
| `gMul_ofQuat` | on the quaternion line of `ofQuat`, `gMul` is Hamilton's left multiplication by `1 + i` |
| **`oct_lift_two`** | the octavian modification and the Hurwitz order's Čerednik–Drinfeld modification at `2` (`cd_inf_two`) have the same leg `2` and the same scale `1/2`, with `down = 2⁴` in rank `8` and `2²` in rank `4` |

**The pattern.** For a similarity of factor `N` in rank `n`, `down = N^{n/2}` and the balancing scale is `1/N`, the same
in every rank of the Cayley–Dickson ladder. This module proves rank `8` at `N = 2`; `cd_inf_two` is rank `4`.

## The restriction to a Hurwitz line (`HurwitzLine.lean`)

The line is `{x₁, x₆, x₇}`, the one Fano line through `x₁ = i` with 24 unit octavians (`Omega_quaternion_lines`; the
other two 24-unit lines, `{x₂, x₅, x₇}` and `{x₃, x₄, x₇}`, do not contain `i`, and `1 + i` does not preserve them:
`e₁e₂ = e₃` and `e₁e₃ = −e₂` in `Oct.mul`).

| theorem | statement |
|---|---|
| `ofQuatH_mul`, `ofQuatH_oneI` | `1, i, j, k ↦ 1, e₁, e₇, e₆` is multiplicative over any commutative ring (the line is a quaternion subalgebra), and sends `1 + i` to `g` |
| `fromCoords_hqCoords` | every Hurwitz quaternion, in doubled coordinates `(2c₀ + c₃, 2c₁ + c₃, 2c₂ + c₃, c₃)` on the line, is an octavian (explicit simple-root coordinates) |
| `mod_two_line` | over the 256 residues mod `2` (kernel check): an octavian lattice vector that vanishes off the line is `0000` or `1111` on it. The octavian lattice mod `2` is the extended Hamming code, and `{0, 1, 6, 7}` is one of its words |
| `hq_of_fromCoords` | so an octavian vanishing off the line is a Hurwitz quaternion on it |
| `lineHom`, `sum_sq_lineHom`, `lineHom_injective` | the line in `ℝ⁸`, an isometry onto its image |
| **`line_mem_octLat_iff`** | `lineHom y ∈ octLat ↔ y ∈ hurLat`: the octavian lattice meets the line in the Hurwitz order |
| **`line_mem_imgLat_iff`** | `lineHom y ∈ imgLat ↔ y ∈ hurLat'`: `(1 + i)·(octavians)` meets the line in `(1 + i)·(Hurwitz order)`. The proof uses that `g` maps the complement `{x₂, …, x₅}` to itself injectively, so an image point on the line comes from a point on the line |
| `hurMod`, `isCdInf_hurMod` | the Hurwitz order's Čerednik–Drinfeld modification by `1 + i` (`cdInfMod`): `IsCdInf vHurwitz (1 + i) 2` |
| **`octInfMod_restrict`** | `hurMod.L.map lineHom = octInfMod.L ⊓ range lineHom` and the same for `L'` |
| `span_gamma_eq`, `hurMod_eq_of_gamma` | for every `γ` of the form `gamma_two` gives (`γO` = the elements of `O` of even norm), `realEmb(γO) = realEmb((1 + i)O)`: `(1 + i)O ⊆ γO` and both have index `4` in `O`. So every `E` with `IsCdInf vHurwitz γ 2 E` has `hurMod`'s `L` and `L'` |
| **`oct_restrict_two`** | packaged: the line is an isometric quaternion subalgebra through `1 + i`, and there are `γ` (from `gamma_two`, `nrd γ = 2`) and `E` with `IsCdInf vHurwitz γ 2 E` whose `L` and `L'` are `octInfMod`'s cut by the line. Same leg `{2}`, same scale `1/2`; `E.down = 2²`, `octInfMod.down = 2⁴` |

**What the restriction says.** `octInfMod` (rank `8`, index `2⁴`) cut by the Hurwitz line is `cd_inf_two`'s modification
(rank `4`, index `2²`) on the nose: the same lattices `L ⊇ L'`, not only the same leg and scale.

## Honest limits

- **The restriction is on one line.** It is proved on `{x₁, x₆, x₇}` (`octInfMod_restrict`, `oct_restrict_two`). The
  `ofQuat` line `{x₁, x₂, x₃}` of `gMul_ofQuat` carries 8 unit octavians (the Lipschitz units), so there the restriction
  is the Lipschitz order, not the Hurwitz one. The other two 24-unit lines do not contain `i`, and `1 + i` does not
  preserve them, so `octInfMod` does not restrict to them.
- **Different from the record's `E₈` step.**
  - `e8InfMod p` (`CdShtuka`) is Kneser's `p`-neighbour: `down = up = p`, scale `1`, balanced at the finite leg too.
  - `octInfMod` is of Čerednik–Drinfeld type: `down = 2⁴`, `up = 1`, scale `1/2`, balanced only with `∞`.
- **No octonionic Frobenius.** Nothing here says that Frobenius acts on `E₈` neighbours as the class shift by `1 + i`. A
  Čerednik–Drinfeld theorem for octonions has no classical counterpart: it needs associativity and a Shimura curve.

**On novelty.**
- The facts used are classical: the octavians are `E₈`, the norm is multiplicative, and left multiplication by `1 + i` is a
  similarity.
- New as a statement in the record's framework: the octavian lattice carries an absolute-shtuka modification with `∞` as a
  leg, extending the `q' = 2` Čerednik–Drinfeld one with the same scale.
- An octonionic Frobenius statement would be new mathematics. It is not attempted here.
