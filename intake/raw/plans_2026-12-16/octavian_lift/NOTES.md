# octavian_lift: the Čerednik–Drinfeld modification at `2` lifted to the octavians (2026-12-16)

Tom: "can lift to the octiavians", "I think its going to be new math I thought I proved some of it already", "Yes, build
it".

**Lean:** `Vendor/Whole/Dec16/OctavianLift/OctavianLift.lean`, namespace `RH.OctavianLift`, 26 theorems, standard axioms
(`Axioms.lean`, `axioms.out`).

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

## Honest limits

- **Restriction is algebraic, not yet lattice-level.** `gMul_ofQuat` restricts the multiplication to the `ofQuat` line,
  which carries 8 unit octavians: the Lipschitz units, not the Hurwitz ones. The Hurwitz order sits on the three lines
  with 24 units (`Omega_quaternion_lines`). Not proved: that the octavian lattice meets one of those lines in the Hurwitz
  order, with `octInfMod` restricting there to `cd_inf_two`'s modification.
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
