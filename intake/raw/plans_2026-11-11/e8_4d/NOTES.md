# E8 → 4D, set against the Yang–Mills submission's lattice

Tom 2026-11-11: "yeah but we take that to 4d with e8", "E8 → 4D next".

## What "E8 → 4D" is on our side

- **The thesis's step** is the Elser–Sloane projection `E8 → H4 ⊕ φH4`: the 240 roots of `E8` go to the 120 + 120
  vertices of two 600-cells in `ℝ⁴` (`thesis_other/07_mass_spectrum/sage/68_elser_sloane_mass_gap.sage`,
  `experiments/sage/ch13_engagements/129_elser_sloane_positivity_descent.sage`). Receipt 243
  (`experiments/sage/ch04_substrate/243_os2_isotropy_bound.sage`) places it in the thesis's YM closure chain at OS-2
  (Euclidean invariance): `E8` is a spherical 7-design (Bannai–Sloane 1981), first anisotropy at degree 8. All Sage,
  not Lean.
- **In our Lean** (sealed, `Vendor/`): the D-ladder (`DLadder.lean`: `Θ_{E8} = E₄`, `Z_{E8} = 240·2^{−s} ζ(s) ζ(s−3)`;
  `DLadderFour.lean`: Jacobi's four-square theorem from scratch through the Hurwitz order, `Z_{ℤ⁴} ∝ (1 − 4^{1−s}) ζ(s) ζ(s−1)`;
  `DLadderLow.lean`), the E8 Hodge model (`E8Hodge.lean`), E8's Coxeter arithmetic (`E8Arithmetic.lean`).
- **The Brandt side is four-dimensional by construction**: each Brandt vertex is a rank-4 lattice (an ideal class of
  a maximal order of the definite quaternion algebra, inside `ℍ ≅ ℝ⁴`), and the Hecke operator `T_ℓ` counts its
  norm-`ℓ` vectors. At level 2 the order is the Hurwitz order, `ℤ⁴ ∪ (ℤ⁴ + (½, ½, ½, ½))`, which contains the
  submission's `ℤ⁴` with index 2.

## What the file proves

`FourD.lean` (imports the sealed `Vendor.Nov02.DLadderFour`; `FourD.out`: no errors, no warnings, 10 axiom lines
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.FourD`.

| statement | what it says |
|---|---|
| `hurwitz_shell_odd` | for odd `n ≥ 1`, `#{Hurwitz quaternions of norm n} = 24 · σ₁(n)`, `24 = #{norm 1}`: the photon law `T n · photon = σ₁(n) · photon` (`RH.BrandtTower.photon_eigen`) as a count of four-dimensional lattice vectors |
| `hurwitz_shell_prime` | for an odd prime `ℓ`, `24 (ℓ + 1)`: the `ℓ + 1` neighbours, each with its 24 units |
| `cubic_moment_two`, `cubic_moment_four`, **`cubic_not_isotropic_four`** | the submission's nearest-neighbour star `±eᵢ` (8 vectors): `m₂ = 2|x|²` is isotropic, `m₄ = 2 Σ xᵢ⁴` is not |
| `hurwitzStar_unit`, `hurwitz_moment_two`, **`hurwitz_moment_four`**, **`hurwitz_not_isotropic_six`** | the 24-vector star `±eᵢ`, `(±½, ±½, ±½, ±½)` (unit vectors, the 24-cell): `m₂ = 6|x|²`, `m₄ = 3|x|⁴` isotropic; degree 6 not |
| `moments_odd_zero` | odd moments vanish |

## Against the submission

- **Euclidean invariance.** The submission's lattice is `ℤ⁴`; its symmetries are the signed permutations of the axes
  (`YM/Next/ROTATIONS`, whose constants "use no rotations beyond coordinate RP and the old discrete symmetries"), and
  Euclidean invariance of the limit takes the stress-tensor Ward identities and a multi-plane reflection-positivity
  argument (assessment §6.3). Its star breaks rotations at degree 4 (`cubic_not_isotropic_four`). The Hurwitz star does
  not break them until degree 6 (`hurwitz_moment_four`, `hurwitz_not_isotropic_six`); `E8` (7-design) and the
  600-cell (spherical 11-design) go further (cited, not in Lean). The Hurwitz lattice is a lattice (translations,
  coordinate reflections, `b · Hurwitz ⊂ Hurwitz` for odd `b`), so the submission's torus, reflection-plane and blocking
  structure is not excluded on it; the Elser–Sloane image is a quasicrystal, with no translation group. A gauge theory
  on the Hurwitz lattice is not built.
- **The gap.** The photon is the norm-shell count of the 4D lattice (`hurwitz_shell_odd`). The gap
  `(√ℓ − 1)²` (`RH.YMDictionary.finite_massGap`) lives on the Brandt class set, the finite graph whose vertices are the
  4D lattices of level `p`; at level 2 there is one class and no cusp space, so no gap; the gap needs a level with cusp
  forms. Neither file relates the Brandt gap to the transfer matrix of a 4D gauge theory.

## Not done

E8's 7-design property and the Elser–Sloane projection are not in Lean (240-term sums in eight variables; `√5`). No
gauge theory on the Hurwitz lattice; no link from the Brandt gap to a spacetime transfer matrix. Not frozen; filed in
`dag/backlog.tsv`.
