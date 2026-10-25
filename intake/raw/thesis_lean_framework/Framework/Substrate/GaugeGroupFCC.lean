import Framework.Bedrock.Constants
import LeanSage

/-!
# `GaugeGroupFCC` — the Standard Model gauge group from `Z_A = 8 + 3 + 1`

## The claim

The FCC kissing number `Z_A = 12` decomposes, under the `C₃` rotation that stabilises
the `[111]` body diagonal (the framework's time axis), into three irreducible blocks

  `Z_A = 12 = 8 + 3 + 1 = rank(E₈) + n_c + 1`,

read as the three Standard Model gauge factors: the 8 non-`C₃`-invariant face-diagonal
neighbour vectors → `SU(3)_C` (with `n_c² − 1 = 8` gluons), the 3 in-plane vectors →
`SU(2)_L`, and the `[111]`-projected singlet → `U(1)_Y`. This is the **lattice-side**
derivation of the gauge group, complementary to the octonion-stabiliser derivation
`SU(3)_C = Stab_{G₂}(e_[111])` (`G2AsOctonionAutomorphism.lean`); the two coincide
because the `C₃` that splits the twelve neighbours is the same `C₃` whose generator
fixes `e_[111]` in `G₂`.

This file certifies the integer arithmetic of the FCC gauge route, the Gell-Mann
generator count, the `SU(3)` Casimirs and the universal `2/3` projection, the QCD
one-loop flavour endpoints, `Z₃` triality (confinement), the `112` root-pair
confinement cost, and the `O_h` point-group order behind strong-`CP = 0`. The physics
(which block is which gauge factor, why colour confines, why `θ_QCD = 0`) is
identification-grade; the arithmetic below is theorem-grade decidable `Nat` fact.

## Why this matters for the framework

Chapter 8's existing development (octonion stabiliser, `E₈ = F₄ × G₂`, the colour root
decomposition `240 = 72 + 6 + 162`) reaches the gauge group from the algebra side. The
FCC route here reaches the SAME group from the lattice side, and the two are one
argument seen twice. The load-bearing bridges:

  - `n_c² − 1 = 8 = rank(E₈)` — the gluon count IS the `E₈` rank, the same 8 the
    octonion route gives as `dim Stab_{G₂}(e) = 8`;
  - the confinement cost `144 − 32 = 112 = 56 · 2 = dim(E₇ fund) · σ₁⁽ᵇ⁾` — the
    cross-plane part of the root-pair fourth moment `(1/N)Σ(α·β)⁴ = 144 = N_B₆`
    (bridge formula, Chapter 6 §6.2), inaccessible to a single-plane-confined quark
    but accessible to a colour-neutral hadron. This is WHY quark masses use
    golden-ratio powers (2D tiling) while hadron backbones use walk counts (3D
    lattice): they probe the `32` vs the `144` sector of the same `E₈` distribution.

## Tier discipline

- `8 + 3 + 1 = 12`, `n_c² − 1 = 8`, the Gell-Mann `6 + 2 = 8`, the Casimir and `2/3`
  cross-multiplications, the `β₀` flavour endpoints, the triality residues, the `112`
  confinement-cost factorisation, the `O_h` order: **theorem-grade** (decidable `Nat`).
- "block 8 → SU(3), block 3 → SU(2)_L, singlet → U(1)_Y", "colour confines because
  only the RGB triplet aligns with `[111]`", "`θ_QCD = 0` from `O_h` inversion":
  **identification-grade** (the physical reading).

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.1 (lines 7–70): the `Z_A = 8 + 3 + 1`
  decomposition, Gell-Mann from plane intersections, Casimirs, the `2/3` projection,
  confinement as geometric frustration, the `112` cost, strong-`CP = 0`.
- `paper_gold/verification/28_gauge_group_confinement.sage` (verified: `Z_A =
  rank+n_c+1`, `n_c²−1 = 8 = rank E₈`, `[110]+[101]+[011] = (2,2,2) ∝ [111]`,
  `cos²(face,body) = 2/3`, `C₂(fund) = 4/3`, `C₂(adj) = 3`, `|O_h| = 48`, `P(3) = 0`).
- Arkani-Hamed–Huang–Huang 2017 (arXiv:1709.04891): the on-shell-consistency forcing
  of the same gauge-plus-graviton structure (prose anchor, §8.1.8 — not an integer
  identity, so not certified here).

## Cross-references

- `Framework/Substrate/G2AsOctonionAutomorphism.lean` — the octonion route
  `dim G₂ = 14`, `Stab_{G₂}(e) = SU(3)`; the dual of this file's `Z_A = 8+3+1`.
- `Framework/Brandt/E8ColorDecomposition.lean` — `240 = 72 + 6 + 162`; the twelve FCC
  neighbours sit in the colored sector, of which `Z_A = 8+3+1` is the restriction.
- `Framework/YangMills/BetaZeroFactorization.lean` — `β₀ = (11/3)·n_c = 11`; this file
  adds the flavour endpoints `β₀(n_f=3) = 9 = n_c²` and `β₀(n_f=6) = 7 = b`.
- `Framework/Cascade/DimensionalTower.lean` — `rank E₈ = 8`, `n_c = 3`.
-/

namespace Framework.Substrate

/-! ### The gauge decomposition `Z_A = 8 + 3 + 1` -/

/-- **`Z_A = 8 + 3 + 1 = rank(E₈) + n_c + 1 = 12`.** The FCC kissing number splits under
    the `C₃` stabiliser of `[111]` into the three Standard Model gauge blocks. -/
theorem gauge_decomposition : (8 : Nat) + 3 + 1 = 12 := by sage

/-- **`n_c² − 1 = 8 = rank(E₈)`.** The `SU(3)_C` gluon count is the `E₈` rank — the
    same 8 the octonion route gives as `dim Stab_{G₂}(e_[111])`. -/
theorem su3_gluon_count : (3 : Nat) ^ 2 - 1 = 8 := by sage

/-- **The eight Gell-Mann generators: `6 + 2 = 8`.** Six off-diagonal generators from
    the three color-plane intersections (`λ₁λ₂`, `λ₄λ₅`, `λ₆λ₇`) plus two diagonal
    (`λ₃`, `λ₈`) from the plane norms. -/
theorem gellmann_total_count : (6 : Nat) + 2 = 8 := by sage

/-! ### Casimirs and the universal `2/3` projection -/

/-- **`C₂(fund) = (n_c² − 1)/(2 n_c) = 8/6 = 4/3`**, as the `Nat` cross-multiplication
    `4 · 6 = 3 · 8`. -/
theorem casimir_fund_cross_mult : (4 : Nat) * 6 = 3 * 8 := by sage

/-- **`cos²([111], [110]) = 4/(2·3) = 2/3`**, the universal QCD/Koide projection, as the
    cross-multiplication `2 · 6 = 3 · 4` (i.e. `2/3 = 4/6`). -/
theorem projection_two_thirds : (2 : Nat) * 6 = 3 * 4 := by sage

/-- **`β₀(n_f = 3) = 11 − (2/3)·3 = 11 − 2 = 9 = n_c²`.** Running pure-gauge `β₀ = 11`
    down through three active flavours lands on the color square. -/
theorem betaZero_nf3 : (11 : Nat) - 2 = 3 ^ 2 := by sage

/-- **`β₀(n_f = 6) = 11 − (2/3)·6 = 11 − 4 = 7 = b`.** Running through six flavours lands
    on the Fano frustration count. -/
theorem betaZero_nf6 : (11 : Nat) - 4 = 7 := by sage

/-! ### `Z₃` triality — confinement -/

/-- **A single quark has triality `1 ≢ 0 (mod 3)`** — it cannot close into a color
    singlet, hence cannot exist free. -/
theorem single_quark_triality : ¬ ((1 : Nat) % 3 = 0) := by sage

/-- **A baryon `(1+1+1) ≡ 0 (mod 3)`** — three quarks restore integer triality, color
    singlet, observable. -/
theorem baryon_triality : ((1 : Nat) + 1 + 1) % 3 = 0 := by sage

/-- **A meson `(quark 1) + (antiquark 2) ≡ 0 (mod 3)`** — quark–antiquark restores
    integer triality. -/
theorem meson_triality : ((1 : Nat) + 2) % 3 = 0 := by sage

/-! ### The `112` root-pair confinement cost -/

/-- **The 3D root-pair fourth moment `(1/N)Σ(α·β)⁴ = 2·4² + 112 = 144 = N_B₆ = Z_A²`**
    (bridge formula, Chapter 6 §6.2). -/
theorem total_root_moment : (2 : Nat) * 4 ^ 2 + 112 = 144 := by sage

/-- **The single-color-plane in-plane moment `(1/4)Σ(α·β)⁴ = 2·4² = 32`** — only the
    `σ₁ = 4` in-plane root vectors contribute. -/
theorem in_plane_moment : (2 : Nat) * 4 ^ 2 = 32 := by sage

/-- **The cross-plane confinement cost `144 − 32 = 112`** — the root-pair energy a
    color-neutral hadron accesses but a single-plane-confined quark cannot. -/
theorem confinement_cost_cross_plane : (144 : Nat) - 32 = 112 := by sage

/-- **`112 = dim(E₇ fund) · σ₁⁽ᵇ⁾ = 56 · 2`** — the cross-plane cost as the `E₇`
    fundamental times the orbit-b Frobenius trace. -/
theorem cross_plane_as_e7 : (112 : Nat) = 56 * 2 := by sage

/-- **`dim(E₇ fund) = 56 = rank(E₈) · b = 8 · 7`** — the `E₇` fundamental as rank times
    Fano frustration. -/
theorem e7_fund_factor : (56 : Nat) = 8 * 7 := by sage

/-! ### The `O_h` point group — strong `CP = 0` -/

/-- **`|O_h| = 48 = σ₁ · Z_A = 4 · 12`.** The FCC point group order; its inversion
    `r → −r` cancels left/right paths, giving `θ_QCD = 0`. -/
theorem oh_order_as_sigma1_ZA : (48 : Nat) = 4 * 12 := by sage

/-- **`|O_h| = 48 = |2O| = |Φ(F₄)| = 2 · 24`** — also the binary octahedral group order
    and the `F₄` root count. -/
theorem oh_order_as_2O : (48 : Nat) = 2 * 24 := by sage

end Framework.Substrate
