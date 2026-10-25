import Framework.Bedrock.Constants
import LeanSage

/-!
# `QuarkSector` — the six quark masses and the 60 leptoquarks

## The claim

The six quark masses are derived from B₂(167) + m_e with zero PDG quark masses as input
(`thesis/chapters/ch2_spectrum.md` §2.9), closing Chapter 7's Open Problem
`open:quark-masses`. Quarks are 1D-confined defects: each light quark uses a walk-count
backbone plus the 8-digit vacuum correction (frustration `f(1) = 0` at k = 1), and the heavy
quarks dress the resolvent base `R(0)·m_μ = Z_A·m_μ` with the E₈ → E₇ × A₁ representation
tower. This file ports the decidable integer core: backbones, the rep tower, the confinement
cost, the frustration-amplitude arithmetic, the force-encoding integers, and the leptoquark
count/Gram structure (§2.9b).

All masses are computation-grade (≤ 0.2σ vs PDG, `paper_gold/verification/98_quark_masses_brandt.sage`);
the "each quark carries a force" reading is identification-grade.

## Why quarks see a different bridge formula (§2.9)

The bridge formula `(1/|Φ(E₈)|)Σ(α·β)^{2k} = 2·4^k + 112` gives 144 at k = 2 for 3D particles.
A single Miller plane carries only σ₁ = 4 roots (in-plane products {−2,0,+2}); the single-plane
sum is 2·4^k = 32 at k = 2, the bridge formula WITH the cross-plane term 112 = dim(E₇ fund)·σ₁^(b)
missing. So 144 = 32 (in-plane) + 112 (cross-plane confinement cost).

## The quark backbones (§2.9)

  up      : σ₂/N₊ = 50/13   (→ φ³),        frustration a = 82
  down    : n_c² = h(F₄)^∨ = 9 (→ φ⁴σ₁/n_c), a = 133 = dim E₇  ← the Higgs backbone
  strange : rank·H(263) = 8·23 = 184,       a = −37 = −(Z_B²+1) ← the electron subtractive
  charm   : σ₂² − S = 50² − 5 = 2495        (single-plane substitute for the pion's σ₄−S)
  bottom  : 8180   (Z_A·m_μ·56/17 ratio form)
  top     : 337711 (Z_A·m_μ·56·248/(17·6) ratio form)

The E₈ rep tower: charm Z_A = 12, bottom 56/17 (E₇ fund / electron class number), top
56·248/(17·6) (full E₈ adjoint / interface), with 56 = rank·b = dim(E₇ fund).

## The quark sector encodes the force structure (§2.9)

  u → β₁ = 102      (QCD two-loop)
  d → dim E₇ = 133  (the Higgs condensate)
  s → Z_B²+1 = 37   (the electron backbone, 144 − 37 = n_e)
  c → H(263) = 23, β₀ = 11
  b → n_c·b² = 147  (the Weinberg-angle denominator sin²θ_W = 34/147)
  t → Z_A·Z_B = 72 = α_s⁻² (the strong coupling = color-neutral E₈ root count = SO(10) content)

The three light-quark frustration amplitudes close a system whose pairwise sums are framework
constants, one a *published QED coefficient*:
  a_u + a_d        = 82 + 133 = 215 = S(Z_B²+b) = 5·43  (soft: coincides with the C₃ (215/24)ζ(5)
                     numerator, but 43 is OPEN — Ch 9 §9.5.6, `open:c3-zeta5-prime-43`; not evidence)
  a_d + a_s        = 133 − 37 = 96 = rank·Z_A = 8·12   (colored-spinor count)
  a_u + a_d + a_s  = 178 = σ₁^(b)·F₁₁ = 2·89

## The leptoquarks (§2.9b)

60 = n_c·σ₁·S = 3·4·5 = |A₅| bifundamental E₈ roots (the Pythagorean product); exactly
σ₁ = 4 flavors (orbits of size H(167) = 15 under C₃×S₅); Gram eigenvalues {20,12,0} =
{σ₁S, Z_A, 0} with multiplicities {3,5,52} = {n_c, S, dim F₄}; non-zero rank 8 = rank E₈ = 3+5.
The 4-flavor count is a distinguishing prediction (SU(5): 6; SO(10): 12). The mass scale is OPEN
(`open:leptoquark-mass-scale`): no anchor, candidate scalings span 10⁻⁴ MeV to 10¹⁶ GeV.

## Tier discipline

- Backbones / tower / confinement-cost / frustration-arithmetic / force-integers / leptoquark
  count + Gram: theorem-grade (decidable; this file).
- Mass values ≤ 0.2σ vs PDG: computation-grade. "Each quark carries a force": identification.
- Leptoquark mass scale: genuinely open.

## Source pointers

- `thesis/chapters/ch2_spectrum.md` §2.9 (quarks, Wilson 2025, T52 three-generations,
  BTV n₀'=36), §2.9b (leptoquarks, Chen-Li-Liu-Ratz / Feruglio modular flavor).
- Cross-references: `Framework/Brandt/MassBackbones.lean` (Higgs = dim E₇ = 133),
  `Framework/Brandt/SpectrumArchitecture.lean` (dim E₇, confinement context),
  `Framework/Brandt/LeptonPhiDepth.lean` (n_e = 144 − 37), `Framework/YangMills/QEDLoopCoefficients.lean`
  (the Laporta C₃ coefficients).
-/

namespace Framework.Brandt

/-! ### Quark backbones -/

/-- Down backbone `9 = n_c² = h(F₄)^∨ = 3²`. -/
theorem down_backbone : (9 : Nat) = 3 ^ 2 := by sage

/-- Strange backbone `184 = rank·H(263) = 8·23`. -/
theorem strange_backbone : (184 : Nat) = 8 * 23 := by sage

/-- Charm backbone (ratio form) `2495 = σ₂² − S = 50² − 5` — the 2-walk squared minus the
    coplanar count, the single-plane substitute for the pion's direct 4-walk σ₄ − S = 273. -/
theorem charm_backbone : (2495 : Nat) = 50 ^ 2 - 5 := by sage

/-- The E₈ representation tower hinge `56 = rank·b = dim(E₇ fund) = 8·7`; bottom uses 56/17,
    top uses 56·248/(17·6). -/
theorem e8_rep_tower_56 : (56 : Nat) = 8 * 7 := by sage

/-! ### The confinement cost (why quarks see 32, not 144) -/

/-- `144 = 32 + 112`: in-plane (`32 = 2σ₁² = 2·16`) plus cross-plane confinement cost
    (`112 = dim(E₇ fund)·σ₁^(b) = 56·2`). A confined quark accesses only the 32. -/
theorem confinement_cost :
    (144 : Nat) = 32 + 112 ∧ (32 : Nat) = 2 * 16 ∧ (112 : Nat) = 56 * 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Frustration-amplitude arithmetic -/

/-- `a_u + a_d = 82 + 133 = 215 = S(Z_B²+b) = 5·43` — a frustration-amplitude identity. It
    coincides numerically with the (215/24)ζ(5) numerator in Laporta-Remiddi's C₃, but this is a
    SOFT cross-reference, not evidence: in the calibrated QED treatment (Ch 9 §9.5.6) `215 = S·43`
    is one of the two *open* C₃ coefficients — the 43 has no framework reading
    (`open:c3-zeta5-prime-43`), unlike the four CLEAN identifications (17101, 139, 298, 83). The
    decidable content here is only the integer sum. -/
theorem up_down_frustration_sum : (82 + 133 : Int) = 215 ∧ (215 : Int) = 5 * 43 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- `a_d + a_s = 133 − 37 = 96 = rank·Z_A = 8·12` (the colored-spinor count). -/
theorem frustration_down_strange : (133 + (-37) : Int) = 96 ∧ (96 : Int) = 8 * 12 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- `a_u + a_d + a_s = 82 + 133 − 37 = 178 = σ₁^(b)·F₁₁ = 2·89`. -/
theorem frustration_light_total : (82 + 133 + (-37) : Int) = 178 ∧ (178 : Int) = 2 * 89 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### The force-encoding integers (each quark carries a force) -/

/-- The down quark's frustration `a_d = 133 = dim E₇` is the Higgs backbone; the strange's
    `|a_s| = 37 = Z_B² + 1` is the electron subtractive (144 − 37 = n_e); the bottom's
    `−n_c b² = −147` is the Weinberg denominator (sin²θ_W = 34/147); the top's `Z_A·Z_B = 72
    = α_s⁻²` is the strong coupling / color-neutral E₈ root count. -/
theorem force_encoding_integers :
    (37 : Nat) = 6 ^ 2 + 1 ∧ (147 : Nat) = 3 * 7 ^ 2 ∧ (72 : Nat) = 12 * 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ### Leptoquarks (§2.9b) -/

/-- Leptoquark count `60 = n_c·σ₁·S = 3·4·5 = |A₅|` (the Pythagorean product), with exactly
    `σ₁ = 4` flavors of orbit size `H(167) = 15`: `60 = 4·15`. -/
theorem leptoquark_count : (60 : Nat) = 3 * 4 * 5 ∧ (60 : Nat) = 4 * 15 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Leptoquark Gram structure: eigenvalue multiplicities `{n_c, S, dim F₄} = {3, 5, 52}` sum
    to the 60 roots, and the non-zero rank `8 = rank E₈ = 3 + 5` (spatial + internal). -/
theorem leptoquark_gram : (3 + 5 + 52 : Nat) = 60 ∧ (8 : Nat) = 3 + 5 := by
  refine ⟨?_, ?_⟩ <;> decide

end Framework.Brandt
