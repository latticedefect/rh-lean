# The icosian strand in thesis_final: inventory by mechanism (2026-10-24)

Reader: an Opus agent, read-only, over `thesis_final/`; every result below comes from saved `_out` files, nothing was
run. 136 files mention "icosian"; besides the Turok notebooks and the Sep bridges the strand lives in
`16_riemann_hypothesis/sage/45_*, 47_*, 125_*`, `04_substrate/sage/65_*, 214, 215`, `04_substrate/E8_H4_INVOLUTION_MIRROR_2026-09-19.md`
and about 23 passages of `04_substrate/chapter.md`.

Two warnings: `Refs/notes/cycle_clock_theory.md` is not Tom's (a PDF-to-markdown copy of Klee Irwin / QGR's *Cycle
Clock Theory*, May 2026; its 95 hits are QGR's exposition of Moody–Weiss and Weiss). Several files carry superseded
wording (errata at the end).

## 1. The object

`H = (−1,−1)_F`, `F = ℚ(√5)`, `τ = φ`, `σ = (1−√5)/2`. The icosian ring `𝕀` is the ℤ-span of the 120 unit icosians
(8 of the form (±1,0,0,0), 16 of the form ½(±1,±1,±1,±1), 96 of the form ½(0,±1,±σ,±τ) even permutations): a free
ℤ-module of rank 8, a free `ℤ[τ]`-module of rank 4, the maximal order of `H`, class number one (CCT §5.4.1, citing
[89, 61]). Reduced norm `nr(x) = Σ xᵢ² ∈ ℤ[τ]`, totally positive. The 120 units form `2I` (binary icosahedral), the
600-cell, the `H₄` root system: receipt 90 checks closure and the orders `{1: 2, 2: 30, 3: 40, 5: 48}` in `𝕀^×/{±1}`;
receipt 47 checks the count, the norms and closure.

**E₈ arises with a twisted form.** FKN (5.68)/(5.69): `(a,b)_τ := x` where `a b̄ + b ā = x + τy`. Receipt 84
(`notes/Turok Correspondance/notebooks/84_seam_numerics.sage`; copy in `11_qm_brandt_arithmetic/sage/`) gets the E₈
Cartan matrix from the eight FKN simple roots; reflections give 240 roots with `(a,a)_τ = 2`, norms
`{1: 120, τ²: 120}`. `experiments/sage/icosian_cm_chemical_bridge.sage`: Gram even, positive, det 1; the ℤ-span is
closed under multiplication and contains 1 and τ. So **E₈ is 𝕀 itself**, roots = units ∪ (norm-τ² shell). The
Moody–Weiss/CCT form is `Tr_{K/ℚ}(δ⁻¹ tr(x ȳ))`, `δ = 2 + τ`. The untwisted form (receipt 47,
`16_riemann_hypothesis/sage/47_icosian_ring_e8_golden_fold_sym2.sage`) gives Gram det 625 and does **not** produce
E₈; it cites Conway–Sloane. Script 125's P-125e (a scan of twists `φ^k/√5`) is registered in `proof.md` ≈ l.5610 with
**no saved output and no LANDED entry**; `RH_PROOF_PATH_2026-09-11.md` ≈ l.3088 flags its Brandt-theta part as a false
supplier (one fixed right order).

**φ and the golden pair at 167.** `x² + x − 1 | charpoly B₂(167)` (receipts 76, 45, 47, exact); roots
`a₂ ∈ {1/φ, −φ}`, the conjugate units of norm −1 in `ℤ[φ]`. Ch7 (`07_mass_spectrum/chapter.md` l.1156–1180, "The golden
closure IS the icosian fundamental unit"): [theorem] for icosian ≅ E₈ and the unit/Galois facts (cited),
[identification] for "one ring for leptons, quarks, CPT"; it states correctly "ℤ[φ] itself is not the E₈ lattice". Ch11
l.677–685, 1964: same, σ read as C-conjugation [identification]. `07_mass_spectrum/sage/76_golden_structure_icosian_unit.sage`
builds no quaternion: it checks the divisibility, the unit norms, the R↔B block Gram charpoly `x(x−2)(x²−3x+1)`,
`σ(1/φ) = −φ`; all pass; its closing print "the icosian ring Z[phi] = E8" conflates the order with its scalar ring.

## 2. Base change to 167 (receipt 136)

`notes/Turok Correspondance/notebooks/136_icosian_basechange_167.sage`, output `_out/136_icosian_basechange_167.txt`
(`CHECKS PASSED: 81 / 81`). `B_ℚ = (−1,−167)_ℚ`, ramified at [167], definite; 167 inert in F ((5/167) = −1);
`B_F` ramified at ([], [both real places]); `B_F.is_isomorphic(H_F)` True. **Claimed identity:
`B_{167,∞} ⊗_ℚ ℚ(√5) ≅ (−1,−1)_{ℚ(√5)}`, theorem-grade** (the local invariant doubles to 0 at the inert prime, Voight
Prop. 13.4.4); see `notes/hartnoll_turok_packing_bridge_2026-09-06.md` §3.1, `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md` §3.
Orders: the rational maximal order (basis {(1+j)/2, (i+k)/2, j, k}) scalar-extended has trace-Gram det `−167²`, reduced
discriminant (167); the icosian basis has det `−φ²`, reduced discriminant (1); forced index ideal (167), norm 27889. The
note says: "An explicit containment/conjugacy to the selected icosian order is not supplied"; calling it an Eichler order
of level (167) is **open**. Local Hecke prediction at 2 (inert, N(2) = 4, valency 5 against the rational 3):
`A_(2) = a₂² − 4 ≡ −a − 3`, satisfying `y² + 5y + 5 = 0`; `A_(2)/2 = 2cos 2θ` if `a/√2 = 2cos θ` (angle doubling);
`minpoly(α) = X⁴ + X³ + 3X² + 2X + 4`, `ℚ(α) = ℚ(α²)`. Theorem-grade formula, computation-grade receipt; stated caveat:
"An individual quaternion's reduced trace is not automatically an eigenvalue of the latter Hecke operator." **No Hecke or
Brandt matrix over F is computed.**

## 3. Golden Frobenius (87), quantum rung H5 (90), seam numerics (84)

Receipt 87: `t = −1`, `X² + X + 2`, discriminant −7, roots of norm 2 in `ℤ[(1+√−7)/2]`; `B_2(167)[12,12] = 2` with
vertex 12 = j ≡ 132: "the golden sector's Frobenius lives in the endomorphism ring of the third shed cell, b = 7 = |Δ_Hash|"
[T; I for the reading, fix-flags item 50]; uses no icosians. Part (b): FKN footnote 16 ("fixed set of * on the 120 units
is {1}") **not reproduced**: 6 of 120 fixed; "used nowhere".
Receipt 90: FKN §5.8 `W⁺(A₄⁺⁺) = PSL₂^{(0)}(𝕀)`, six walls in H⁵; 20 units with `z* = z̄` (A₄ roots); the (5.62) simple
roots give the A₄ Cartan matrix; `θ = (1 − τj − σk)/2` has N = 1; 167, 23, 107, 263 inert in ℚ(√5), ℚ(ζ₃), ℚ(i), ℚ(ζ₅).
Printed: "HYPOTHESIS (Deuring-type, unproved here)"; "The WDW quantisation on H⁵/PSL₂^{(0)}(𝕀) — odd Maass forms,
L-functions, primon gas — is undone."
Receipt 84 part 1: Kesten–McKay KS distance against the cuspidal spectrum of `B₂(N)`: 0.0420 → 0.0118 for N = 1009..8011;
HY eq. 91 matches to 1e−9 as an integral, 2e−4 on the graph at 8011. On `*`: the wording "N = τ² shell to N = σ², outside
the lattice" was corrected (`*` preserves the additive E₈ lattice, 120 images of norm 2 and 120 of norm 4, not its metric;
"outside the lattice" should read "outside the 240-root set"): `E8_CM_BPS_HARTNOLL_BRIDGE` §2, `packing_cascade_bridge`
header, `lean_rh_final/RHClose/LATTICE-BILLIARD-AUDIT-2026-09-06.md`.

## 4. The CM/chemical bridge and the E₈ orbit Galois action

`experiments/sage/icosian_cm_chemical_bridge.sage`, output `_out/icosian_cm_chemical_bridge.json` (46/46, `all_pass`).
Golden icosian `α = (a + i − φj − 2k)/2`, `a = φ − 1`, E₈ coordinates (1,0,0,0,1,1,0,0): `Trd α = a`, `Nrd α = 2`,
`α² − aα + 2 = 0`, so **`Nrd(1 − uα) = 1 − au + 2u²`, the T₂ local factor of the golden pair**. 600 elements of norm 2 in
5 right-unit orbits of 120, each with 12 golden elements; 60 with (Trd, Nrd) = (a, 2), one conjugacy class; the other
three traces each 60 times; 600 matches the Moody–Weiss count. Lattice operators: `L_α C L_αᵗ = 2C`, `L_α + L_ᾱ = S`,
`L_α L_ᾱ = 2I`, `S² + S = I`, `χ_S = (x² + x − 1)⁴`, `χ_{L_α} = (x⁴ + x³ + 3x² + 2x + 4)²`, index 16, Smith form
(1,1,1,1,2,2,2,2). CM field `K = ℚ(α)`, signature (0,2), discriminant `1025 = 5²·41`, `𝒪_K = ℤ[φ, α]`. Two-place Euler
product `(1 − au + 2u²)(1 − σ(a)u + 2u²) = 1 + u + 3u² + 2u³ + 4u⁴`, phases θ/π = 0.69386, 0.42988 at 200 bits. Charge
planes: Gram of (1, α) det 7, of (1, α*) det 8; CM j-invariants reduce mod 167 to 132 and 151, supersingular; D = −20
ordinary. Status: computation-grade exact, norm identity theorem-grade; the text says it does not embed ℚ(√−7) into K;
BPS / attractor / WDW reading identification-grade; "No new Lean certificate."
`experiments/sage/ch14_number_theory/235_icosian_e8_orbit_a_galois_action.sage`: builds E₈ as `H₄ ⊕ φH₄` ("this isn't
QUITE the icosian E_8"); **no saved output; result unknown.**
Related: `04_substrate/sage/65` (iii): `M_φ = φP∥ + φ̄P⊥` rational, preserves E₈, `M² = M + I`, charpoly `(x² + x − 1)⁴`,
maps shell S₀ onto S₁ and S₁ to 120 norm-4 vectors outside the root system [theorem]. Receipt 215: the H₄-fold mirrors
act on the golden-60 classes in fivefold orbits; the fourth mirror is not a Galois or quadratic-twist exchange.

## 5. Links to ζ, L-functions, RH, Brandt, and a Brandt module over ℚ(√5)

Proved / theorem-grade: the base change identity (136); CM reductions mod 167 supersingular iff (D/167) = −1 for
D = −3, −4, −7, −8, −20. External (CCT, Moody–Weiss): **`#{x ∈ 𝕀 : nr(x) = a} = 120 Σ_{𝔟 | aR} N(𝔟)`**, a "Hecke-style
sum"; Weiss's 3D count uses h and w of F(√−b) and "defeats the standard Hecke-L-function machinery"; CCT's
`c_icos = 8/(φ² log τ)` is a numerical fit, external.
Computation: the local factor `1 − au + 2u²` realized by icosian multiplication; `600 = 5 × 120` matches `N(2) + 1 = 5`;
Brandt entries `B_n(167)_ij = r_ij(n)/(2w_j)` for 225/225 entries (`proof.md` ≈ l.2440) are rank-4 ℤ-lattices in
`B_{167,∞}`, not icosians.
Readings: `proof.md` l.1657, 1715, 1901, 1957, 2097, 2147, 2446 ("H₄ fold ×φ"; "Wick ≡ Galois √5→−√5 ≡ Connes J ≡
Atkin–Lehner W ≡ C-conjugation" [identification]; "icosian Galois = Wick = CPT, verified on orbit-a" rests on receipt
47, which verifies `a² − 2 = σ(a)` for both roots). `OPENAI_QUASI_RH_GAP` ≈ l.265 calls E₈ as icosian ring + Eisenstein
lattice "the right container" for the sextic phases; its test was **negative** (z = −1.15).
**Not constructed anywhere:** a Brandt matrix or Hecke operator for an order of level (167) in the totally definite
`(−1,−1)_{ℚ(√5)}`; any Hilbert-modular transfer. The Hartnoll note proposes `T_𝔭 ~ Γ\{g ∈ M₂(𝕀) : nrd g = 𝔭}/Γ`
("identification-grade proposal, schematic"). The Turok write-up l.1700–1704: "the object nobody has built is
`PSL₂(O₁₆₇,∞)` on `H⁵`". Weight-2 Brandt forms are explicitly not weight-0 Maaß forms (Hartnoll §5, bridge §4,
fix-flags (vi)). The Hilbert-modular-surface material (receipts 65/66, the A_f point) concerns the golden abelian
surface, not icosians.
Other: `Refs/notes/OVERLAP_with_DERIVATION_CHAIN.md`, `scripts/verify_icosian_overlap.py`, `scripts/verify_phase_and_blocking.py`
use "icosian ring" for `ℤ[τ]` and its norms `a² + ab − b²`, not the quaternion order; the OVERLAP doc's own §6.5 audit:
"1 of 18 CONFIRMED" (Moody–Weiss n = 55: `σ_I(55 + 88τ) = 144`), 12 refuted, 6 pattern-level. `notes/rh_32d.md` uses
"icosian factor" loosely. `notes/turok_concrete_example_field_norm.md`: `|Rr|²·|R̄r|² = 16` on all 240 roots, exact;
"Do not cite it as a receipt".

## 6. Lean

Only `lean/Framework/Cascade/E8H4GoldenFold.lean` (72 lines) mentions icosians: three `decide` theorems
(`e8_h4_shared_coxeter : 240/8 = 30 ∧ 120/4 = 30`, `h4_exponents_subset_e8`, `galois_swap_by_b_mod_30`), header tags the
multiplier being causal for `α⁻¹ = 144 − 7` as open. **No quaternion algebra, icosian order, E₈ isometry or base change
is formalized** anywhere, including the RH Lean trees.

## Errata still present
"Out of the lattice" wording in `notes/Turok Correspondance/4_writeup_for_turok.md` ≈ l.1697, `8_letter_before_narrative_redraft.md`,
row 129 of `7_verification_ledger.md`; receipt 76's final print "Z[phi] = E8"; OVERLAP §4.6 conflates `ℤ[τ]` with `𝕀`;
receipt 235 has no saved output; script 125's P-125e result never recorded; `notes/packing_cascade_bridge_2026-09-06.md`
carries "Status: draft … not a source for chapters or the Turok write-up".
