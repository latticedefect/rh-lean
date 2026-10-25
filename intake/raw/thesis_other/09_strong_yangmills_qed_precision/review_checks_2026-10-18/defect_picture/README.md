# The electron as a defect on the 167 vacuum — first checks (2026-10-18)

Tom's picture (2026-10-18): B₂(197) is a defect living on the photonic vacuum B₂(167); as the electron cycles it touches
the vacuum, with amplitude √α per touch and probability α = 1/137 per emission or absorption (its duty cycle). The
duty-cycle reading is written in `fresh_start/35` §H.5–H.5b and in no `thesis_final` chapter. These receipts test what
the existing arithmetic says about where the two levels can touch. Nothing here edits a chapter. Tiers: [T] theorem,
[C] computation, [I] identification.

## Results

1. **Hecke orbits and root numbers** (`orbits_root_numbers.{sage,txt}`) [C].

   | level | orbit | $a_2$ | root number | $L(f,1)$ |
   |---|---|---|---|---|
   | 167 | golden pair | roots of $x^2+x-1$ | −1 | 0 (rank 2, the thesis's $A_f$) |
   | 167 | orbit-b, dim 12 | $Q_b$ | +1 | nonzero |
   | 197 | electron line = 197a1 | −2 | −1 | 0 (rank 1) |
   | 197 | quintic | $x^5-5x^3+x^2+3x-1$ | −1 | 0 |
   | 197 | degree 10 (holds λ* = −2.6291) | degree-10 factor | +1 | nonzero |

   On the cuspidal space alone the Atkin–Lehner eigenspaces at 167 have dimensions 2 and 12. On the full 15-dimensional
   Brandt module (Eisenstein included) the involution U₁₆₇ splits 13 + 2, which is Ch5 §5.5.7's N₊ = 13 — a genuine
   Atkin–Lehner count. (A first version of this README called it "not an Atkin–Lehner count"; that was wrong.) What
   `fresh_start/52` gets wrong is its split 15 = N₊ + N₋ + 1, which counts the Eisenstein vector twice. The operator of
   `fresh_start/63` has no singular point at 1/16384: its Frobenius series is entire (coefficient ratios ~ 16384/m²).
   Both checks: `may_checks.{sage,txt}`, `cross_level_deuring.{sage,txt}` [C].

1b. **Ch5 §5.5.7's cross-level Atkin–Lehner table is CM data** (`cross_level_deuring.{sage,txt}`). Tr U_p equals the number
   of F_p-rational supersingular j (Frobenius-fixed cells), which by Deuring is the class number of ℚ(√−p) for p ≡ 7 mod 8
   (167: 11, 263: 13) and half of it for p ≡ 5 mod 8 (197: 10/2 = 5, 349: 14/2 = 7); N± = (H ± Tr)/2 [T, verified exactly].
   Each level's own CM field reduced at the other levels: ℚ(√−167) is inert at 197 and 349 (the vacuum's own CM points
   land on electron and tau cells) and split at 263; ℚ(√−197) (D = −788) is **split at 167**, so the electron's own CM
   points are Heegner points on the vacuum's golden surface A_f, not cells; ℚ(√−263) is inert at 167 and 197;
   ℚ(√−349) (D = −1396) is split at 167 [C]. See item 5 for where D = −788 and −1396 sit on the golden ladder.

2. **The CM touch map** (`cm_touch.sage`, `cm_touch_X2000.{txt,json}`). For each of the 149 fundamental discriminants
   |D| ≤ 2000 inert at both 167 and 197, the reductions of the CM j-invariants give a vector e_D on each level's
   supersingular cells. Expanded exactly over ℚ in the T₂ block decomposition:
   - the golden pair (167), the electron line and the quintic (197) components are **zero for every D** [C, exact];
     this is Gross's formula, ⟨e_D, f⟩² ∝ L(f,1)L(f⊗χ_D,1), at forms with L(f,1) = 0 [T];
   - the touch map V = Σ_D e_D^(197) (e_D^(167))ᵀ has nonzero blocks only Eisenstein⊗Eisenstein (largest), Eisenstein⊗orbit-b,
     degree-10⊗Eisenstein and degree-10⊗orbit-b [C].

   Reading [I]: shared supersingular moduli couple the two levels through the photon (Eisenstein) and the root-number +1
   matter orbits. The electron line and the golden pair, whose Mordell–Weil group ℤ[φ]·P carries the thesis's lepton
   ladder (Ch7), cannot be touched at a cell; they appear only through derivatives (Heegner points, heights).

3. **The derivative channel** (`electron_heegner.sage`, `electron_heegner.{txt,json}`). At the 17 discriminants of the
   receipt-141 golden census that also satisfy the Heegner hypothesis at 197, the 197a1 Heegner indices are compared with
   the golden multiplier classes c_D. Declared null: independence. Result: no functional relation (class φ⁰ gives indices
   1, 2, 0, 3; golden torsion gives 0, 2, 2, 4; the two "2" classes give 6 and 4) [C, conditional on BSD for the twists].

4. **Framework primes in QED's C4 rationals** (`c4_rational_primes.{py,txt}`). Across the 95 distinct numerators of
   Laporta 2017 eqs (9)–(48): 167 divides one (expected 0.53), 197, 263 and 349 divide none (expected 0.45, 0.33, 0.25).
   C3's 349 in 17101 (single-prime chance 0.006) does not recur at four loops. C4's denominators carry 2, 3, 5, 7, 11 [C].

6. **α from counts** (`defect_counts.{sage,txt}`, `defect_alpha_saddle.{sage,txt}`). Four counts declared together,
   one of them (i) worked by hand first:
   - (i) the class number of the Eichler order of level 197 in the algebra ramified at {167, ∞} (vacuum cells decorated
     with a cyclic 197-subgroup) is **2740 = 2²·5·137** = [(167−1)(197+1) + 12]/12, i.e. (p−1)(q+1) + 12 = 240·137 [C];
   - (ii) the reverse, level 167 in the 197 algebra: 2744 = 2³·7³ [C];
   - (iii) Tr T₁₉₇ on B(167) = 190; the golden pair's T₁₉₇ eigenvalues are the roots of x² + 7x − 349 (norm −349, the tau
     level) [C];
   - (iv) Tr T₁₆₇ on B(197) = 234; the electron line's T₁₆₇ eigenvalue is 12 [C].
   A random integer near 2740 is divisible by 137 with probability ≈ 0.7%; over the four counts ≈ 3%. Not decisive.

   **The declared saddle fails.** On B(167;197) = 1 Eisenstein + 2×14 old + 2711 newforms of level 167·197, the saddle
   −20 + Σᵢ 1/(z − λᵢ) = 0 (T₂ spectrum, normalization fixed by 2740/20 = 137) gives **137.024102139**, against
   α⁻¹ = 137.035999084: off by −0.0119, further than the thesis's bare 167 saddle (137.031867, off by −0.0041, the gap
   closed by the vacuum digits δ). The pipeline reproduces that bare saddle to 20 digits as its control [C]. No other
   normalization or operator was tried.

7. **What α's residual needs** (`unused_mode_target.{sage,txt}`, `breathing_target.{sage,txt}`, `cascade_route.{sage,txt}`).
   The thesis's saddle (144 − 7 = 137 open modes: 15 real at B₂(167)'s eigenvalues + 122 unused at zero) gives
   137.031867; α⁻¹ = 137.035999084 needs δ = 0.0041331 more (ΔS = 3.016×10⁻⁵ in the 15-mode resolvent sum at α⁻¹).
   If the 15 breathe (Tom): a mean shift of total ≈ 0.564 in their eigenvalues, or an rms fluctuation ≈ 2.27 each [C].
   Golden cascade 23 → 67 → 107 → 167 (H = 3, 6, 10, 15): photon (+0.022382) and golden (−0.007139) sectors are identical at
   every node; only matter differs (none, −0.006715, −0.006183, +0.016623). No per-node quantity equals δ. T₁₆₇ on the
   seed B(23) has golden eigenvalues exactly 4φ^{±2} [C]. (107 is the third cascade prime; it equals the electron's
   φ-depth n_e = 107, log_φ(m_Pl/m_e) = 107.08 — it is not the electron's level, which is 197. Ch7's cascade table
   mislabelled the row "107 (electron)"; corrected 2026-10-18 at Tom's word.) How a lower-node route enters is not
   specified yet; no rule has been tested.

167's selection is already in the thesis (Ch5 §5.4's six conditions; Ch4: golden closure ∧ balanced surgery ∧ curved
phase holds at exactly {167, 383}); it is not an open item here.

## Reproduce

    . research_tools/env.sh
    cd thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture
    sage orbits_root_numbers.sage > orbits_root_numbers.txt
    sage may_checks.sage > may_checks.txt
    sage cm_touch.sage 2000 > cm_touch_X2000.txt          # also writes cm_touch_X2000.json
    sage electron_heegner.sage > electron_heegner.txt     # reads receipt 141's census output
    python c4_rational_primes.py ../../review_checks_2026-10-03/c4_c7_regulated/references/laporta2017.txt > c4_rational_primes.txt
    sage cross_level_deuring.sage > cross_level_deuring.txt
    sage defect_counts.sage > defect_counts.txt
    sage defect_alpha_saddle.sage > defect_alpha_saddle.txt
    sage lepton_cm_on_golden.sage > lepton_cm_on_golden.txt
