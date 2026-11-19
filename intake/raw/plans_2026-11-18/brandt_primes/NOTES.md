# brandt_primes — the primes through the Brandt towers (2026-11-18)

Tom: "the golay kerr and the prime talking to each other the they are curves of holmony and give the zeta function",
"look at our brandt towers", "we have it in the viz" (`dag/viewer/brandt.html`), "the connections of the primes via brandt towers".

## Quick test (`scratch/brandt_curves.py`, `.out`, `.json`; LMFDB data in `lmfdb/lmfdb_2026-11-18.json`; not a receipt)

On the 58 prime levels `c<q> : BrandtCert n` of `Definitions/Def_RH_Tower_FillM8.lean` (`11 ≤ q ≤ 293`, parsed and
re-checked by `scripts/cuspview.levels`), read each level as the curve `X₀(q)` of genus `n − 1`:

- **Curves.** The cusp eigenvalues of `T₂` give the zeta of `X₀(q)` over `𝔽₂` (Eichler–Shimura),
  `Z(t) = ∏(1 − λt + 2t²)/((1 − t)(1 − 2t))`. The point counts `N₁ … N₆` come out as integers (to 3e−12) and are all `≥ 0`;
  e.g. `X₀(11)`: 5, 5, 5, 25, 25, 65; `X₀(23)`: 4, 10, 7, 18, 24, 55.
- **Ramanujan at 2 holds everywhere.** The largest `|λ|/2√2` over all levels is 0.9971, at 251. This is the record's
  `ram<q>`/`Good` certificates seen again.
- **Kerr.** By the sealed `RH.KerrModeMap.hecke_eq_cos` (`2^ρ + 2^(1−ρ) = 2√2 cos(ω(ρ) log 2)`) and `omega_real_iff`
  (`ω` real iff `Re ρ = ½`), every cusp eigenvalue is a real Kerr mode. The photon `λ = 3` (`ρ = 1`) is the one imaginary
  mode, `ω = −i/2` (`omega_photon`).
- **LMFDB.** Genus and `tr T₂` on the cusp part agree with LMFDB's `S₂(Γ₀(q))` at all 57 levels with cusp forms; level 13
  has genus 0.
- **Ogg.** The levels where the Fricke involution fixes every class are exactly the record's `monsterPrimes` among the
  levels: 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71. This confirms in all 58 data the reading of LIVE_PROOF 2026-11-07
  ("not proved here"; Ogg's theorem is the classical reason).
- **Codes.** The QR-code primes of the levels page are 7, 23 and 31 (the codes at D = 8, 24, 32). Level 7 is genus 0.
  The golden pair sits at the two others:
  - 23, the Golay prime: cusp `T₂` = `x² + x − 1`;
  - 31: `x² − x − 1`.

  Both are Ogg primes. The other `q ≡ −1 mod 8` levels in the data are 47, 71, 79, …, 167, 191, 199, …
- **Joins are `T₂` only.** `23 → 67 → …`: `23.2.a.a`, `67.2.a.c` and `199.2.a.a` share `a₂ = (−1 ± √5)/2` and Fricke −1,
  and already differ at `a₃` (traces 0, 1, 4). The same holds for 17/113, 19/37 and 31/211. This is what LIVE_PROOF
  2026-11-07 says: strong multiplicity one, and a bridge needing primes beyond 2 cannot use prime-level joins. The 167·N
  degeneracy maps avoid this.

## Quick test: the tower's trace traces out ζ(2s), and the reflection carries the rest (`scratch/trace_zeta.py`, `.out`)

Tom: "I bet it will trace out the zeta function with reflections".

Data: LMFDB `S₂(Γ₀(q))` at the prime levels q = 101, 499, 997, 1999, 4999, 9973. The traces of `a_n` for n ≤ 100 are summed
by Fricke sign; they are in `lmfdb/traces_2026-11-18.txt`.

Write `t(n) = tr T_n / g`, with g the genus. As q grows, t(n) goes to 1 at squares and 0 off them:
- the largest |t(n)| off squares falls 14.75, 2.29, 1.05, 0.64, 0.21, 0.12;
- at q = 9973, t(m²) = 1.000, 1.000, 1.000, 1.005, 1.000, 0.990, 0.976, 1.024, 0.981, 1.039.

So `Σ t(n) n^(−s)` traces out `ζ(2s) = Σ m^(−2s)`. At q = 9973, truncated at n = 100: 1.5567 against 1.5498 at s = 1, and
1.0824 against 1.0820 at s = 2.

The reflection is the Fricke involution `W_q`, which sets the root number of each curve's L-function. Off squares it splits
each trace into equal and opposite halves; at q = 9973, w = −1 | w = +1 gives:
- n = 2: 54 | −54
- n = 3: 68 | −68
- n = 5: 52 | −54
- n = 11: 156 | −158

The reflected trace `tr(W_q T_n)/g` falls slowly: its largest value for n ≤ 100 is 1.11 at 9973. Neither sector alone
traces ζ(2s) at these levels; their sum does.

Classical reading, not proved here: this is the identity term of the Eichler–Selberg trace formula, i.e. Serre's
equidistribution of Hecke eigenvalues for the p-adic Plancherel measure (the record names it as H-283 at LIVE_PROOF l.1351).

The ζ(2s) it reaches is the one in the sealed `RH.Paths.Scattering.rh_iff_zeta_two_mul`: RH iff the zeros of ζ(2s) with
0 < Re s < ½ lie on Re s = ¼. It is also the denominator of the scattering matrix `phi_eq_classical`.

What is missing for a door: these are coefficient limits at finite n. A door needs convergence in the strip, together with
something that holds at every level. The level averages `(1/g) Σ_f L(f, s)` are not zero-free, so the sealed Hurwitz doors
do not apply as they stand.

## Quick test: more pairs from the Golay prime, and Hamming (`scratch/golay_pairs.py`, `.out`; `lmfdb/golden_2026-11-18.json`)

Tom: "isn't there more pairs from the golay code", "and hamming".

**On the 58 record levels:**
- **Rules for a pair.** The five joins require each T₂ block and its Fricke sign to divide. Ignoring the sign (a map commuting
  with T₂ but not with Fricke) gives 23 pairs. Sharing at least one block gives 122 pairs.
- **The Golay prime 23.** Its one block `x² + x − 1` (Fricke-even) is at:
  - 67 and 199, Fricke-even: the joins;
  - 107, 167, 191 and 251, Fricke-odd: the reflected partners, the same eigenvalues with the opposite root number.
- **Hamming.** The QR code mod 7 at D = 8 sits over level 7. That level is not among the record's levels: `X₀(7)` has genus 0,
  so its Brandt module is the photon alone, like level 13, and it has no cusp pairs. The code's group is PSL₂(7), order 168
  (`RH.RHCurves.card_PSL2_7`, sealed). Through Riemann–Hurwitz this is the Klein curve of genus 3
  (`RH.TriangleFamily.klein_riemann_hurwitz`), whose counts the levels page shows. Hamming's partner is a curve, not a
  Brandt level. That the Hamming code's group is GL₃(𝔽₂) ≅ PSL₂(7) is classical.

**In LMFDB up to level 10000** (2-dimensional golden orbits only; levels ≤ 10000 have stored ranks):
- 23's exact block sits at 22 more prime levels with 23's reflection (Fricke −1): rank 0 at 67, 199, 1061, 1319, 2039, and
  rank 2 at 17 levels from 2293 to 9907.
- It sits at 24 levels (25 forms) with the opposite reflection, all of rank 1, from 107 to 8377.
- The reflection is the parity of the rank throughout.
- All these pairs share `a₂` only: they are pairs through the prime 2.

## The codes in the Lean, and the codes at the other golden levels (`scratch/golden_codes.py`, `.out`)

Tom: "find the codes at the other golden levels in lmfdb", "did you not see in the lean we have hamming codes and golay
please go and find in rh and ymgap".

### Already in Lean

**rh-lean:**
- **`Vendor/Whole/Nov18/TwoSheets.lean`** (sealed whole):
  - the QR code mod 23 has Golay's enumerator, and the swap maps it into itself (`golay_enumerator`, `golay_swap`);
  - the QR code mod 7, relabelled, is the cube code (`qr7_eq_cube`, `hamming_swap`);
  - the odd sheet is even iff n/8 is odd (`sheetB_even_iff_rung_negative`);
  - `golay_theta_eq_leech` and `riemannHypothesis_iff_golayLock`.
- **`Vendor/Whole/Nov18/CodeHodge.lean`** (sealed whole): RM(1, m) as the cube characters.
- **`Vendor/Whole/Nov07/MonsterFlip.lean`** (sealed whole):
  - p = 23, "the Leech prime": three supersingular j's in 𝔽₂₃ and the 2-isogeny table (`fibrePoly_phiTwo_ssJ23`),
    with the golden identity `brandt23_golden` (B² + B − 1 = 𝟙mᵀ) and `brandt23_eigen_golden`;
  - p = 167: the golden flip-odd plane (`golden_flipOdd167`);
  - the primes ≡ −1 mod 24 below 168 are 23, 47, 71, 167 (`primes_minusOne_mod24`; 167 is not a Monster prime).
- **Thesis intake** `intake/raw/thesis_rh/lean_clean/.../BS81/CodingTheory/`: Golay uniqueness, S(5, 8, 24), the Leech
  construction.

**new-physics `ym_gap`** (another repository, read only):
- `YMGap/GolayCode.lean`: [24, 12, 8].
- `GolayOctads.lean`: 759 octads.
- **`GolayQR.lean`**: the extended QR code mod 23 is the Golay code (`golay_eq_extendedQR`).
- `E8Names.lean`: Hamming [8, 4, 4] and [7, 4, 3] with the Fano plane, and 168 labellings.
- `CoarseFano.lean`: the coarse plaquette is the Fano plane and its code is Hamming.
- `Level23.lean`: ported from MonsterFlip; the golden walk contracts by (φ/3)², with a holonomy.
- `Level167Curves.lean`: the 15 supersingular curves; the flip is Frobenius.
- **`GoldenCurve.lean` / `GoldenJacobian.lean`**: the golden plane at 167 is the Frobenius of the LMFDB genus-2 curve
  27889.a.27889.1, of conductor 167².
- `ClassHolonomy.lean`: the holonomy model on the lattice classes.

### Quick test: LMFDB at the other golden levels

LMFDB's `g2c_curves` has, at most golden levels, a genus-2 curve with real multiplication and conductor p² (the Jacobian
of the golden form, as 27889.a.27889.1 is at 167): 529.a.529.1 (23), 961.a.961.1 (31), 4489.c (67), 11449.a (107),
27889.a (167), 36481.a (191), 44521.a (211), 97969.a (313), 146689.a (383), 212521.a (461), 249001.a (499),
458329.a (677). None is listed at 199 or 251.

The surface's analytic rank is 0 at 23's reflection and 2 at the reflected levels.

LMFDB has no codes. Its lattice genera stop at determinant 1000, so the rank-4 genera of determinant p² are there only
up to 31. At 23 and 31, the 2-neighbour polynomials of the even genus have as roots the products λᵢλⱼ of the Brandt
eigenvalues (class number 6):
- at 23: (x − 9)(x + 1)(x² − 3x + 1)(x² + 3x − 9);
- at 31, the same with x² − x − 1.

### Quick test: the codes at the golden levels, built as GolayQR builds Golay

- **Golay's family.** A doubly-even self-dual extended QR code, invariant under the swap x ↦ −1/x, exists at the golden
  levels p ≡ 7 mod 8: 23 [24, 12], 31 [32, 16], 167 [168, 84], 191 [192, 96], 199 [200, 100] and 383 [384, 192].
- **313** (p ≡ 1 mod 8) has [314, 157], swap-invariant but not self-dual.
- **No binary code.** The other golden levels have none: 2 is not a square mod 67, 107, 211, 251, 461, 499 or 677.
- **The odd sheet.** By TwoSheets' rule (even iff n/8 odd, i.e. p ≡ 7 mod 16), the odd sheet is even, the Leech-type swap,
  at 23, 167 and 199. It is odd at 31, 191 and 383.
- **Where the Leech-type swap sits.** 23 and 199 have 23's reflection (rank 0). 167 is reflected and is ≡ −1 mod 24 like
  23 (`primes_minusOne_mod24`).
- **Not computed.** The minimum distances at 167 and up.

### Lean: the codes at 167, 191, 199 (`GoldenCodes.lean`, namespace `RH.GoldenCodes`; Tom: "Yes, prove them")

The file has 57 theorems and imports only the sealed `Vendor.Whole.Nov18.TwoSheets`. `lake env lean` takes 8 min. Every
theorem uses `[propext, Classical.choice, Quot.sound]`; the `swap*_neg_inv` checks use `[propext]`
(`scratch/golden_codes_lean.out`).

- **The code.** Bit `x` stands for `x ∈ 𝔽_p` and bit `p` for ∞. `qrShift p k` is the nonzero squares shifted by `k`,
  with the bit at ∞ set. The code is `spanCode`: `∅`, the masks, and their symmetric differences.
- **`code167`, `code191`, `code199`** (each a `QRFacts`):
  - the span of the first (p + 1)/2 shifts is the span of all p shifts;
  - the code is doubly even, and any two of its words meet in an even number of places;
  - it contains `∅`;
  - `x ↦ −1/x` (with 0 ↔ ∞) maps the whole code into itself, not only the generators.
- **`selfDual167`, `selfDual191`, `selfDual199`** (Tom: "Yes, prove it"): a word is in the code exactly when it meets
  every word evenly. The proof (`selfDual_of_cert`) uses two complementary information sets S and T: T is the first
  (p + 1)/2 coordinates, the pivots of the elimination, and S is the rest. Every coordinate i gets a sum of generators
  that meets i's set in i alone. These are p + 1 kernel checks (`cov*`, `dual*`); they replace a dimension count.
- **How the codes are checked.** The general theorem `qr_facts` reduces each `QRFacts` to six kernel checks
  (`decide +kernel`):
  - the generators are the first shifts;
  - their weights are divisible by 4;
  - they meet pairwise evenly (`pairsEven`, later pairs only);
  - every other shift is a sum of generators;
  - every generator's swap image is a sum of generators;
  - the swap is an involution.
  `swapP p x · x ≡ −1` is also checked, so `swapP` is `−1/x`. The certificates come from Gaussian elimination in
  `scratch/gen_golden_codes.py`, which writes section 4 of the file. A wrong certificate would fail the Lean.
  `gen_golden_codes.py --test 23 OUT` writes the same file at p = 23. It runs in seconds and was used to test the general
  part.
- **The sheets** (through the sealed `sheetB_even_iff`, `rung_negative_iff` and `sheetB_rootless`):
  - `sheets167` and `sheets199`: the odd sheet is even and has no vector of norm 2, and `eisMult m` is negative on the
    whole line (m = 21, 25);
  - `sheets191`: the odd sheet is not even, and `eisMult 24` is not negative on the whole line.
- **Not proved:**
  - the number of words, 2^((p+1)/2);
  - the minimum weight, which would show `sheet0` has no roots;
  - the rest of PSL₂(p);
  - the theta series of the rank-168 and rank-200 sheet pairs.
- **Route.** None. `dag/backlog.tsv` says `no route`. A door would be what `golayShell` is at 23: the pair's theta
  series, then a lock on its L-series.

## Level 197, the electron, and its colour defect (quick tests: `scratch/colour_cells.py`, `.out`; `lmfdb/electron197_2026-11-18.json`)

Tom: "show me a 197 level as well please it shouldn't be golden but I think its the electron", "but the electron should have
a defect a colour defect", "and it sits right inbetween 191 and 199".

- **The record already calls 197 the electron.**
  - `RH.Connect.OrderLadder` (`Vendor/Nov01/OrderLadder.lean`, the section on E₁₉₇) has the thesis's electron curve
    197a1, y² + y = x³ − 5x + 4.
  - The thesis framework has `primeOf_electron` and `classNumber_electron_eq_H_197`.
  - LIVE_PROOF §7.5 has "the electron line and the quintic at 197".
  - The thesis's `defect_picture` README reads 197 as "a defect living on the photonic vacuum B₂(167)".
- **T₂ at 197 (Lean data `c197`, factored by Sage).**
  - Fricke-even: the photon x − 3 and one irreducible block of degree 10.
  - Fricke-odd: x + 2 (the electron line) and the quintic x⁵ − 5x³ + x² + 3x − 1.
  - No block x² ± x − 1, so the level is not golden, as Tom said. 197 ≡ 5 mod 8, so there is no binary QR code.
- **LMFDB.** Each block is one newform: the same dimension, a₂ trace and sign, with Brandt Fricke-odd = LMFDB Fricke +1.
  The levels page's generator checks this.
  - 197.2.a.a: dimension 1, a₂ = −2, rank 1. It is 197.a1, the curve above.
  - 197.2.a.b: the quintic, rank 1.
  - 197.2.a.c: dimension 10, rank 0.
  - The Fricke-odd side is root number −1.
- **The electron line as a Kerr mode.** λ/2√2 = −1/√2 and ω = 3π/(4 log 2) = 3.3993. The Frobenius at 2 is −1 ± i,
  which lies in ℤ[i]. Mod 2 the curve is y² + y = x³ + x, which is supersingular.
- **The colour defect.** This is thesis Ch. 4, "Colour balance and the shed", receipt 132. The thesis reads ω, i and √−7 as
  the three force rings: the vacuum 167 sheds one cell of each (balanced), and 197 sheds the ω cell alone ("the colour ring
  alone"). In the Lean data (all 56 levels with q > 13), the cells are:
  - the ω cell: the class of mass 2 (j = 0);
  - the i cell: the class of mass 3 (j = 1728, one T₂ self-loop);
  - the √−7 cell: the class with two self-loops;
  - the √−2 cell: a mass-6 class with one loop.
  Each is present exactly by its congruence (ω iff q ≡ 2 mod 3, i iff q ≡ 3 mod 4, √−7 iff (−7|q) = −1, √−2 iff
  (−2|q) = −1), and tr T₂ = i + 2·√−7 + √−2. So the pattern depends only on q mod 168, and q + 168 has 14 more classes.
  - 167: ω, i and √−7, all three.
  - 197: ω alone. Its one loop is the √−2 cell.
  - 191: ω and i. 199: i and √−7.
- **"Right in between 191 and 199."** 191, 197 and 199 all have 17 classes (genus 16). They are ≡ 23, 29, 31 (mod 168)
  and carry exactly the cells of 23, 29 and 31, which are the three levels with 3 classes. 191 and 199 are golden, with
  Fricke-odd and Fricke-even blocks respectively; their codes are proved in `GoldenCodes.lean`. 197 sits between them
  with the colour cell alone.
  - 193 also lies between them. It has no special cell at all (16 classes, tr T₂ = 0).
  - The ω-alone levels are 29, 53, 113, 137, 149, 197, 233, 281. So, as the thesis says itself, the cells classify the
    levels but do not single out 197.
- **Cross-level** (the thesis's `defect_picture`): ℚ(√−197) splits at 167, so 197's CM points reach the 167 level as
  Heegner points, not cells. Here (−197 | 167) = +1 was rechecked.
- **On the page:** `dag/viewer/levels.html`, the Brandt section, has buttons 191, "197, electron" and 199. Every level has
  a row for its cells, and 197 has an electron card.
- **Lean: the cells at 167, 191, 193, 197, 199 and 23, 29, 31** (`ColourCells.lean`, namespace `RH.ColourCells`; Tom:
  "fine do the color cells"). It imports only `Definitions.Def_RH_Tower_FillM8` and reads the cells off the `c<q>` data
  there. Its 9 theorems are on [propext, Classical.choice, Quot.sound] (`scratch/colour_cells_lean.out`, 4 s).
  - `CellRule c q`:
    - each cell is present exactly when x² + d ≡ 0 (mod q) has no root, with d = 3 for ω, 1 for i, 7 for √−7 and 2 for √−2;
    - there is at most one class of each kind, and the ω cell has no loop;
    - every self-loop sits at the i, √−7 or √−2 cell;
    - tr B = [i] + 2·[√−7] + [√−2].
  - `Residues q`: the four no-root conditions are q ≡ 2 (mod 3), q ≡ 3 (mod 4), q ≡ 3, 5, 6 (mod 7) and q ≡ 5, 7 (mod 8).
  - `cells167` … `cells31`: `CellRule` and `Residues` at each of the eight levels, with the level's pattern (ω, i, √−7,
    √−2) and tr B:

    | level | cells | tr B |
    |---|---|---|
    | 167 | all four | 4 |
    | 191 | ω, i, √−2 | 2 |
    | 193 | none | 0 |
    | 197 | ω, √−2 | 1 |
    | 199 | i, √−7, √−2 | 4 |
    | 23 | ω, i, √−2 | 2 |
    | 29 | ω, √−2 | 1 |
    | 31 | i, √−7, √−2 | 4 |
  - `parallel168`: 191, 197 and 199 are ≡ 23, 29 and 31 (mod 168), and each has the same pattern and tr B as its
    residue.
  - Not proved:
    - that the cells are the CM classes j = 0, 1728, −3375, 8000 (Deuring);
    - the rule at the other 48 levels (the quick test checks those);
    - that the pattern depends only on q mod 168 for every q (quadratic reciprocity).
  - No door applies it (backlog: no route).

## Where this meets the zeta function in the record (Lean)

- **Every prime at once.** `RH.BrandtSeries` (intake, `plans_2026-11-16/thesis_holonomy/`) builds the series
  `Σ T(n) n^(−s)` of a level. The photon is its eigenvector, with eigenvalue `(1 − p^(1−s)) ζ(s) ζ(s − 1)`
  (`photon_hasSum`). The door `rh_iff_eisEigen_zeros` has as open input the zeros with `0 < Re s < 1`, which is RH.
- **Horizon.** `RH.HorizonWindow` (same folder): the horizon equation is the Hecke factor
  `1 − (2^s + 2^(1−s))t + 2t²` at 2.
  - Open input: `RungDefinite D` for `2 < D < 4`.
- **Tower limits.** Each door's open input:
  - `RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`: `hweil`, a window map whose limit Hodge form is the Weil form.
  - `RH.DoorCascade.rh_of_curveTowerLimit`: `CurveTowerLimit`.
  - `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya`: an off-line zero as an eigenvalue `s(1 − s)` at some level.
  - `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`: its frozen input is refuted as stated
    (`windowRealisation_tower_false`, STATE "Tower limit").
  - `limitWindowRealisation_statement`: needs uncountably many levels (`not_countable_index`).
