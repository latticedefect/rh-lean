# exp_diagonal_shells — proposal (written 2026-10-26 before any computation of this run)

Folder: `/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_diagonal_shells/`.
Follows `exp_shell_lattice` (same scratchpad; RESULTS.md, tables.md, proposal.md and every script read in full before this file).
Writes only in this folder. Nothing under rh-lean/ or new-physics/ is modified; nothing is copied into the repo.

## Tom, verbatim
1. "is 5 at where they swap?"
2. "run it"

## The conjecture (from the brief, written before the run)
On the η row's edge theta g = θ_S − 6θ_η = u⁻¹ Σ_{j,m} c_jm e^{−X(ju + m/u)}, X = 2π√p/108, the Fricke involution ι: u ↦ 1/u swaps
(j,m) ↔ (m,j), so its fixed shells are the diagonal j = m. shell_lattice found c₄₄ = 0 and c₉₉ = 0 exactly and did not explain them.
**Conjecture: c_jj = 0 for every j > 1**, so the ι-fixed part of the edge is the single leading shell (1,1) and everything else is
swapped pairs. Secondary: (a) which c_jm vanish exactly and why; (b) where 5 sits (never a shell index; 25 only in (1,25)/(25,1);
is c_{1,25} ≠ 0); (c) the pattern of exact zeros for jm ≤ 100.

## What I already know before running (declared, so the readings are honest)
- shell_lattice's T4 (floats, 5003) already lists diagonal entries c₇₇/√(p/108) = −2.2944, c₁₃,₁₃ = −6.6839, c₁₉,₁₉ = −7.9459,
  c₂₅,₂₅ = +2.7450 (nonzero), and blanks at c₄₄, c₉₉, c₁₆,₄, c₄,₂₈, c₁₆,₂₈, c₂₈,₄, c₂₈,₂₈, c₉,₂₇, the whole column m = 16 and the whole
  row j = 27 (although 16 and 27 are values of disc −108 forms on both sides). So the main conjecture is expected to FAIL; the
  pre-registered readings below stand as written regardless.
- shell_lattice's I5: table(p) = ε^{[j,m odd]}·σ_a(table(5003)) (checked for j, m ≤ 28 at 13 levels). If it holds for j, m ≤ 100, the
  zero pattern is the same at every level (σ_a(0) = 0, σ_a(x) ≠ 0 for x ≠ 0), so P1 and P3 are level-independent statements.

## Identities derived before computing (M1); each is a pre-registered prediction
From c_jm = √(p/108)·Σ_ab ζ₃^{b−a} Σ_{β∈π₋L_ab:(108/p)n(β)=j} Σ_{ξ∈Λ_ab^∨:Q*(ξ)=m} e(ξ·c_ab(β)), with β ↦ c_ab(β) a group homomorphism
π₋L_ab → (Λ_ab⊗ℚ)/Λ_ab, and both the J-plane form and Q* primitive of disc −108:
- **Inert-prime divisibility.** For a prime ℓ inert in ℚ(ω) with ℓ ∤ 108 (ℓ ≡ 2 mod 3, ℓ ≠ 2; here ℓ = 5, 11, …), a vector v of a
  primitive disc −108 form Q has ℓ² | Q(v) ⇔ ℓ | v, and ℓ ∤ Q(v) unless ℓ | v. So 5 is never a value of such a form (5 is never a shell
  index), and a value divisible by 5 is 25·(a value).
- **(S) The swap identity for 5.** Writing β = ℓβ′ and using c(ℓβ′) = ℓc(β′): Σ_{ξ:m} e(ξ·ℓc(β′)) = Σ_{ξ:m} e((ℓξ)·c(β′)), so
  **c_{ℓ²j, m} = c_{j, ℓ²m}** for every j, m (ℓ ∤ p). For ℓ = 5: c_{25,1} = c_{1,25}, c_{25,4} = c_{1,100}, c_{100,1} = c_{4,25},
  c_{100,4} = c_{4,100}: 25 moves freely between the two sides.
- **(G) The Galois identity.** β = ℓβ′, ξ = ℓξ′: **c_{ℓ²j, ℓ²m} = σ_{ℓ²}(c_{jm})** with σ_{ℓ²} ∈ Gal(ℚ(ζ₅₄)/ℚ) (ℓ² ≡ 1 mod 3 fixes ζ₃).
  Hence c₂₅,₂₅ = σ₂₅(c₁₁) = 4√(p/108)·cos(25πb/27), which is **never 0** (25b/27 is never a half-odd integer). Prediction: the main
  conjecture fails at j = 25 at every level, through 5. Also c_{1,25} = c_{25,1} = σ₅-type image of c₁₁, i.e. 4√(p/108)cos(5πb/27) ≠ 0
  (the ζ₃ weight drops because c₁₁ has a single diagonal carrier with weight 1; to be checked, not assumed).
- Candidate zero rule (read off shell_lattice's T4 at 5003 only, to be fixed on 167, 1013, 5003 and tested on the other levels):
  c_jm = 0 when 2 | j and 2 | m; when 9 | j and 9 | m; for m = 16 and for j = 27 (both unexplained). The rule will be restated after
  the first three levels and frozen before the others are read.

## What I compute
1. `sl_build.sage` from shell_lattice, unchanged, copied into this folder and run here (it writes `sl_<p>.json` to the cwd) with
   JM = 100, so every c_jm with j, m ≤ 100 is exact in ℚ(ζ_N) (N = the coset-denominator lcm, 54 at the earlier levels).
   Levels: 167, 1013, 5003 (first three), then the smallest prime p > 1013 in each of the 15 other classes p ≡ 2 mod 3 (mod 108),
   so all 18 classes are covered, plus 20021 for P5.
2. `ds_analyse.sage`: exact c_jj for every diagonal j ≤ 100 that is a value of a primitive disc −108 form; the exact zero set for
   jm ≤ 100 (and j, m ≤ 100); the identities S and G; I5 extended to j, m ≤ 100; the per-pair, per-glue-class decomposition of each
   zero to find which factor kills it (P2).
3. `ds_p5.py` (numpy/mpmath): P5.

## Pre-registered readings
- **P1.** c_jj exact for every diagonal value j ≤ 100 of a primitive disc −108 form (1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37,
  43, 49, 52, 61, 63, 64, 67, 73, 76, 79, 81, 91, 97, 100 as the forms give them) at all levels. PASS if c_jj = 0 exactly for all j > 1
  at every level; FAIL if any c_jj ≠ 0 (reported with a closed form where one is found).
- **P2.** A derivation of the vanishing (of the diagonal zeros that do occur, and of the other exact zeros) from the formula: which factor
  kills them, stated as an identity and checked exactly. PASS if an identity is stated and checked at all levels; otherwise reported open.
- **P3.** The full table of exact zeros among c_jm, jm ≤ 100 (and the j, m ≤ 100 square), with a rule conjectured from 167, 1013, 5003
  and tested on the 15 + 1 other levels. PASS if the frozen rule predicts the zero set exactly at every other level.
- **P4.** 5 is never a shell index (no j or m ≡ 0 mod 5 except multiples of 25); (1,25)/(25,1) present or absent; c_{1,25} exact.
  Identities S and G checked exactly at every level.
- **P5.** One nonzero c_jm beyond (1,1), (1,4), (4,1), namely c₁₇ (and c₇₁), predicted from the lattice, against a reading of the
  measured edge at 5003 and 20021 at the shell's own saddle u* = √(m/j) (Bessel argument 2X√(jm)): residual of the measured g after
  removing the three closed-form shells, times u*·e^{X(ju*+m/u*)}. The same reading operator is applied to the lattice g so that the
  contamination by other shells is shown, not hidden. PASS if the measured reading equals the lattice reading to the float floor and
  the lattice c₁₇ lies within the contamination band of the reading.

## Data (read only)
shell_lattice's scripts by path; Sage's BrandtModule rebuilds the lattices (no cached data needed for the coefficients). For P5 the measured
edge comes from `exp_front_law/fl_common.py` (imported by path, unchanged), which reads
`/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021}.npz` (read in place).

## Budget
About 1 h wall, at most 2 Sage workers (machine load 6.5–7 on 15 cores at the start, two other agents running).
