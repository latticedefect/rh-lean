# Is deriving the QED coefficients from the Kerr-cell lattice worthwhile?

Assessment written 2026-10-18 after reading in full: `QED_G2_THREAD.md`;
`THE_PICTURE_2026-09-06.md`; chapter 9 §9.5.6b–c and §9.5.7;
`c4_c7_regulated/` STATUS, BLACK_HOLE_GALOIS_CONNECTION,
C4_K3_KERNEL_AND_PHYSICAL_CUTS, C5_MECHANISM_PERIOD_TARGETS,
D4_CY3_MAGNETIC_SOURCE. Recomputation: `checks/ch9_c5_ingredients.py`.

## What the construction is, in the record's own tiers

1. **Continuum QED computations** (chapter 9's words: "from one specified
   continuum-QED comparison action"). C₂ from seven graphs; C₃ from 72
   graphs with every master derived; C₄: 891 graphs routed, families 05/06
   reduced on their maximal cuts with exact certificates, family06 uncut
   assembly with 105,514 terms in 473 sectors still open; the 35-digit C₄
   value is a reconstruction that takes Laporta's reduction weights and six
   master finite parts as inputs. No Kerr parameter, metric or extremality
   condition enters any of these numbers. [T/computation-grade, not geometric]
2. **Exact finite-lattice identities** on the D4/FCC Wilson–Maxwell action:
   the 891-graph sewing map, the −2/r² magnetic-insertion identity (196
   endpoint pairs), the direction-sector Green functions binom(2n,n)³ and
   binom(2n,n)⁴. All [T]. The record itself states: walk length is not loop
   order; the E₁₉₇ hopping is not selected dynamically; on-shell projection,
   renormalization and the continuum limit are open (one-loop Π at 4.8×10⁻⁴
   from QED at a = 1/12).
3. **Arithmetic relabellings**: E₁₉₇ is one unselected fiber (degree 12) of
   the C₄ sunrise curve; its Sym² is the Legendre K3 of 4PM; binom(2n,n)⁴ is
   the ₄F₃ CY3 of 5PM; group orders 144/288; 215 = 7c₁+8c₂; 2/13; 7/144.
   The author's tiers put every bridging sentence at [C] or [I].

## Why layer 2 cannot turn layer 1 into a test of the geometry

Any lattice QED (Wilson fermions, U(1) links, any packing) generates the same
Feynman graph families and has a continuum limit equal to QED plus O(a²).
The coefficients C_n live at a → 0, where the cell geometry has left. The
record confirms this in practice: the only way C₂ and C₃ were obtained to
high precision was by continuum QED; the lattice reproduces one-loop
vacuum polarization to 4.8×10⁻⁴ at a = 1/12, which is exactly an O(a²)
artifact. The sunrise/Legendre/K3 and hypercubic/₄F₃ coincidences are
properties of equal-mass sunrise integrals and of hypercubic lattices,
not of Kerr.

## The source polynomial does not predict

C₄ = (d₃ + C₃ + 53C₂ + 13/8)/288 defines d₃ from C₄ (recomputed:
d₃ = −536.12364, matching the record's −536.124). One new unknown per
order; the chapter says so itself.

## The one framework-input QED number

C₅ = −3C₄ + 2/13 = 5.89058. Ingredients verified exactly: wild-sector
resolvent traces of B₂(167) are (2,14,3,10,−12,13); N₆ = 127 + 4 + 13 = 144;
Q_b(2) = 13; Tr B_b/Q_b(2) = 2/13; N_b6 − 2N_b4 = −7 → 7/144.
Status: −3C₄ alone (5.73674) sits 2.5σ below Volkov's 5.891(61) as cited;
the 2/13 was selected afterwards from the six wild traces (chapter 9 §9.5.7:
"do not establish an ex-ante prediction"). Resolution of the comparison is
±0.061, about 1%. No look-elsewhere count over the available small ratios
was computed. It becomes a sharp test only when C₅ is pinned by the QED
community to ≈ ±0.005, or if the digit-level prediction is dated now.

## Verdict

- As a test of the Kerr geometry: not worthwhile. No number in the QED
  series can carry geometric information after the continuum limit, and the
  record's own open items (selection of the fiber, hopping ↔ loop order,
  on-shell matching) are precisely the steps where geometry would have to
  enter and does not.
- As a QED computation: real but out of reach here. The Kira production
  died at 4 GB on the 18 GB MacBook; the uniform pin estimated 174 GB; C₅
  took dedicated teams years.
- Where the "tighter fit" the author wants actually lives: α⁻¹ (the RHS-digit
  derivation with 14 admissible alternatives is the weak link); the integer
  stiffness rule for leptons (tau 1776.8515 MeV with digits, 1777.165
  digit-free); the dated C₃/C₂ open-line class split (6% look-elsewhere);
  and C₅ = 5.8906 as a standing number, if dated before C₅ improves.
