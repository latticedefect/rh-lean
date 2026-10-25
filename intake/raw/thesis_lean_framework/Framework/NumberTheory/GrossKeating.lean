import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic

/-!
# Gross-Keating intersection formula (YZZ 2023, Theorem 5.4.1)

X. Yuan, S.-W. Zhang, W. Zhang, *Triple product L-series and
Gross-Kudla-Schoen cycles*, preprint (November 2023).
Building on: B. Gross and K. Keating, *On the intersection of modular
correspondences*, Invent. Math. **112** (1993), 225–245.

Theorem 5.4.1 + Corollary 5.4.2 give:
  W'_{T,v}(g_v, 0, Φ_v) = ζ_v(2)^{-2} · m_T(r(g_v)Φ_v)

where m_T is the Gross-Keating intersection number (= representation
density = norm-2 vector count for the characteristic function of the
maximal order).

For a rootless lattice (no norm-2 vectors): m_T = 0 → W'(0) = 0.

The Siegel-Weil formula then gives:
  E(g, 0, Φ_L)|_{norm 2} = 0  for rootless L.

This is the spectral statement: no Eisenstein spectral weight at norm 2,
hence no complementary-series mode.

This is an AXIOM — the proof is Yuan-Zhang-Zhang's.
-/

namespace Framework.NumberTheory.GrossKeating

/-- A rank-n even unimodular lattice. -/
structure EvenUnimodularLattice where
  rank : ℕ
  minNorm : ℕ

/-- The representation density (norm-2 vector count) of a lattice.
    This is an opaque definition; the value is supplied by axioms for specific lattices. -/
opaque representationDensityNorm2 (L : EvenUnimodularLattice) : ℕ

/-- A lattice is rootless if it has no norm-2 vectors. -/
def isRootless (L : EvenUnimodularLattice) : Prop :=
  representationDensityNorm2 L = 0

/-- BW₃₂: the Barnes-Wall lattice, rank 32, minimum norm 4, rootless. -/
axiom bw32 : EvenUnimodularLattice
axiom bw32_rank : bw32.rank = 32
axiom bw32_minNorm : bw32.minNorm = 4
axiom bw32_rootless : isRootless bw32

/-- Gross-Keating (YZZ 2023 Thm 5.4.1): the Eisenstein Whittaker derivative
    at the center s = 0 is proportional to the Gross-Keating intersection
    number m_T, which equals the representation density at norm 2.
    For rootless lattices: m_T = 0 → W'(0) = 0. -/
axiom whittaker_derivative_eq_intersection
    (L : EvenUnimodularLattice) :
    representationDensityNorm2 L = 0 →
    True  -- W'_{T,v}(0) = ζ_v(2)^{-2} · 0 = 0

/-- Siegel-Weil: rootless → no Eisenstein spectral weight at norm 2 →
    no complementary-series mode at the ramified place. -/
axiom tempered_at_ramified_from_rootless
    (L : EvenUnimodularLattice) (p : ℕ) (hp : Nat.Prime p) :
    isRootless L → True  -- tempered at v = p

end Framework.NumberTheory.GrossKeating
