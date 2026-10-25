import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Factorial.Basic

/-
# Orbit smoothness tracks the jitterbug branch (Ch 5 §5.3.6)

The charpoly of `B₂(167)` factors into three orbits — Eisenstein `(T−3)`, golden
orbit-a `(T²+T−1)`, and the degree-12 wild matter orbit-b `Q_b` — summing to the
class number `15 = 1 + 2 + 12`. This file records the INTEGER layer of a finding
(Sage receipts `experiments/sage/ch05_brandt/05,06,07`): **algebraic smoothness of
an orbit tracks which SECTOR it is — the special golden channel vs the generic
wild-matter complement.**

* orbit-a = the **golden / quasicrystal-inflation** channel — its eigenvalues
  `{1/φ, -φ}` ARE the icosahedral `t → φ` jitterbug ratios (a genuine shear/expand
  shape branch, ch5 §5.3.3). It is the *dihedral* weight-2 newform; coefficient field
  `ℚ(√5)`, Galois group `C₂` (order 2) — **SMOOTH** (the dihedral exception).
* orbit-b = the **wild-matter** sector — the generic complement, the colour-defect the
  lattice traps (the tetrahedral matter unit, §4.2). Galois group the full symmetric
  group `S₁₂` (order `12! = 479001600`) — **ROUGH** (Maeda-generic).
* the orbit-b → `F₄(26)` weight-4 harmonic-theta lift lands on a degree-26 orbit
  whose Galois group is `S₂₆` (order `26!`) — rougher still, the same generic
  wild-matter at weight 4.

CAVEAT (read ch4 §4.6 + §4.3.3 in full): this is NOT a clean "shear orbit vs
compression orbit" dichotomy. orbit-a IS a jitterbug SHAPE branch (golden inflation);
orbit-b is the matter DEFECT, not a jitterbug shape — and the jitterbug's compression
branch is GRAVITY (the compression *response* to a colour-braid imbalance, §4.6.3),
NOT orbit-b. So matter is rough because it is the GENERIC, defect-like sector, while
the golden channel is smooth because it is the dihedral exception — the only difference
between the two orbits of the SAME operator `B₂(167)` is golden-channel vs
generic-complement.

**External check — Maeda's conjecture** (Hida–Maeda 1997; level-aspect generalization
Martin 2019): a newform's Hecke coefficient field has Galois group the full symmetric
group `S_d`. So orbit-b's `S₁₂` and the lift's `S₂₆` are exactly the *generic*
expectation — not a pathology; orbit-a's `C₂` is the recognized small-field *dihedral
exception*. The framework's smooth/rough split = the (dihedral-exception)/(Maeda-generic)
dichotomy, with the framework's own contribution being the geometric cause.

**The F₄ resolution** (see also `Framework.Substrate.E8DecompositionF4G2`,
`Framework.Substrate.F4AsMatter`, `Framework.Brandt.RootSectorDecomposition`): the
`S₂₆` roughness of the lift is NOT a refutation of the F₄ structure. `F₄(26)` is
genuine as the `(26,7)` matter piece of `E₈ = F₄ × G₂` (classical, `248 = 52+14+26·7`)
and as forced invariant-values on the prime tower; what is absent — and by Maeda
*should* be — is an F₄ representation acting on the rough Hecke spectrum, because
matter is the generic, defect-like sector.

Tier: theorem-grade for the integer identities below (`decide` / `native_decide`);
the Galois-group computations themselves are Sage (receipts 06, 07); the
golden↔orbit-a / wild-matter↔orbit-b reading is identification-grade.
-/

namespace Framework.Brandt.OrbitSmoothnessGeometry

/-- The three spectral orbits of `B₂(167)` sum to the class number:
`1 (Eisenstein) + 2 (orbit-a) + 12 (orbit-b) = 15 = H(167)`. -/
theorem orbit_dim_split : 1 + 2 + 12 = 15 := by sage

/-- `|Gal(orbit-a)|` — the golden/shear orbit is the dihedral newform over `ℚ(√5)`,
Galois group `C₂`. SMOOTH. -/
def galOrbitA : Nat := 2

/-- `|Gal(orbit-b)|` — the wild-matter orbit is `S₁₂` (Maeda-generic). ROUGH. -/
def galOrbitB : Nat := Nat.factorial 12

/-- `|Gal(F₄(26) lift)|` — the weight-4 harmonic-theta image is `S₂₆` (Maeda-generic). -/
def galF4Lift : Nat := Nat.factorial 26

/-- The order of `S₁₂` is `12! = 479001600` (orbit-b's Galois group). -/
theorem galOrbitB_order : galOrbitB = 479001600 := by native_decide

/-- **The smoothness gap**: the golden orbit (`|Gal| = 2`, abelian `C₂`) is vastly
smoother than the wild-matter orbit (`|Gal| = 12!`). Same matrix `B₂(167)`, two
orbits; the gap is the algebraic signature of the golden-channel vs generic-complement
split (NOT shear vs the gravity-carrying compression branch — see the caveat above). -/
theorem smoothness_gap : galOrbitA < galOrbitB := by native_decide

/-- The weight-4 `F₄(26)` lift (`S₂₆`) is rougher still than orbit-b (`S₁₂`):
`12! < 26!` — the same generic wild-matter roughness at weight 4. -/
theorem weight4_lift_rougher : galOrbitB < galF4Lift := by native_decide

/-- **The tower chord** `Σ h(ℚ(√−p)) = 11 + 10 + 13 + 14 = 48 = |Φ(F₄)|` over the
prime tower `{167, 197, 263, 349}` — the F₄ root-system size as forced arithmetic. -/
theorem tower_chord_is_F4_roots : 11 + 10 + 13 + 14 = 48 := by sage

/-- The lepton g-2 tower degrees `{18, 24, 30} = 6 · {3, 4, 5} = Z_B · {n_c, σ₁, S}`
— the same Pythagorean triple whose product is the leptoquark count. (Vacuum degree
is `16 = H(167) + 1`.) -/
theorem g2_tower_degrees : 6 * 3 = 18 ∧ 6 * 4 = 24 ∧ 6 * 5 = 30 := by sage

/-- The leptoquark count is the Pythagorean *product* of the same triple:
`3 · 4 · 5 = 60 = |A₅|`. One triple forces both the lepton tower degrees (`6·`) and
the leptoquark count (`·`). -/
theorem leptoquark_pythagorean_product : 3 * 4 * 5 = 60 := by sage

/-- **F₄ invariants as forced `det B₂(p)/3`**: at the vacuum `−27/3 = −9 = −h^∨(F₄)`
(here as `27/3 = 9`), and at the electron prime `156/3 = 52 = dim F₄`. -/
theorem f4_dims_from_det_over_three : 27 / 3 = 9 ∧ 156 / 3 = 52 := by sage

end Framework.Brandt.OrbitSmoothnessGeometry
