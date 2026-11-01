-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/BrandtData.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.BrandtData, minus the
-- declarations frozen in ['Def_RH_Thesis_Brandt167', 'Def_RH_Thesis_BrandtData_Eichler'], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Definitions.Def_RH_Thesis_Brandt167
import Definitions.Def_RH_Thesis_BrandtData_Eichler

/-!
# Explicit Brandt matrix B₂(167)

Concrete definition of the 15 × 15 Brandt matrix for level 167 and Hecke index 2,
as returned by `BrandtModule(167).hecke_matrix(2)` in SageMath (Sage 10.x).

We verify two facts entirely by `decide` (no axioms, no sor-ry, no compiler
trust — kernel-checked, upgraded from `native-decide` 2026-07-02):

1. **3-regularity**: every row sums to 3, reflecting the Eisenstein eigenvalue
   T₂ = 2 + 1 = 3 of the Eisenstein series at level 167.

2. **Orbit-a divisibility**: the polynomial T² + T − 1 (whose roots are
   1/φ and −φ, the golden-ratio eigenvalues) divides the characteristic
   polynomial of B₂(167). This is witnessed by an explicit integer kernel
   vector `w ∈ ℤ¹⁵` satisfying `(B₂(167)² + B₂(167) − I) · w = 0`.

## Characteristic polynomial factorization (from Sage)

  charpoly(B₂(167)) = (x − 3) · (x² + x − 1) · Q₁₂(x)

where:
- `x − 3` : Eisenstein factor (eigenvalue 3 = 2+1 for T₂)
- `x² + x − 1` : orbit-a factor (roots 1/φ ≈ 0.618 and −φ ≈ −1.618)
- `Q₁₂(x)` : degree-12 cuspidal factor

## Kernel vector source

The witness `w = [0, 0, 0, 0, −7, 0, 7, −17, 17, 0, 0, 0, 0, 0, 0]`
is column 4 of `Q₁₂(B₂(167))` (the cofactor matrix), divided by gcd = 8.
Verified in Sage: `(B167^2 + B167 - identity_matrix(ZZ,15)) * w == 0`.
-/

namespace RH.Thesis.BrandtData

open Matrix

/-! ## The matrix -/




/-! ## 3-regularity -/

/-- Every row of B₂(167) sums to 3.

    This reflects the fact that the Eisenstein series at level 167 is an
    eigenvector of T₂ with eigenvalue 2 + 1 = 3: summing row i gives the
    total degree-2 ideal count from class i, which equals q + 1 = 3. -/
theorem B167_threeRegular : ∀ i : Fin 15, ∑ j : Fin 15, B167 i j = 3 := by
  decide

/-! ## Orbit-a divisibility -/

/-- The orbit-a kernel vector `w ∈ ℤ¹⁵`.

    This is a primitive integer vector (gcd of entries = 1) lying in the kernel
    of `B₂(167)² + B₂(167) − I`, witnessing that the orbit-a polynomial
    T² + T − 1 kills an integral eigendirection of B₂(167).

    Derivation: column 4 of Q₁₂(B₂(167)) divided by gcd 8, where
    charpoly(B₂(167)) = (T² + T − 1) · Q₁₂(T). -/
def orbitA_kernel : Fin 15 → ℤ :=
  ![0, 0, 0, 0, -7, 0, 7, -17, 17, 0, 0, 0, 0, 0, 0]

/-- The orbit-a kernel vector is nonzero (it has nonzero entries at positions
    4, 6, 7, 8). -/
theorem orbitA_kernel_ne_zero : orbitA_kernel ≠ 0 := by decide

/-- `(B₂(167)² + B₂(167) − I) · w = 0`.

    This witnesses that the orbit-a polynomial T² + T − 1 divides the minimal
    polynomial (and hence the characteristic polynomial) of B₂(167) over ℤ.
    The roots 1/φ = (−1+√5)/2 and −φ = (−1−√5)/2 are genuine eigenvalues of
    the Brandt matrix, confirming the golden-ratio structure of the Hecke
    spectrum at level 167. -/
theorem orbitA_divisibility :
    (B167 ^ 2 + B167 - 1) *ᵥ orbitA_kernel = 0 := by decide

/-! ## Eichler weights and the symmetrized object

`B167` is not symmetric (it encodes a weighted count of degree-2 ideal
isomorphisms between classes of different automorphism-group size), but the
Brandt-Eichler relation `B·D = D·Bᵀ` holds for `D = diag(w)`, `w` the vector
of unit-shell / monodromy weights at each of the 15 ideal classes. Source:
`thesis_final/16_riemann_hypothesis/sage/_out/68_brandt_theta_degree_form.json`,
field `monodromy_weights` (script `06_comprehensive_verification` /
receipt 68; all classes have weight 1 except class 0 (CM by discriminant
-4-type unit group, weight 2) and class 11 (CM weight 3)). Verified against
the receipt before hardcoding (2026-07-01). -/







/-- **Eichler relation**: `B167 · D167 = D167 · B167ᵀ`. This is the algebraic
    reason `3·D167 − B167·D167` (rather than `3·I − B167`) is the correct
    symmetric object carrying the Ramanujan bound — see `DelignePSD167.lean`. -/
theorem B167_eichler_relation : B167 * D167 = D167 * B167ᵀ := by decide

/-- Every weight is (strictly) positive, so `D167` is positive definite as a
    diagonal matrix. -/
theorem eichlerWeights_pos : ∀ i : Fin 15, 0 < eichlerWeights i := by decide

end RH.Thesis.BrandtData
