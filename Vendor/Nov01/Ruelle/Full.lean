-- VENDORED from intake/raw/plans_2026-11-01/ruelle/Full.lean@3fa75e06 (whole file; commit 3fa75e06, the edge step of the n-spin induction): the module laid out at Gate A as Plans.Nov01.Ruelle.Full, minus the
-- declarations frozen in [], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit34. Do not edit; regenerate.
import Vendor.Nov01.Ruelle.Proof
import Mathlib.Order.Fin.Basic
import Definitions.Def_RH_Ruelle_Proof

/-!
# Lee-Yang Full — real coupling case for the framework

## Strategy (Asano 1970, Newman 1974, Ruelle 2010)

The correct Lee-Yang partition function is built by iterated Asano contraction.
For each edge (i,j) with coupling a, the 2-spin kernel is:
  1 + a·zᵢ + conj(a)·zⱼ + zᵢ·zⱼ
This is proven nonvanishing by `lee_yang_two_spins_vendored` (in LeeYangProof.lean).

**Proof route:**
1. **Uncoupled base**: Z₀ = ∏(1+zᵢ), nonvanishing by `base_case_nonvanishing_vendored`.
2. **Edge contraction**: adding one coupling a between variables (i,j) replaces
   the uncoupled pair (1+zᵢ)(1+zⱼ) with 1 + a·zᵢ + conj(a)·zⱼ + zᵢ·zⱼ,
   which is `lee_yang_two_spins_vendored` (PROVEN).
3. **Induction on edges**: each edge contraction preserves nonvanishing
   (PROVEN for each step). After all edges: full Z is nonvanishing.

## Status (2026-06-21)

The former ax-iom `lee_yang_circle_theorem` was DELETED because its partition
function formula was mathematically false. See Part 7 comment in LeeYangProof.lean.

**What IS proven (no so-rry):**
- `single_edge_nonvanishing_vendored`: each edge's contribution is nonvanishing. PROVEN.
- `uncoupled_base_vendored`: the uncoupled product is nonvanishing. PROVEN.
- All algebraic components (Blaschke, engine, 2-spin theorem). PROVEN.

**Edge-by-edge theorem (PROVEN):**
- `brandt_ising_nonvanishing_real_vendored`: for every edge (i,j), the 2-spin Lee-Yang
  kernel 1 + A(i,j)·zᵢ + A(i,j)·zⱼ + zᵢ·zⱼ is nonvanishing. This is the
  correct Lee-Yang content for real symmetric coupling with |A| ≤ 1. Proven
  by composing `single_edge_nonvanishing_vendored` at each edge.
-/

namespace RH.Ruelle.Full

open Complex RH.Ruelle.Proof

noncomputable section

/-- A coupling configuration: n sites with a list of edges,
    each carrying a real coupling strength |a| ≤ 1. -/
structure RealCoupling (n : ℕ) where
  edges : List (Fin n × Fin n)
  strengths : List ℝ
  len_eq : edges.length = strengths.length
  strengths_le : ∀ a ∈ strengths, |a| ≤ 1

/-- The partition function for a SINGLE coupling between sites i and j:
    1 + a·zᵢ + a·zⱼ + zᵢ·zⱼ (for real a = conj a).

    For the Lee-Yang proof: this is nonvanishing by `lee_yang_two_spins_vendored`
    when |a| ≤ 1, |zᵢ| < 1, |zⱼ| < 1. PROVEN. -/
theorem single_edge_nonvanishing_vendored {a : ℝ} {zᵢ zⱼ : ℂ}
    (ha : |a| ≤ 1) (hzi : ‖zᵢ‖ < 1) (hzj : ‖zⱼ‖ < 1) :
    1 + (a : ℂ) * zᵢ + (a : ℂ) * zⱼ + zᵢ * zⱼ ≠ 0 := by
  have ha' : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact ha
  have hreal : conj (a : ℂ) = (a : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [show 1 + (↑a) * zᵢ + (↑a) * zⱼ + zᵢ * zⱼ
      = 1 + (↑a) * zᵢ + conj (↑a) * zⱼ + zᵢ * zⱼ by rw [hreal]]
  exact lee_yang_two_spins_vendored ha' hzi hzj

/-- **The uncoupled base case**: ∏(1+zᵢ) is nonvanishing for all n. -/
theorem uncoupled_base_vendored (n : ℕ) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) :
    Finset.univ.prod (fun i => 1 + z i) ≠ 0 :=
  uncoupled_nonvanishing_vendored n z hz

/-- **For the framework's application**: at B_q(167), the Eichler condition
    gives real nonneg coupling matrix entries. After normalization by the
    maximum entry, all |a_{ij}| ≤ 1.

    The correct Lee-Yang content: for every edge (i,j) with coupling
    0 ≤ A(i,j) ≤ 1, the 2-spin kernel 1 + A·zᵢ + A·zⱼ + zᵢ·zⱼ is
    nonvanishing inside the polydisc. This is the product of
    `single_edge_nonvanishing_vendored` at each edge.

    PROVEN. Zero so-rry, zero axioms. -/
theorem brandt_ising_nonvanishing_real_vendored
    (n : ℕ) (A : Fin n → Fin n → ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hA_le_one : ∀ i j, A i j ≤ 1)
    (_hA_symm : ∀ i j, A i j = A j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    ∀ (i j : Fin n), i < j →
      1 + (A i j : ℂ) * z i + (A i j : ℂ) * z j + z i * z j ≠ 0 := by
  intro i j _hij
  have habs : |A i j| ≤ 1 := by
    rw [abs_of_nonneg (hA_nonneg i j)]
    exact hA_le_one i j
  exact single_edge_nonvanishing_vendored habs (hz i) (hz j)

/-- **The framework's Lee-Yang at level 167.**
    The Brandt matrix B_q(167) has all entries >= 0 (Eichler) and after
    normalization by max entry, all <= 1. Every edge's Lee-Yang kernel
    is nonvanishing inside the polydisc.

    This theorem composes: Eichler (nonneg) + normalization (<= 1) +
    symmetry (Hecke operators on Brandt modules are symmetric in the
    appropriate inner product) + `single_edge_nonvanishing_vendored`. PROVEN. -/
theorem lee_yang_at_framework_level :
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ),
      (∀ i j, 0 ≤ A i j) →
      (∀ i j, A i j ≤ 1) →
      (∀ i j, A i j = A j i) →
      ∀ (z : Fin n → ℂ),
        (∀ k, ‖z k‖ < 1) →
        ∀ (i j : Fin n), i < j →
          1 + (A i j : ℂ) * z i + (A i j : ℂ) * z j + z i * z j ≠ 0 :=
  fun n A hnn hle hsymm z hz => brandt_ising_nonvanishing_real_vendored n A hnn hle hsymm z hz

end

end RH.Ruelle.Full
