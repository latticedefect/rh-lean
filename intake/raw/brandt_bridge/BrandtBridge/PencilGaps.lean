import Mathlib
import BrandtBridge.PontryaginPencil
import BrandtBridge.WeilWindow
import BrandtBridge.WeilParity
import BrandtBridge.TowerEvolution

/-!
# Shoving the pencil into the gaps (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/PencilGaps.lean` to the Mathlib-only tree (2026-10-25). OpenAI's `Character η`
and `LFunction η` are replaced by the clean `StripTarget T` and `T.L`; `HilbertPolya.Tower`/`coefficient_bound` come
from `BrandtBridge.TowerEvolution`. In the docstring below, `L(η)` and `signal η` read as the target's `T.L` and
`T.signal`.

Tom: "shove the pencil into our gaps and see". For each open input of the Brandt chain, the strongest true implication
from the Brandt module's structure (Eichler inner product positive definite; the pencil form `pen ℓ`, which has no
negative-definite plane) to that input, with the Gram-type hypothesis stated explicitly. Nothing is `sorry`'d; an input
that no Brandt statement reaches is listed in the table with the reason and has no theorem.

## What the theorems say, and the honest caveat

* **Positivity targets (items 1, 2).** `WindowPositive`, `EvenSectorPositive`, `OddSectorPositive` are statements
  `0 ≤ Q(g)` for a real/complex quantity `Q(g) = weilOf (conv g g)` or `weil (conv g g)`. If `Q(g) = ⟪v g, v g⟫` for the
  Eichler inner product of the Brandt module, then `Q(g) ≥ 0` (`ip_self_re_nonneg`, `ip_self_im`). This is exactly the
  statement "the form is a Gram form of the positive definite Eichler form ⟹ positive".
  **Caveat, proved below** (`windowPositive_iff_exists_eichlerGram`, `evenSectorPositive_iff_exists_eichlerGram`,
  `oddSectorPositive_iff_exists_eichlerGram`): when `v` is an arbitrary function of `g` and the Gram hypothesis is only on
  the diagonal `g = h`, the hypothesis is *equivalent* to the conclusion (take `v g = √(Q g · w₀) e₀`). So the diagonal
  theorems (`*_of_eichlerGram`) are correct but carry no information beyond the positivity they conclude; the
  non-vacuous content is the **polarized** hypothesis (`*_of_eichlerGram_pol`): the sesquilinear Weil form
  `weilOf (conv g h)` (resp. `weil (conv g h)`) of two test functions is the Eichler pairing `⟪v g, v h⟫` (resp. its real
  part). That is a statement of Gram type (it forces `v` to be linear modulo the kernel of the form), it implies the
  diagonal one by `h = g`, and it is what a Brandt-side construction (CM vectors with `⟪v g, v h⟫` equal to the
  window form, `CMWindow.LevelOf.cm_window`) would have to supply. Nothing in the repository supplies it.
* **Π₁ (item 3).** `poleFreeForm_noNegPlane_of_pencilGram`: a Hermitian matrix that is the matrix of `gramForm (pen ℓ) vec`
  has at most one negative eigenvalue. This is Deligne at one prime `ℓ` (`pen_cusp_nonneg`), not positivity: the pencil is
  not positive, it has exactly the photon direction negative. The explicit form `pencilGram_card_negEigen_le_one`
  takes `Q i j = pen ℓ (vec i) (vec j)` and derives Hermitian-ness.
* **Lemma A (item 4).** `cusp_hecke_contraction`: `(2√ℓ)⁻¹ T ℓ` is a contraction of the Eichler norm on the cusp
  hyperplane (Deligne at `ℓ`, `d(ℓ) = 2`). `brandtTower` instantiates `HilbertPolya.Tower` from any sequence of Hecke
  indices at one Brandt level (Eichler self-adjointness), so `coefficient_bound` applies to it
  (`brandt_coefficient_bound`). **What this does not reach:** `LemmaA` has two clauses, (i) vectors `u k, v k` with
  `‖·‖ ≤ B`, and (ii) `x^{½+c} ⟪u k, e^{i log x A_k} v k⟫ → T.signal c x`. Clause (i) is automatic for any fixed vectors
  and the unitary bound `‖⟪u, e^{itA}v⟫‖ ≤ ‖u‖‖v‖` needs only self-adjointness (Eichler), not Deligne;
  the contraction is not an input of `LemmaA`. Clause (ii) identifies a limit with the target's `T.signal`, the inverse Mellin
  transform of `1/L(η, s)`, i.e. a statement about the zeros of `L(η, ·)`; no finite-level Brandt statement mentions
  `L(η, ·)`, so there is no theorem for it. `LemmaA` is not instantiated.

## Table: every open input of the chain (`lean/scripts/wiring_report.txt`)

`Pencil` means: a theorem in this file gives it, with the stated Gram hypothesis. `Nothing` means no finite-level
positivity of the Brandt module reaches it, for the reason given.

| open input | what the pencil / Eichler structure gives |
|---|---|
| `UniformCommonProbeAt` | Nothing: it asserts the existence of `ω, σ` and a masked character, analytic `H`, and an `O(x^{θ+c+ω})` bound on a probe `J` plus an `O(x^{β+c-σ})` comparison with `signal`; a growth rate of a limit object, which no finite-level positivity reaches. |
| `UniformCommonProbeMotive` | Nothing: same as `UniformCommonProbeAt` with an added zero-nonvanishing clause for `H`; growth and zero location of the limit. |
| `NoCommonZeroAt` | Nothing: non-vanishing of `L(ψ_η θ_{-6}, 6s-3)` at the zeros of `L(η, s)` in `θ < Re s ≤ 2/3`; a statement about zero location of two `L`-functions. |
| `PhotonSplitZeroAt` | Nothing: it is `NoCommonZeroAt ∧ PhotonSplitThreeAt`, both below. |
| `PhotonSplitAt` | Nothing: existence of `ω, σ`, source data, Euler correction `H` and three `O(x^·)` bounds on the probe's pieces; growth of the limit. |
| `PhotonSplitMotiveAt` | Nothing: `PhotonSplitAt` with clause 1' (analytic continuation of the motive's Euler product plus a zero-nonvanishing clause); continuation and growth. |
| `PhotonSplitThreeAt` | Nothing: the three `O(x^·)` probe-clause bounds (low, principal against `signal`, free rows); growth of the limit. |
| `PhotonSplitMotiveHalf` | Nothing: `PhotonSplitMotiveAt` at `θ = 1/2` with the half-line clause 1'; continuation and growth. |
| `PhotonSplitZeroRange` | Nothing: `PhotonSplitZeroAt θ c` for every `θ ∈ (1/2, 41999/48000]`; the same, over a range. |
| `WardConvergence` | Nothing: locally uniform convergence on `Re s > 1/2` of the Ward-renormalized Grassmann products; an analytic-continuation statement about a limit. |
| `WardBounded` | Nothing: local boundedness on `Re s > 1/2` of the same products; growth of a limit (the products are zero-free at every finite stage, `Corner.wardProduct_ne_zero`, which finite-level positivity does not strengthen). |
| `LevelContinuation` | Nothing: analytic continuation of `R_k - L(η₀)` to `0 < Re s < 4` with `D_k → 0` locally uniformly; continuation and convergence of the limit. |
| `TailEventually` | Nothing: bounds `M e^{(Im w)²/2}` on analytic extensions of `1/R_k` over boxes, eventually in `k`; growth of the limit. |
| `TailGolden` | Nothing: `TailEventually` on box heights `φⁿ`; the same. |
| `TailSubordinate` | Nothing: the same bound on boxes of height `√(5 log N_k)` for every `k`; growth of the limit. |
| `RenormalizedTower.LocallyZeroFree` | Nothing: eventual zero-freeness of the regularized levels `R̃_k` on compacts of `Re s > 1/2`; zero location of the levels, not a quadratic-form positivity. |
| `PhotonTower.LocallyZeroFree` | Nothing: the same for the photon tower `Φ_k`. |
| `LemmaA` | Partial: `cusp_hecke_contraction`, `brandtTower`, `brandt_coefficient_bound` (clause (i), bounded vectors, and the unitary bound, which uses only Eichler self-adjointness). Nothing for clause (ii), the limit `= T.signal`, a statement about zeros of `L(η)`. |
| `WeilCriterion` | Nothing: Weil's 1952 theorem (Weil positivity ⟹ RH) is a statement about the explicit formula over the zeros; the Brandt module does not appear. |
| `EvenSectorPositive` | Pencil: `evenSectorPositive_of_eichlerGram` (diagonal, equivalent to the conclusion, `evenSectorPositive_iff_exists_eichlerGram`) and `evenSectorPositive_of_eichlerGram_pol` (polarized Gram hypothesis). |
| `OddSectorPositive` | Pencil: `oddSectorPositive_of_eichlerGram`, `oddSectorPositive_of_eichlerGram_pol`, likewise. |
| `ArchIntegrable` | Nothing: integrability of `cosTransform f · archWeight` for `f = g ⋆ g̃`, a decay statement about the cosine transform of a smooth compactly supported function and the growth of `Re ψ`; not a positivity statement. |
| `PhotonWall` | Nothing: a bound `B, X` for `WindowBoundShift` for every level `k` at complex time `0`; growth of the levels' signals. |
| `ProbeBoundsAt` | Nothing: two `O(x^·)` bounds for a probe `J` and its difference from the corrected `signal`; growth of the limit. |
| `WindowPositive` | Pencil: `windowPositive_of_eichlerGram` (diagonal; equivalent to the conclusion, `windowPositive_iff_exists_eichlerGram`), `windowPositive_of_eichlerGram_pol` (polarized Gram hypothesis), and `L_ne_zero_of_windows_of_eichlerGram` (composition with `L_ne_zero_of_windows`). |
| `WeilCriterionOf` | Nothing: Weil's criterion for the target `L(η)`; same as `WeilCriterion`. It stays a hypothesis of `L_ne_zero_of_windows_of_eichlerGram`. |

Not an open input of the chain but asked for: the Π₁ side, `poleFreeForm_noNegPlane_of_pencilGram` (item 3).
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix Filter

namespace Bridge.PencilGaps
open Bridge.BrandtTower Bridge.WeilParity Bridge.WeilWindow Bridge.CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

section Vec
variable {p : ℕ} (B : BrandtTower p)

/-- With `0 < H`, every nonnegative real is the Eichler square `⟪w, w⟫` of some vector (a multiple of the first basis
vector). This is why the diagonal Gram hypotheses below are equivalent to the positivity they conclude. -/
lemma exists_vec_ip_self (hH : 0 < B.H) {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : Fin B.H → ℂ, B.ip w w = (x : ℂ) := by
  classical
  let i0 : Fin B.H := ⟨0, hH⟩
  refine ⟨Pi.single i0 ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ), ?_⟩
  rw [BrandtTower.ip_def, Finset.sum_eq_single i0]
  · simp only [Pi.single_eq_same]
    have h1 : (starRingEnd ℂ) ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ) =
        ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hw := B.weight_pos i0
    rw [Real.mul_self_sqrt (by positivity)]
    congr 1
    field_simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end Vec

/-! ## 1. WeilWindow -/

section Window
variable {p : ℕ} (B : BrandtTower p)

/-- **`WindowPositive` from an Eichler Gram identity (diagonal).** If on the window class the Weil form of `(a, a', k)`
equals the Eichler square `⟪v g, v g⟫` of a Brandt vector, the window form is positive: `⟪w, w⟫` is a nonnegative real
(`ip_self_re_nonneg`, `ip_self_im`; equivalently `(⟪w, w⟫).re = ‖toE w‖² ≥ 0`). The hypothesis is on exactly the
quantity `WindowPositive` uses, `weilOf a a' k (conv g g)`, for `g` in `WindowPositive`'s class. -/
theorem windowPositive_of_eichlerGram (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf a a' k (conv g g) = B.ip (v g) (v g)) :
    WindowPositive a a' k N := by
  intro g hg hsupp
  rw [hG g hg hsupp]
  refine ⟨?_, B.ip_self_im _⟩
  rw [B.ip_self_re_eq]
  exact sq_nonneg _

/-- **Polarized Gram hypothesis (the non-vacuous one).** If the sesquilinear Weil window form
`weilOf a a' k (conv g h)` of two window test functions equals the Eichler pairing `⟪v g, v h⟫`, then `WindowPositive`
holds (take `h = g`). -/
theorem windowPositive_of_eichlerGram_pol (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = B.ip (v g) (v h)) :
    WindowPositive a a' k N :=
  windowPositive_of_eichlerGram B a a' k N v fun g hg hs => hG g g hg hg hs hs

/-- **The diagonal Gram hypothesis is vacuous**: with `0 < H`, `WindowPositive` is equivalent to the existence of `v`
satisfying it. -/
theorem windowPositive_iff_exists_eichlerGram (hH : 0 < B.H) (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) :
    WindowPositive a a' k N ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip (v g) (v g) := by
  classical
  constructor
  · intro h
    have key : ∀ g : ℝ → ℝ, ∃ w : Fin B.H → ℂ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip w w := by
      intro g
      by_cases hg : IsTest g ∧ (∀ u, Real.log N / 2 ≤ |u| → g u = 0)
      · obtain ⟨h1, h2⟩ := h g hg.1 hg.2
        obtain ⟨w, hw⟩ := exists_vec_ip_self B hH h1
        refine ⟨w, fun _ _ => ?_⟩
        rw [hw]
        apply Complex.ext <;> simp [h2]
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
    choose v hv using key
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact windowPositive_of_eichlerGram B a a' k N v hv

/-- **`L(η) ≠ 0` on `Re s > ½` from window Gram identities at every `N`.** Composition with `L_ne_zero_of_windows`;
`WeilCriterionOf` stays a hypothesis. The Brandt level is allowed to depend on `N` (a tower of levels `p N`). -/
theorem L_ne_zero_of_windows_of_eichlerGram (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (p : ℕ → ℕ) (B : ∀ N, BrandtTower (p N))
    (v : ∀ N, (ℝ → ℝ) → (Fin (B N).H → ℂ))
    (hG : ∀ N : ℕ, ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf (etaCoeff T) a' k (conv g g) = (B N).ip (v N g) (v N g))
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0 :=
  L_ne_zero_of_windows T a' k hW (fun N => windowPositive_of_eichlerGram (B N) _ a' k N (v N) (hG N)) s hs

end Window

/-! ## 2. WeilParity -/

section Sectors
variable {p q : ℕ} (B : BrandtTower p) (B' : BrandtTower q)

/-- **`EvenSectorPositive` from an Eichler Gram identity (diagonal).** -/
theorem evenSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    EvenSectorPositive := by
  intro g hg he
  rw [hG g hg he, B.ip_self_re_eq]
  exact sq_nonneg _

/-- **`OddSectorPositive` from an Eichler Gram identity (diagonal).** -/
theorem oddSectorPositive_of_eichlerGram (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re) :
    OddSectorPositive := by
  intro g hg ho
  rw [hG g hg ho, B.ip_self_re_eq]
  exact sq_nonneg _

/-- Polarized version: the real Weil pairing of two even test functions is `Re ⟪v g, v h⟫`. -/
theorem evenSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = g u) → (∀ u, h (-u) = h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    EvenSectorPositive :=
  evenSectorPositive_of_eichlerGram B v fun g hg he => hG g g hg hg he he

/-- Polarized version for odd test functions. -/
theorem oddSectorPositive_of_eichlerGram_pol (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
      weil (conv g h) = (B.ip (v g) (v h)).re) :
    OddSectorPositive :=
  oddSectorPositive_of_eichlerGram B v fun g hg ho => hG g g hg hg ho ho

/-- The diagonal Gram hypothesis is vacuous (even sector). -/
theorem evenSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    EvenSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (v g) (v g)).re := by
  classical
  constructor
  · intro h
    have key : ∀ g : ℝ → ℝ, ∃ w : Fin B.H → ℂ, IsTest g → (∀ u, g (-u) = g u) →
        weil (conv g g) = (B.ip w w).re := by
      intro g
      by_cases hg : IsTest g ∧ (∀ u, g (-u) = g u)
      · obtain ⟨w, hw⟩ := exists_vec_ip_self B hH (h g hg.1 hg.2)
        exact ⟨w, fun _ _ => by rw [hw, Complex.ofReal_re]⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
    choose v hv using key
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact evenSectorPositive_of_eichlerGram B v hv

/-- The diagonal Gram hypothesis is vacuous (odd sector). -/
theorem oddSectorPositive_iff_exists_eichlerGram (hH : 0 < B.H) :
    OddSectorPositive ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B.ip (v g) (v g)).re := by
  classical
  constructor
  · intro h
    have key : ∀ g : ℝ → ℝ, ∃ w : Fin B.H → ℂ, IsTest g → (∀ u, g (-u) = -g u) →
        weil (conv g g) = (B.ip w w).re := by
      intro g
      by_cases hg : IsTest g ∧ (∀ u, g (-u) = -g u)
      · obtain ⟨w, hw⟩ := exists_vec_ip_self B hH (h g hg.1 hg.2)
        exact ⟨w, fun _ _ => by rw [hw, Complex.ofReal_re]⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
    choose v hv using key
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact oddSectorPositive_of_eichlerGram B v hv

/-- **RH from Eichler Gram identities on the two sectors**, through Weil's criterion. `WeilCriterion` and
`ArchIntegrable` stay hypotheses; the even and odd sectors may use different Brandt levels. -/
theorem riemannHypothesis_of_eichlerGram_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    RiemannHypothesis :=
  riemannHypothesis_of_sectors hW harch (evenSectorPositive_of_eichlerGram B ve hGe)
    (oddSectorPositive_of_eichlerGram B' vo hGo)

end Sectors

/-! ## 3. The Π₁ side -/

section PiOne
variable {p : ℕ} (B : BrandtTower p)

lemma pen_zero_right (ℓ : ℕ) (u : Fin B.H → ℂ) : B.pen ℓ u 0 = 0 := by
  simp [BrandtTower.pen, BrandtTower.ip_def]

lemma pen_sum_right (ℓ : ℕ) {m : ℕ} (u : Fin B.H → ℂ) (w : Fin m → (Fin B.H → ℂ)) (b : Fin m → ℂ) :
    B.pen ℓ u (∑ j, b j • w j) = ∑ j, b j * B.pen ℓ u (w j) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using pen_zero_right B ℓ u
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, B.pen_add_right, B.pen_smul_right, ih]

lemma pen_sum_left (ℓ : ℕ) {m : ℕ} (w : Fin m → (Fin B.H → ℂ)) (a : Fin m → ℂ) (v : Fin B.H → ℂ) :
    B.pen ℓ (∑ i, a i • w i) v = ∑ i, (starRingEnd ℂ) (a i) * B.pen ℓ (w i) v := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using B.pen_zero_left ℓ v
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, B.pen_add_left, B.pen_smul_left, ih]

/-- The Gram form of the pencil is the sesquilinear form of the matrix `(pen ℓ (vecᵢ) (vecⱼ))`. -/
lemma gramForm_pen_eq_matForm (ℓ : ℕ) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, gramForm (B.pen ℓ) vec a b =
      matForm (Matrix.of fun i j => B.pen ℓ (vec i) (vec j)) a b := by
  intro a b
  simp only [gramForm, matForm, pen_sum_right, pen_sum_left, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **At most one negative eigenvalue, for any Hermitian form that is a pencil Gram matrix.** Let `Q` be a Hermitian
`m × m` complex matrix whose sesquilinear form `matForm Q` equals `gramForm (pen ℓ) vec` for a family `vec` of Brandt
vectors. Then `Q` has at most one negative eigenvalue. Input: Deligne at the prime `ℓ` (the `ramanujan` field of the
tower, through `pen_cusp_nonneg`) and `0 < H`. -/
theorem poleFreeForm_noNegPlane_of_pencilGram (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) (Q : Matrix (Fin m) (Fin m) ℂ) (hQ : Q.IsHermitian)
    (hGram : ∀ a b : Fin m → ℂ, matForm Q a b = gramForm (B.pen ℓ) vec a b) :
    (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  refine card_negEigen_le_one Q hQ fun u v hneg => ?_
  have h := B.pen_gram_noNegPlane ℓ hℓ hℓp hH vec u v
  apply h
  obtain ⟨hind, hneg⟩ := hneg
  refine ⟨hind, fun c d hcd => ?_⟩
  have := hneg c d hcd
  rwa [hGram] at this

/-- **The explicit Gram matrix of the pencil is Hermitian with at most one negative eigenvalue.** -/
theorem pencilGram_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∃ hQ : (Matrix.of fun i j => B.pen ℓ (vec i) (vec j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  have hQ : (Matrix.of fun i j => B.pen ℓ (vec i) (vec j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, B.pen_conj]
  exact ⟨hQ, poleFreeForm_noNegPlane_of_pencilGram B ℓ hℓ hℓp hH vec _ hQ
    fun a b => (gramForm_pen_eq_matForm B ℓ vec a b).symm⟩

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

section Polya
variable {p : ℕ} (B : BrandtTower p)

/-- **Deligne as a contraction.** On the cusp hyperplane, `(2√ℓ)⁻¹ T ℓ` does not increase the Eichler norm
(`cusp_norm_bound` with `d(ℓ) = 2`). -/
theorem cusp_hecke_contraction (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE ((((2 * Real.sqrt ℓ)⁻¹ : ℝ) : ℂ) • (B.T ℓ *ᵥ w))‖ ≤ ‖B.toE w‖ := by
  have h := B.cusp_norm_bound ℓ hℓ.pos hℓp w hw
  have hd : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors hℓ]
    have : ({1, ℓ} : Finset ℕ).card = 2 := Finset.card_pair hℓ.one_lt.ne
    exact_mod_cast this
  rw [hd] at h
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast hℓ.pos)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 * Real.sqrt ℓ)⁻¹ * ‖B.toE (B.T ℓ *ᵥ w)‖
      ≤ (2 * Real.sqrt ℓ)⁻¹ * (2 * Real.sqrt ℓ * ‖B.toE w‖) := by gcongr
    _ = ‖B.toE w‖ := by field_simp

/-- The Brandt module at one level as a `HilbertPolya.Tower`: the level-`k` operator is the Hecke operator
`Op (n k)` (self-adjoint by Eichler), on the Euclidean model of the Eichler space. -/
def brandtTower (n : ℕ → ℕ) : Bridge.HilbertPolya.Tower (EuclideanSpace ℂ (Fin B.H)) where
  A k := LinearMap.toContinuousLinearMap (B.Op (n k))
  selfAdjoint k := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact B.Op_isSymmetric (n k)

/-- Every matrix coefficient of the Brandt tower's evolution is bounded by the vector norms: `coefficient_bound`
applied to `brandtTower`. This is what Eichler self-adjointness alone gives toward `LemmaA`; the Tendsto-to-`signal`
clause of `LemmaA` is not reached (see the module docstring). -/
theorem brandt_coefficient_bound (n : ℕ → ℕ) (k : ℕ) (t : ℝ) (u v : EuclideanSpace ℂ (Fin B.H)) :
    ‖inner ℂ u (((brandtTower B n).evolution k t : EuclideanSpace ℂ (Fin B.H) →L[ℂ]
      EuclideanSpace ℂ (Fin B.H)) v)‖ ≤ ‖u‖ * ‖v‖ :=
  Bridge.HilbertPolya.coefficient_bound (brandtTower B n) k t u v

end Polya

end Bridge.PencilGaps

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.PencilGaps.exists_vec_ip_self
#print axioms BrandtBridge.Bridge.PencilGaps.windowPositive_of_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.windowPositive_of_eichlerGram_pol
#print axioms BrandtBridge.Bridge.PencilGaps.windowPositive_iff_exists_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.L_ne_zero_of_windows_of_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.evenSectorPositive_of_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.oddSectorPositive_of_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.evenSectorPositive_of_eichlerGram_pol
#print axioms BrandtBridge.Bridge.PencilGaps.oddSectorPositive_of_eichlerGram_pol
#print axioms BrandtBridge.Bridge.PencilGaps.evenSectorPositive_iff_exists_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.oddSectorPositive_iff_exists_eichlerGram
#print axioms BrandtBridge.Bridge.PencilGaps.riemannHypothesis_of_eichlerGram_sectors
#print axioms BrandtBridge.Bridge.PencilGaps.gramForm_pen_eq_matForm
#print axioms BrandtBridge.Bridge.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram
#print axioms BrandtBridge.Bridge.PencilGaps.pencilGram_card_negEigen_le_one
#print axioms BrandtBridge.Bridge.PencilGaps.cusp_hecke_contraction
#print axioms BrandtBridge.Bridge.PencilGaps.brandtTower
#print axioms BrandtBridge.Bridge.PencilGaps.brandt_coefficient_bound
