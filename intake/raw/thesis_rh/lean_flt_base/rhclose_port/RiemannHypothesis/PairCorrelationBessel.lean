/-
# PairCorrelationBessel — closing `KeyProposition`'s isolated Bessel hypothesis

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**What this file stands on.** `RiemannHypothesis/PairCorrelationKey.lean` (read in full,
1484 lines) — `PCKernel`, `K`, `master_inner`, `fFun`, `gFun`, `hFun`,
`fFun_eq_gFun_add_I_mul_hFun`, `R1 R2 SPos SNeg`, `IsConjInvariant`, `ι`, `genFun`,
`genRealization`, `genRealization_inner`, `J`, `eBasis`, `orthonormal_eBasis`, `alpha`,
`card_J_eq_finrank_W`, `eBasis_mem_W`, `exists_orthonormalBasis_of_finrank_eq`,
`keyProposition_holds_of`, `simpleReal_ge_of`; the file's own header names the SINGLE
remaining hypothesis (`hBessel`) this file discharges. `RiemannHypothesis/PairCorrelationFinite.lean`
(read in full, 864 lines) — `pairSum`, `K_even`, `K_conj`, `K_real_on_real`, `S`, `KeyProposition`.
Mathlib (searched under MATHEMATICAL names): `Mathlib/Analysis/InnerProductSpace/PiL2.lean` —
`OrthonormalBasis.sum_inner_mul_inner` (`∑ i, ⟪x, b i⟫ * ⟪b i, y⟫ = ⟪x, y⟫`, the BILINEAR
Parseval identity — no existing lemma of this exact bilinear shape anywhere in the sibling
`RiemannHypothesis`/`ClassicalRH`/`PrimeNumberTheoremAnd` trees or in the Sphere-Packing-Lean
corpus: `grep -ril "sum_inner_mul_inner\|bilinear.*parseval\|gram.*expansion"` over all three
trees returns no hits outside this file — confirmed absence, this file is the first use).
`Finset.single_le_sum` (drop-the-cross-terms step of Part B). No existing "tensor Bessel" /
"pair-sum Gram expansion" lemma exists anywhere in the corpus — confirmed absence by the
searches above; this file builds it from the primitives just named.

## The two-part plan

**Part A** (`pairSum_re_eq_gram`): with `c : ι Z → ℝ` the coefficient vector matching `alpha`'s
own weights (`m_x` on `R2`, `2m_z` on `SPos`-via-`g`, `1` on `R1`, `−2m_z` on `SPos`-via-`h`),
`(pairSum κ Z).re = ∑ a, ∑ b, c a * c b * ⟪v a, v b⟫ ^ 2` where `v := genRealization κ Z`. Proved
by reducing `pairSum`'s double sum over `Z.toEnumFinset` to a sum over `Z.toFinset` weighted by
`Z.count`, splitting `Z.toFinset` into `R1 ∪ R2 ∪ SPos ∪ SNeg`, and matching each of the three
block *shapes* (real–real, real–nonreal, nonreal–nonreal) against `master_inner` +
`fFun_eq_gFun_add_I_mul_hFun`-derived polynomial identities in the real inner products
`gg,hh,gh,hg := ⟪g_z,g_s⟫,⟪h_z,h_s⟫,⟪g_z,h_s⟫,⟪h_z,g_s⟫`:
* real–real: `K(x−x')^2 = ⟪v_x,v_x'⟫^2` directly (`master_inner` + `K_real_on_real`).
* real–nonreal (`x` real, `z` nonreal): `K(x−z)^2 + K(x−z̄)^2 = 2(xg^2 − xh^2)`,
  `xg := ⟪v_x,v_{g_z}⟫`, `xh := ⟪v_x,v_{h_z}⟫`.
* nonreal–nonreal (`z,s` nonreal): `K(z−s)^2+K(z−s̄)^2+K(z̄−s)^2+K(z̄−s̄)^2
  = 4(gg^2 − gh^2 − hg^2 + hh^2)`.

**Part B** (`sum_sq_le_gram_of_orthonormalBasis`): pure finite-dimensional algebra — for an
orthonormal family `e : J → E` spanning a submodule `M` (`|J| = finrank M`, exact Parseval) and
ANY finite family `v : A → E` with every `v a ∈ M` and any `c : A → ℝ`,
`∑ j, (∑ a, c a * ⟪e j, v a⟫^2)^2 ≤ ∑ a, ∑ b, c a * c b * ⟪v a, v b⟫^2`. Proved by expanding
`⟪v a, v b⟫ = ∑ j, ⟪v a, e j⟫ * ⟪e j, v b⟫` (bilinear Parseval), squaring, swapping sums to get
`∑ j, ∑ l, M j l ^ 2` with `M j l := ∑ a, c a * ⟪v a, e j⟫ * ⟪v a, e l⟫`, then dropping the
`j ≠ l` terms (each `≥ 0`) via `Finset.single_le_sum`, since `M j j = α j`.

Combining Part A + Part B (with `v := genRealization κ Z`, `e := eBasis κ Z`, `M := W κ Z`,
`c` as above, using `card_J_eq_finrank_W`, `eBasis_mem_W`, `genRealization_mem_W`, and
`alpha`'s definition unfolding to `∑ a, c a * ⟪e j, v a⟫^2` via `Fintype.sum_sum_type`) gives
`tensor_bessel`, discharging `keyProposition_holds_of`'s and `simpleReal_ge_of`'s hypothesis.
-/
import RiemannHypothesis.PairCorrelationKey

set_option maxHeartbeats 1000000

noncomputable section

namespace RiemannHypothesis.PairCorrelationKey

open RiemannHypothesis.PairCorrelationFinite MeasureTheory

/-! ## Part B — pure finite-dimensional Bessel-doubling algebra -/

/-- Pure combinatorics: reordering a rectangular 4-fold finite sum (the outer `A × A` block past
the inner `J × J` block), via one `Finset.sum_comm` on the paired-up product indices. -/
private theorem sum4_comm {A J : Type*} [Fintype A] [Fintype J] (G : A → A → J → J → ℝ) :
    ∑ a, ∑ a', ∑ j, ∑ l, G a a' j l = ∑ j, ∑ l, ∑ a, ∑ a', G a a' j l := by
  rw [show (∑ a, ∑ a', ∑ j, ∑ l, G a a' j l)
      = ∑ p : A × A, ∑ q : J × J, G p.1 p.2 q.1 q.2 from by
    rw [← Finset.sum_product' (f := fun a a' => ∑ j, ∑ l, G a a' j l)]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_product' (f := fun j l => G p.1 p.2 j l)]
    simp [Finset.univ_product_univ]]
  rw [show (∑ j, ∑ l, ∑ a, ∑ a', G a a' j l)
      = ∑ q : J × J, ∑ p : A × A, G p.1 p.2 q.1 q.2 from by
    rw [← Finset.sum_product' (f := fun j l => ∑ a, ∑ a', G a a' j l)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_product' (f := fun a a' => G a a' q.1 q.2)]
    simp [Finset.univ_product_univ]]
  exact Finset.sum_comm

/-- **Part B.** For an orthonormal family `e : J → E` spanning `M` exactly (`|J| = finrank M`),
and any finite family `v : A → E` landing in `M` with any real weights `c : A → ℝ`, the sum of
squares of the `c`-weighted diagonal Parseval coefficients is dominated by the `c`-weighted Gram
sum of squares. Pure finite-dimensional algebra (bilinear Parseval + expand + drop cross terms). -/
theorem sum_sq_le_gram_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Submodule ℝ E) [FiniteDimensional ℝ M] {J A : Type*} [Fintype J]
    [Fintype A] (e : J → E) (hmem : ∀ j, e j ∈ M) (he : Orthonormal ℝ e)
    (hcard : Fintype.card J = Module.finrank ℝ M) (v : A → E) (hvmem : ∀ a, v a ∈ M) (c : A → ℝ) :
    ∑ j, (∑ a, c a * (inner ℝ (e j) (v a) : ℝ) ^ 2) ^ 2
      ≤ ∑ a, ∑ b, c a * c b * (inner ℝ (v a) (v b) : ℝ) ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_finrank_eq M e hmem he hcard
  -- Bilinear Parseval, transported from `M` to `E` via `b`.
  have hbilin : ∀ a a', (inner ℝ (v a) (v a') : ℝ)
      = ∑ j, (inner ℝ (v a) (e j) : ℝ) * (inner ℝ (e j) (v a') : ℝ) := by
    intro a a'
    have key := b.sum_inner_mul_inner (⟨v a, hvmem a⟩ : M) (⟨v a', hvmem a'⟩ : M)
    have heqL : ∀ j, (inner ℝ (v a) (e j) : ℝ) = (inner ℝ (v a) ((b j : E)) : ℝ) := by
      intro j; rw [hb j]
    have heqR : ∀ j, (inner ℝ (e j) (v a') : ℝ) = (inner ℝ ((b j : E)) (v a') : ℝ) := by
      intro j; rw [hb j]
    simp_rw [heqL, heqR]
    exact key.symm
  -- Set `M j l := ∑ a, c a * ⟪v a, e j⟫ * ⟪v a, e l⟫`; diagonal `M j j = α j`.
  set T : J → A → ℝ := fun j a => (inner ℝ (v a) (e j) : ℝ) with hTdef
  have hTsymm : ∀ j a, (inner ℝ (e j) (v a) : ℝ) = T j a := by
    intro j a; rw [hTdef]; exact real_inner_comm (v a) (e j)
  set Mjl : J → J → ℝ := fun j l => ∑ a, c a * T j a * T l a with hMdef
  have hdiag : ∀ j, Mjl j j = ∑ a, c a * (inner ℝ (e j) (v a) : ℝ) ^ 2 := by
    intro j
    rw [hMdef]
    apply Finset.sum_congr rfl
    intro a _
    rw [hTsymm j a]
    ring
  have hgram : ∀ a a', (inner ℝ (v a) (v a') : ℝ) ^ 2
      = ∑ j, ∑ l, T j a * T j a' * (T l a * T l a') := by
    intro a a'
    rw [hbilin a a']
    have hfold : ∀ j, (inner ℝ (v a) (e j) : ℝ) * (inner ℝ (e j) (v a') : ℝ) = T j a * T j a' := by
      intro j; rw [hTsymm j a']
    rw [Finset.sum_congr rfl (fun j _ => hfold j), sq, Finset.sum_mul_sum]
  have hswap : ∑ a, ∑ a', c a * c a' * (inner ℝ (v a) (v a') : ℝ) ^ 2
      = ∑ j, ∑ l, Mjl j l ^ 2 := by
    have hstep : ∑ a, ∑ a', c a * c a' * (inner ℝ (v a) (v a') : ℝ) ^ 2
        = ∑ a, ∑ a', ∑ j, ∑ l, c a * c a' * (T j a * T j a' * (T l a * T l a')) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro a' _
      rw [hgram a a']
      simp_rw [Finset.mul_sum]
    rw [hstep, sum4_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    rw [hMdef, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    ring
  rw [hswap]
  calc ∑ j, (∑ a, c a * (inner ℝ (e j) (v a) : ℝ) ^ 2) ^ 2
      = ∑ j, Mjl j j ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; rw [hdiag j]
    _ ≤ ∑ j, ∑ l, Mjl j l ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.single_le_sum (fun l _ => sq_nonneg (Mjl j l)) (Finset.mem_univ j)

/-! ## Part A, §1 — the master `K`-expansion identities and the three block "shapes"

`fFun_conj_arg` records `f_z̄ = g_z − I·h_z` (the conjugate-argument form of
`fFun_eq_gFun_add_I_mul_hFun`, needed since `gFun (star z) = gFun z` and `hFun (star z) = −hFun z`
— proved directly from the definitions, not reused from `PairCorrelationKey`'s private
`conj_gFun`/`conj_hFun` which are stated for the OPPOSITE composition). `K_eq_zs_expand` /
`K_eq_zsbar_expand` are Lamzouri's `(2.10)`-style expansion of `K(z−s)` and `K(z−s̄)` into
`gg,hh,gh,hg`-integrals via `master_inner` + `f = g+ih`. `shape3_core` is the nonreal–nonreal
block identity, `shape2_core` the real–nonreal block, `shape1_core` the (trivial) real–real
block — see the file header for the exact polynomial identities. -/

theorem gFun_conj_arg (κ : PCKernel) (z : ℂ) (t : ℝ) :
    gFun κ ((starRingEnd ℂ) z) t = gFun κ z t := by
  unfold gFun; rw [Complex.conj_conj]; ring

theorem hFun_conj_arg (κ : PCKernel) (z : ℂ) (t : ℝ) :
    hFun κ ((starRingEnd ℂ) z) t = - hFun κ z t := by
  unfold hFun; rw [Complex.conj_conj]; ring

theorem fFun_conj_arg (κ : PCKernel) (z : ℂ) (t : ℝ) :
    fFun κ ((starRingEnd ℂ) z) t = gFun κ z t - Complex.I * hFun κ z t := by
  unfold gFun hFun; field_simp; ring

theorem K_eq_zs (κ : PCKernel) (z s : ℂ) :
    K κ (z - s) = ∫ t : ℝ, fFun κ z t * (starRingEnd ℂ) (fFun κ ((starRingEnd ℂ) s) t) := by
  rw [master_inner]; congr 1; rw [Complex.conj_conj]

/-- Lamzouri's `f = g+ih` expansion of `K(z−s)` (his `(2.10)`-style identity, generalized to
any `z s : ℂ` — no reality assumed on either). -/
theorem K_eq_zs_expand (κ : PCKernel) (z s : ℂ) :
    ((∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t))
        - (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
      + Complex.I * ((∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t))
          + (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t)))
      = K κ (z - s) := by
  rw [K_eq_zs]
  have hgg := gFun_conj_gFun_integrable' κ z s
  have hhh := hFun_conj_hFun_integrable' κ z s
  have hgh := gFun_conj_hFun_integrable κ z s
  have hhg := hFun_conj_gFun_integrable κ z s
  have e1 : (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t))
        - (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t))
      = ∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (gFun κ s t) - hFun κ z t * (starRingEnd ℂ) (hFun κ s t)) :=
    (integral_sub hgg hhh).symm
  have e2 : (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t))
        + (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t))
      = ∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (hFun κ s t) + hFun κ z t * (starRingEnd ℂ) (gFun κ s t)) :=
    (integral_add hgh hhg).symm
  have e3 : Complex.I * (∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (hFun κ s t) + hFun κ z t * (starRingEnd ℂ) (gFun κ s t)))
      = ∫ t : ℝ, Complex.I * (gFun κ z t * (starRingEnd ℂ) (hFun κ s t) + hFun κ z t * (starRingEnd ℂ) (gFun κ s t)) :=
    (integral_const_mul _ _).symm
  have e4 : (∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (gFun κ s t) - hFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
        + (∫ t : ℝ, Complex.I * (gFun κ z t * (starRingEnd ℂ) (hFun κ s t) + hFun κ z t * (starRingEnd ℂ) (gFun κ s t)))
      = ∫ t : ℝ, ((gFun κ z t * (starRingEnd ℂ) (gFun κ s t) - hFun κ z t * (starRingEnd ℂ) (hFun κ s t))
          + Complex.I * (gFun κ z t * (starRingEnd ℂ) (hFun κ s t) + hFun κ z t * (starRingEnd ℂ) (gFun κ s t))) :=
    (integral_add (hgg.sub hhh) (hgh.add hhg |>.const_mul _)).symm
  rw [e1, e2, e3, e4]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [fFun_eq_gFun_add_I_mul_hFun κ z t, fFun_conj_arg κ s t]
  rw [map_sub, map_mul, Complex.conj_I]
  linear_combination (-(hFun κ z t * (starRingEnd ℂ) (hFun κ s t))) * Complex.I_sq

/-- The companion expansion of `K(z−s̄)`. -/
theorem K_eq_zsbar_expand (κ : PCKernel) (z s : ℂ) :
    ((∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t))
        + (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
      + Complex.I * ((∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t))
          - (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
      = K κ (z - (starRingEnd ℂ) s) := by
  rw [← master_inner]
  have hgg := gFun_conj_gFun_integrable' κ z s
  have hhh := hFun_conj_hFun_integrable' κ z s
  have hgh := gFun_conj_hFun_integrable κ z s
  have hhg := hFun_conj_gFun_integrable κ z s
  have e1 : (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t))
        + (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t))
      = ∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (gFun κ s t) + hFun κ z t * (starRingEnd ℂ) (hFun κ s t)) :=
    (integral_add hgg hhh).symm
  have e2 : (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t))
        - (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t))
      = ∫ t : ℝ, (hFun κ z t * (starRingEnd ℂ) (gFun κ s t) - gFun κ z t * (starRingEnd ℂ) (hFun κ s t)) :=
    (integral_sub hhg hgh).symm
  have e3 : Complex.I * (∫ t : ℝ, (hFun κ z t * (starRingEnd ℂ) (gFun κ s t) - gFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
      = ∫ t : ℝ, Complex.I * (hFun κ z t * (starRingEnd ℂ) (gFun κ s t) - gFun κ z t * (starRingEnd ℂ) (hFun κ s t)) :=
    (integral_const_mul _ _).symm
  have e4 : (∫ t : ℝ, (gFun κ z t * (starRingEnd ℂ) (gFun κ s t) + hFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
        + (∫ t : ℝ, Complex.I * (hFun κ z t * (starRingEnd ℂ) (gFun κ s t) - gFun κ z t * (starRingEnd ℂ) (hFun κ s t)))
      = ∫ t : ℝ, ((gFun κ z t * (starRingEnd ℂ) (gFun κ s t) + hFun κ z t * (starRingEnd ℂ) (hFun κ s t))
          + Complex.I * (hFun κ z t * (starRingEnd ℂ) (gFun κ s t) - gFun κ z t * (starRingEnd ℂ) (hFun κ s t))) :=
    (integral_add (hgg.add hhh) (hhg.sub hgh |>.const_mul _)).symm
  rw [e1, e2, e3, e4]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [fFun_eq_gFun_add_I_mul_hFun κ z t, fFun_eq_gFun_add_I_mul_hFun κ s t]
  rw [map_add, map_mul, Complex.conj_I]
  linear_combination (hFun κ z t * (starRingEnd ℂ) (hFun κ s t)) * Complex.I_sq

/-- **The nonreal–nonreal block shape.** `gg^2 − gh^2 − hg^2 + hh^2 = [(K(z−s)^2).re +
(K(z−s̄)^2).re] / 2`, the polynomial identity behind Lamzouri's `ΣK(z−s)^2` reduction on a
conjugate-pair-times-conjugate-pair block. Derived by solving the 4-equation linear system
(`K_eq_zs_expand`/`K_eq_zsbar_expand` at `z` and at `z̄`, combined with `K_conj`/`K_even`'s
conjugate-pairing) for `gg,hh,gh,hg`'s real parts. -/
theorem shape3_core (κ : PCKernel) (z s : ℂ) :
    (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t)).re ^ 2
      - (∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t)).re ^ 2
      - (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t)).re ^ 2
      + (∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t)).re ^ 2
      = ((K κ (z - s) ^ 2).re + (K κ (z - (starRingEnd ℂ) s) ^ 2).re) / 2 := by
  set Igg := ∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (gFun κ s t) with hIggdef
  set Ihh := ∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (hFun κ s t) with hIhhdef
  set Igh := ∫ t : ℝ, gFun κ z t * (starRingEnd ℂ) (hFun κ s t) with hIghdef
  set Ihg := ∫ t : ℝ, hFun κ z t * (starRingEnd ℂ) (gFun κ s t) with hIhgdef
  have eq1 := K_eq_zs_expand κ z s
  have eq2 := K_eq_zsbar_expand κ z s
  have eq3 := K_eq_zs_expand κ ((starRingEnd ℂ) z) s
  have eq4 := K_eq_zsbar_expand κ ((starRingEnd ℂ) z) s
  have hggc : (∫ t : ℝ, gFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (gFun κ s t)) = Igg := by
    rw [hIggdef]; simp_rw [gFun_conj_arg]
  have hhhc : (∫ t : ℝ, hFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (hFun κ s t)) = -Ihh := by
    have hpt : (∫ t : ℝ, hFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (hFun κ s t))
        = ∫ t : ℝ, -(hFun κ z t * (starRingEnd ℂ) (hFun κ s t)) := by
      congr 1; funext t; rw [hFun_conj_arg]; ring
    rw [hpt, integral_neg, hIhhdef]
  have hghc : (∫ t : ℝ, gFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (hFun κ s t)) = Igh := by
    rw [hIghdef]; simp_rw [gFun_conj_arg]
  have hhgc : (∫ t : ℝ, hFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (gFun κ s t)) = -Ihg := by
    have hpt : (∫ t : ℝ, hFun κ ((starRingEnd ℂ) z) t * (starRingEnd ℂ) (gFun κ s t))
        = ∫ t : ℝ, -(hFun κ z t * (starRingEnd ℂ) (gFun κ s t)) := by
      congr 1; funext t; rw [hFun_conj_arg]; ring
    rw [hpt, integral_neg, hIhgdef]
  rw [hggc, hhhc, hghc, hhgc] at eq3 eq4
  have hconjzsbar : K κ ((starRingEnd ℂ) z - s) = (starRingEnd ℂ) (K κ (z - (starRingEnd ℂ) s)) := by
    rw [← K_conj]; congr 1; rw [map_sub, Complex.conj_conj]
  have hconjzs : K κ ((starRingEnd ℂ) z - (starRingEnd ℂ) s) = (starRingEnd ℂ) (K κ (z - s)) := by
    rw [← K_conj, map_sub]
  rw [hconjzsbar] at eq3
  rw [hconjzs] at eq4
  have hR1 : Igg - Ihh = ((K κ (z - s)).re : ℂ) := by
    have h2 : (2:ℂ) * (Igg - Ihh) = (2:ℂ) * ((K κ (z - s)).re : ℂ) := by
      rw [show (2:ℂ) * ((K κ (z-s)).re : ℂ) = ((2 * (K κ (z - s)).re : ℝ) : ℂ) from by push_cast; ring,
        ← Complex.add_conj (K κ (z - s))]
      linear_combination eq1 + eq4
    exact mul_left_cancel₀ (two_ne_zero) h2
  have hI1 : Igh + Ihg = ((K κ (z - s)).im : ℂ) := by
    have h2 : (2:ℂ) * Complex.I * (Igh + Ihg) = (2:ℂ) * Complex.I * ((K κ (z - s)).im : ℂ) := by
      rw [show (2:ℂ) * Complex.I * ((K κ (z-s)).im : ℂ) = ((2 * (K κ (z - s)).im : ℝ) : ℂ) * Complex.I from by
          push_cast; ring,
        ← Complex.sub_conj (K κ (z - s))]
      linear_combination eq1 - eq4
    have h2ne : (2:ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact mul_left_cancel₀ h2ne h2
  have hR2 : Igg + Ihh = ((K κ (z - (starRingEnd ℂ) s)).re : ℂ) := by
    have h2 : (2:ℂ) * (Igg + Ihh) = (2:ℂ) * ((K κ (z - (starRingEnd ℂ) s)).re : ℂ) := by
      rw [show (2:ℂ) * ((K κ (z - (starRingEnd ℂ) s)).re : ℂ)
          = ((2 * (K κ (z - (starRingEnd ℂ) s)).re : ℝ) : ℂ) from by push_cast; ring,
        ← Complex.add_conj (K κ (z - (starRingEnd ℂ) s))]
      linear_combination eq2 + eq3
    exact mul_left_cancel₀ (two_ne_zero) h2
  have hI2 : Ihg - Igh = ((K κ (z - (starRingEnd ℂ) s)).im : ℂ) := by
    have h2 : (2:ℂ) * Complex.I * (Ihg - Igh) = (2:ℂ) * Complex.I * ((K κ (z - (starRingEnd ℂ) s)).im : ℂ) := by
      rw [show (2:ℂ) * Complex.I * ((K κ (z - (starRingEnd ℂ) s)).im : ℂ)
          = ((2 * (K κ (z - (starRingEnd ℂ) s)).im : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        ← Complex.sub_conj (K κ (z - (starRingEnd ℂ) s))]
      linear_combination eq2 - eq3
    have h2ne : (2:ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact mul_left_cancel₀ h2ne h2
  have hR1re : Igg.re - Ihh.re = (K κ (z - s)).re := by
    have := congrArg Complex.re hR1; simpa using this
  have hI1re : Igh.re + Ihg.re = (K κ (z - s)).im := by
    have := congrArg Complex.re hI1; simpa using this
  have hR2re : Igg.re + Ihh.re = (K κ (z - (starRingEnd ℂ) s)).re := by
    have := congrArg Complex.re hR2; simpa using this
  have hI2re : Ihg.re - Igh.re = (K κ (z - (starRingEnd ℂ) s)).im := by
    have := congrArg Complex.re hI2; simpa using this
  have hKsq1 : (K κ (z - s) ^ 2).re = (K κ (z - s)).re ^ 2 - (K κ (z - s)).im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have hKsq2 : (K κ (z - (starRingEnd ℂ) s) ^ 2).re
      = (K κ (z - (starRingEnd ℂ) s)).re ^ 2 - (K κ (z - (starRingEnd ℂ) s)).im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have hggre : Igg.re = ((K κ (z - s)).re + (K κ (z - (starRingEnd ℂ) s)).re) / 2 := by linarith
  have hhhre : Ihh.re = ((K κ (z - (starRingEnd ℂ) s)).re - (K κ (z - s)).re) / 2 := by linarith
  have hghre : Igh.re = ((K κ (z - s)).im - (K κ (z - (starRingEnd ℂ) s)).im) / 2 := by linarith
  have hhgre : Ihg.re = ((K κ (z - s)).im + (K κ (z - (starRingEnd ℂ) s)).im) / 2 := by linarith
  rw [hKsq1, hKsq2, hggre, hhhre, hghre, hhgre]
  ring

theorem K_eq_pz_expand (κ : PCKernel) (p z : ℂ) :
    (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (gFun κ z t))
      + Complex.I * (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (hFun κ z t))
      = K κ (p - z) := by
  rw [show p - z = p - (starRingEnd ℂ) ((starRingEnd ℂ) z) from by rw [Complex.conj_conj],
    ← master_inner]
  simp_rw [fFun_conj_arg]
  have hfg := fFun_conj_gFun_integrable κ p z
  have hfh := fFun_conj_hFun_integrable κ p z
  have e0 : Complex.I * (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (hFun κ z t))
      = ∫ t : ℝ, Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t)) :=
    (integral_const_mul _ _).symm
  rw [e0]
  have e1 : (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (gFun κ z t))
        + (∫ t : ℝ, Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t)))
      = ∫ t : ℝ, (fFun κ p t * (starRingEnd ℂ) (gFun κ z t)
          + Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t))) :=
    (integral_add hfg (hfh.const_mul Complex.I)).symm
  rw [e1]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [map_sub, map_mul, Complex.conj_I]
  ring

theorem K_eq_pzbar_expand (κ : PCKernel) (p z : ℂ) :
    (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (gFun κ z t))
      - Complex.I * (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (hFun κ z t))
      = K κ (p - (starRingEnd ℂ) z) := by
  rw [← master_inner]
  have hfg := fFun_conj_gFun_integrable κ p z
  have hfh := fFun_conj_hFun_integrable κ p z
  have e0 : Complex.I * (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (hFun κ z t))
      = ∫ t : ℝ, Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t)) :=
    (integral_const_mul _ _).symm
  rw [e0]
  have e1 : (∫ t : ℝ, fFun κ p t * (starRingEnd ℂ) (gFun κ z t))
        - (∫ t : ℝ, Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t)))
      = ∫ t : ℝ, (fFun κ p t * (starRingEnd ℂ) (gFun κ z t)
          - Complex.I * (fFun κ p t * (starRingEnd ℂ) (hFun κ z t))) :=
    (integral_sub hfg (hfh.const_mul Complex.I)).symm
  rw [e1]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [fFun_eq_gFun_add_I_mul_hFun κ z t, map_add, map_mul, Complex.conj_I]
  ring

/-- **The real–nonreal block shape.** `xg^2 − xh^2 = (K(x−z)^2).re`, `x` real. -/
theorem shape2_core (κ : PCKernel) (x : ℝ) (z : ℂ) :
    (∫ t : ℝ, fFun κ (x:ℂ) t * (starRingEnd ℂ) (gFun κ z t)).re ^ 2
      - (∫ t : ℝ, fFun κ (x:ℂ) t * (starRingEnd ℂ) (hFun κ z t)).re ^ 2
      = (K κ ((x:ℂ) - z) ^ 2).re := by
  set Ipg := ∫ t : ℝ, fFun κ (x:ℂ) t * (starRingEnd ℂ) (gFun κ z t) with hIpgdef
  set Iph := ∫ t : ℝ, fFun κ (x:ℂ) t * (starRingEnd ℂ) (hFun κ z t) with hIphdef
  have eq1 := K_eq_pz_expand κ (x:ℂ) z
  have eq2 := K_eq_pzbar_expand κ (x:ℂ) z
  have hxconj : (starRingEnd ℂ) ((x:ℂ) - z) = (x:ℂ) - (starRingEnd ℂ) z := by
    rw [map_sub, Complex.conj_ofReal]
  have hKconj : K κ ((x:ℂ) - (starRingEnd ℂ) z) = (starRingEnd ℂ) (K κ ((x:ℂ) - z)) := by
    rw [← hxconj, K_conj]
  rw [hKconj] at eq2
  have hR : Ipg = ((K κ ((x:ℂ) - z)).re : ℂ) := by
    have h2 : (2:ℂ) * Ipg = (2:ℂ) * ((K κ ((x:ℂ) - z)).re : ℂ) := by
      rw [show (2:ℂ) * ((K κ ((x:ℂ) - z)).re : ℂ) = ((2 * (K κ ((x:ℂ) - z)).re : ℝ) : ℂ) from by
          push_cast; ring,
        ← Complex.add_conj (K κ ((x:ℂ) - z))]
      linear_combination eq1 + eq2
    exact mul_left_cancel₀ (two_ne_zero) h2
  have hI : Iph = ((K κ ((x:ℂ) - z)).im : ℂ) := by
    have h2 : (2:ℂ) * Complex.I * Iph = (2:ℂ) * Complex.I * ((K κ ((x:ℂ) - z)).im : ℂ) := by
      rw [show (2:ℂ) * Complex.I * ((K κ ((x:ℂ) - z)).im : ℂ)
          = ((2 * (K κ ((x:ℂ) - z)).im : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        ← Complex.sub_conj (K κ ((x:ℂ) - z))]
      linear_combination eq1 - eq2
    have h2ne : (2:ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    exact mul_left_cancel₀ h2ne h2
  have hRre : Ipg.re = (K κ ((x:ℂ) - z)).re := by rw [hR]; simp
  have hIre : Iph.re = (K κ ((x:ℂ) - z)).im := by rw [hI]; simp
  have hKsq : (K κ ((x:ℂ) - z) ^ 2).re
      = (K κ ((x:ℂ) - z)).re ^ 2 - (K κ ((x:ℂ) - z)).im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hRre, hIre, hKsq]

/-- **The real–real block shape.** `K(x−x')^2 = ⟪v_x,v_x'⟫^2` directly. -/
theorem shape1_core (κ : PCKernel) (x x' : ℝ) :
    (∫ t : ℝ, fFun κ (x:ℂ) t * (starRingEnd ℂ) (fFun κ (x':ℂ) t)).re ^ 2
      = (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re := by
  rw [master_inner, Complex.conj_ofReal]
  have him : (K κ ((x:ℂ) - (x':ℂ))).im = 0 := by
    have h := K_real_on_real κ (x - x')
    push_cast at h
    convert h using 2
  have hKsq : (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re
      = (K κ ((x:ℂ) - (x':ℂ))).re ^ 2 - (K κ ((x:ℂ) - (x':ℂ))).im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hKsq, him]; ring

/-! ## Part A, §2 — the coefficient vector and `alpha`'s Gram-diagonal form -/

/-- The coefficient vector matching `alpha`'s own weights: `m_x` on `R2`, `2m_z` on
`SPos`-via-`g`, `1` on `R1` (`= m_x` there since `R1` has `count = 1`), `−2m_z` on
`SPos`-via-`h`. -/
noncomputable def coefC (Z : Multiset ℂ) : ι Z → ℝ :=
  Sum.elim (fun x : ↥(R2 Z) => (Z.count (x : ℂ) : ℝ))
    (Sum.elim (fun z : ↥(SPos Z) => 2 * (Z.count (z : ℂ) : ℝ))
      (Sum.elim (fun x : ↥(R1 Z) => (1 : ℝ))
        (fun z : ↥(SPos Z) => -2 * (Z.count (z : ℂ) : ℝ))))

/-- **`alpha` is the `coefC`-weighted Gram diagonal.** Direct unfolding of `alpha` against
`Fintype.sum_sum_type` (twice, matching `ι Z`'s `R2 ⊕ SPos ⊕ R1 ⊕ SPos` structure). -/
theorem alpha_eq_sum_coefC (κ : PCKernel) (Z : Multiset ℂ) (j : J κ Z) :
    alpha κ Z j = ∑ a : ι Z, coefC Z a * (inner ℝ (eBasis κ Z j) (genRealization κ Z a)) ^ 2 := by
  unfold alpha coefC
  show _ = ∑ a : ↥(R2 Z) ⊕ ↥(SPos Z) ⊕ ↥(R1 Z) ⊕ ↥(SPos Z), _
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inR2, inSPosG, inR1, inSPosH,
    one_mul]
  rw [show (2:ℝ) * ∑ x : ↥(SPos Z), (Multiset.count (x : ℂ) Z : ℝ)
      * ((inner ℝ (eBasis κ Z j) (genRealization κ Z (Sum.inr (Sum.inl x))) : ℝ) ^ 2
        - (inner ℝ (eBasis κ Z j) (genRealization κ Z (Sum.inr (Sum.inr (Sum.inr x)))) : ℝ) ^ 2)
      = (∑ x : ↥(SPos Z), 2 * (Multiset.count (x : ℂ) Z : ℝ)
          * (inner ℝ (eBasis κ Z j) (genRealization κ Z (Sum.inr (Sum.inl x))) : ℝ) ^ 2)
        + (∑ x : ↥(SPos Z), -2 * (Multiset.count (x : ℂ) Z : ℝ)
          * (inner ℝ (eBasis κ Z j) (genRealization κ Z (Sum.inr (Sum.inr (Sum.inr x)))) : ℝ) ^ 2)
      from by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)]
  ring

/-! ## Part A, §3 — reindexing `pairSum`'s double sum -/

/-- Local re-derivation: `starRingEnd ℂ` is injective (private in `PairCorrelationKey`). -/
private theorem conj_injective_bessel : Function.Injective (starRingEnd ℂ) :=
  fun a b hab => by simpa using congrArg (starRingEnd ℂ) hab

/-- Local re-derivation: conjugation preserves multiplicities in a conjugation-invariant
multiset (private in `PairCorrelationKey`). -/
private theorem count_conj_eq_count_bessel {Z : Multiset ℂ} (hZ : IsConjInvariant Z) (z : ℂ) :
    Z.count ((starRingEnd ℂ) z) = Z.count z := by
  have h := Multiset.count_map_eq_count' (starRingEnd ℂ) Z conj_injective_bessel z
  unfold IsConjInvariant at hZ
  rwa [hZ] at h

/-- **Reindexing a sum over `SNeg`** to a sum over `SPos` via conjugation (the bijection
`SNeg Z ≃ SPos Z`, `z ↦ conj z`, with `Z`'s multiplicity carried along by `IsConjInvariant`). -/
theorem sum_SNeg_eq_sum_SPos_conj {M : Type*} [AddCommMonoid M] {Z : Multiset ℂ}
    (hZ : IsConjInvariant Z) (f : ℂ → M) :
    ∑ z ∈ SNeg Z, f z = ∑ z ∈ SPos Z, f ((starRingEnd ℂ) z) := by
  apply Finset.sum_nbij' (fun z => (starRingEnd ℂ) z) (fun z => (starRingEnd ℂ) z)
  · intro z hz
    simp only [SPos, SNeg, Finset.mem_filter, Multiset.mem_toFinset] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have hc : Z.count ((starRingEnd ℂ) z) = Z.count z := count_conj_eq_count_bessel hZ z
    have : 0 < Z.count z := Multiset.count_pos.mpr hz.1
    exact Multiset.count_pos.mp (hc ▸ this)
  · intro z hz
    simp only [SPos, SNeg, Finset.mem_filter, Multiset.mem_toFinset] at hz ⊢
    refine ⟨?_, by simpa using hz.2⟩
    have hc : Z.count ((starRingEnd ℂ) z) = Z.count z := count_conj_eq_count_bessel hZ z
    have : 0 < Z.count z := Multiset.count_pos.mpr hz.1
    exact Multiset.count_pos.mp (hc ▸ this)
  · intro z _; exact Complex.conj_conj z
  · intro z _; exact Complex.conj_conj z
  · intro z _; rw [Complex.conj_conj]

/-- **Collapsing `Z.toFinset` into `R1 ∪ R2 ∪ SPos` plus the `SPos`-via-conjugation copy of
`SNeg`.** The reindexing step at the heart of Part A: converts a sum over the RAW multiset
support into a sum over the *reduced* generator index set (matching `ι Z`'s own `R2 ⊕ SPos ⊕
R1 ⊕ SPos` shape, up to the `R1`/`R2` split handled separately). -/
theorem sum_toFinset_collapse {M : Type*} [AddCommMonoid M] {Z : Multiset ℂ}
    (hZ : IsConjInvariant Z) (f : ℂ → M) :
    ∑ z ∈ Z.toFinset, f z
      = ((∑ z ∈ R1 Z, f z) + (∑ z ∈ R2 Z, f z) + ∑ z ∈ SPos Z, f z)
        + ∑ z ∈ SPos Z, f ((starRingEnd ℂ) z) := by
  rw [toFinset_eq_union,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨R1_disjoint_SNeg Z, R2_disjoint_SNeg Z⟩,
        SPos_disjoint_SNeg Z⟩),
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨R1_disjoint_SPos Z, R2_disjoint_SPos Z⟩),
    Finset.sum_union (R1_disjoint_R2 Z),
    sum_SNeg_eq_sum_SPos_conj hZ f]

/-- The real elements of `Z`, `R2` before `R1` (matching `ι Z`'s own `R2 ⊕ ⋯ ⊕ R1 ⊕ ⋯` order). -/
noncomputable def RealZ (Z : Multiset ℂ) : Finset ℂ := R2 Z ∪ R1 Z

/-- **The two-block collapse**: `Z.toFinset` reduces to `RealZ` plus a *single* `SPos`-indexed
sum whose summand already combines the `z` and `conj z` contributions. This is the form that
matches the tensor-Bessel "shapes" directly (each shape lemma's LHS is already `f z + f (conj
z)`-shaped), avoiding the 16-way case split a naive 4-way collapse of both factors would need. -/
theorem sum_toFinset_collapse2 {M : Type*} [AddCommMonoid M] {Z : Multiset ℂ}
    (hZ : IsConjInvariant Z) (f : ℂ → M) :
    ∑ z ∈ Z.toFinset, f z
      = (∑ z ∈ RealZ Z, f z) + ∑ z ∈ SPos Z, (f z + f ((starRingEnd ℂ) z)) := by
  rw [sum_toFinset_collapse hZ f, Finset.sum_add_distrib, RealZ,
    Finset.sum_union (R1_disjoint_R2 Z).symm]
  abel

/-- **Splitting `RealZ` back into `R2 ⊕ R1` subtype sums**, matching `ι Z`'s own `R2`-before-`R1`
order for the final assembly against `Fintype.sum_sum_type`'s expansion. -/
theorem sum_RealZ_eq {M : Type*} [AddCommMonoid M] (Z : Multiset ℂ) (f : ℂ → M) :
    ∑ x ∈ RealZ Z, f x = (∑ x : ↥(R2 Z), f x) + ∑ x : ↥(R1 Z), f x := by
  rw [RealZ, Finset.sum_union (R1_disjoint_R2 Z).symm,
    ← Finset.sum_coe_sort (R2 Z) f, ← Finset.sum_coe_sort (R1 Z) f]

/-- **`pairSum`'s double sum over `Z.toEnumFinset`, regrouped over `Z.toFinset` with
`Z.count`-weighting.** The value of `K(z-s)^2` depends only on the multiset VALUES, not the
enumeration index, so grouping by value (via `Finset.sum_fiberwise_of_maps_to` +
`Multiset.toEnumFinset_filter_eq`) turns the `|Z|²`-term index sum into the `|Z.toFinset|²`-term
value sum, weighted by `count z · count s`. -/
theorem sum_toEnumFinset_eq_sum_toFinset_smul {M : Type*} [AddCommMonoid M] (m : Multiset ℂ)
    (f : ℂ → M) :
    ∑ p ∈ m.toEnumFinset, f p.1 = ∑ z ∈ m.toFinset, (m.count z) • f z := by
  have hstep : ∑ z ∈ m.toFinset, ∑ p ∈ m.toEnumFinset.filter (fun p => p.1 = z), f p.1
      = ∑ p ∈ m.toEnumFinset, f p.1 := by
    apply Finset.sum_fiberwise_of_maps_to
    intro p hp
    rw [← Multiset.image_toEnumFinset_fst]
    exact Finset.mem_image_of_mem _ hp
  rw [← hstep]
  apply Finset.sum_congr rfl
  intro z _
  rw [Multiset.toEnumFinset_filter_eq, Finset.sum_product' (f := fun (x : ℂ) (_ : ℕ) => f x)]
  simp [Finset.sum_const, Finset.card_range]

/-- **`pairSum` as a `Z.toFinset × Z.toFinset` double sum.** -/
theorem pairSum_eq_toFinset_sum (κ : PCKernel) (Z : Multiset ℂ) :
    pairSum κ Z = ∑ z ∈ Z.toFinset, ∑ s ∈ Z.toFinset,
      (Z.count z : ℂ) * (Z.count s : ℂ) * K κ (z - s) ^ 2 := by
  unfold pairSum
  have hinner : ∀ p : ℂ × ℕ, ∑ q ∈ Z.toEnumFinset, K κ (p.1 - q.1) ^ 2
      = ∑ s ∈ Z.toFinset, (Z.count s) • K κ (p.1 - s) ^ 2 :=
    fun p => sum_toEnumFinset_eq_sum_toFinset_smul Z (fun s => K κ (p.1 - s) ^ 2)
  simp_rw [hinner]
  rw [sum_toEnumFinset_eq_sum_toFinset_smul Z
    (fun z => ∑ s ∈ Z.toFinset, (Z.count s) • K κ (z - s) ^ 2)]
  apply Finset.sum_congr rfl
  intro z _
  rw [nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [nsmul_eq_mul]
  ring

/-- **`(pairSum κ Z).re` as a real `Z.toFinset × Z.toFinset` double sum.** -/
theorem pairSum_re_eq_toFinset_sum (κ : PCKernel) (Z : Multiset ℂ) :
    (pairSum κ Z).re = ∑ z ∈ Z.toFinset, ∑ s ∈ Z.toFinset,
      (Z.count z : ℝ) * (Z.count s : ℝ) * (K κ (z - s) ^ 2).re := by
  rw [pairSum_eq_toFinset_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [show (Z.count z : ℂ) * (Z.count s : ℂ) * K κ (z - s) ^ 2
      = (((Z.count z : ℝ) * (Z.count s : ℝ) : ℝ) : ℂ) * K κ (z - s) ^ 2 from by push_cast; ring,
    Complex.re_ofReal_mul]

/-! ## Part A, §4 — the four general "cell" identities -/

/-- **RR cell**: real–real, general (works for any pair of `ι Z`-indices realizing `fFun` at
real points `x, x'` with `coefC`-weight the point's own `Z.count`). -/
theorem cell_RR (κ : PCKernel) (Z : Multiset ℂ) (x x' : ℝ) (w w' : ℝ) (a b : ι Z)
    (hgena : genFun κ Z a = fFun κ (x : ℂ)) (hgenb : genFun κ Z b = fFun κ (x' : ℂ))
    (hcoefa : coefC Z a = w) (hcoefb : coefC Z b = w') :
    w * w' * (K κ ((x : ℂ) - (x' : ℂ)) ^ 2).re
      = coefC Z a * coefC Z b *
        (inner ℝ (genRealization κ Z a) (genRealization κ Z b) : ℝ) ^ 2 := by
  have hinner : (inner ℝ (genRealization κ Z a) (genRealization κ Z b) : ℝ)
      = (∫ t : ℝ, fFun κ (x : ℂ) t * (starRingEnd ℂ) (fFun κ (x' : ℂ) t)).re := by
    rw [genRealization_inner, hgena, hgenb]
  rw [hinner, hcoefa, hcoefb, shape1_core]

/-- **RN cell**: real–nonreal, general (`a` realizes `fFun` at a real point `x`; `s : ↥(SPos Z)`
is the conjugate-pair representative). -/
theorem cell_RN (κ : PCKernel) (Z : Multiset ℂ) (x : ℝ) (w : ℝ) (s : ↥(SPos Z)) (a : ι Z)
    (hgen : genFun κ Z a = fFun κ (x : ℂ)) (hcoef : coefC Z a = w) :
    w * (Multiset.count (s : ℂ) Z : ℝ) *
      ((K κ ((x : ℂ) - (s : ℂ)) ^ 2).re + (K κ ((x : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re)
      = coefC Z a * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z a * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2 := by
  have hginner : (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosG Z s)) : ℝ)
      = (∫ t : ℝ, fFun κ (x : ℂ) t * (starRingEnd ℂ) (gFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, hgen, genFun_inSPosG]
  have hhinner : (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosH Z s)) : ℝ)
      = (∫ t : ℝ, fFun κ (x : ℂ) t * (starRingEnd ℂ) (hFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, hgen, genFun_inSPosH]
  rw [hginner, hhinner, hcoef, show coefC Z (inSPosG Z s) = 2 * (Multiset.count (s : ℂ) Z : ℝ) from rfl,
    show coefC Z (inSPosH Z s) = -2 * (Multiset.count (s : ℂ) Z : ℝ) from rfl]
  have hshape := shape2_core κ x (s : ℂ)
  have hKconjeq : (K κ ((x : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re = (K κ ((x : ℂ) - (s : ℂ)) ^ 2).re := by
    have hxconj : (starRingEnd ℂ) ((x : ℂ) - (s : ℂ)) = (x : ℂ) - (starRingEnd ℂ) (s : ℂ) := by
      rw [map_sub, Complex.conj_ofReal]
    have hKconj : K κ ((x : ℂ) - (starRingEnd ℂ) (s : ℂ)) = (starRingEnd ℂ) (K κ ((x : ℂ) - (s : ℂ))) := by
      rw [← hxconj, K_conj]
    rw [hKconj, ← map_pow, Complex.conj_re]
  rw [hKconjeq, ← hshape]
  ring

/-- **NR cell**: nonreal–real, general (`x : ↥(SPos Z)`; `b` realizes `fFun` at a real point
`s`). -/
theorem cell_NR (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(SPos Z)) (s : ℝ) (w : ℝ) (b : ι Z)
    (hgen : genFun κ Z b = fFun κ (s : ℂ)) (hcoef : coefC Z b = w) :
    (Multiset.count (x : ℂ) Z : ℝ) * w *
      ((K κ ((x : ℂ) - (s : ℂ)) ^ 2).re + (K κ ((starRingEnd ℂ) (x : ℂ) - (s : ℂ)) ^ 2).re)
      = coefC Z (inSPosG Z x) * coefC Z b *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z b) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z b *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z b) : ℝ) ^ 2 := by
  have hginner : (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z b) : ℝ)
      = (∫ t : ℝ, fFun κ (s : ℂ) t * (starRingEnd ℂ) (gFun κ (x : ℂ) t)).re := by
    rw [← real_inner_comm, genRealization_inner, hgen, genFun_inSPosG]
  have hhinner : (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z b) : ℝ)
      = (∫ t : ℝ, fFun κ (s : ℂ) t * (starRingEnd ℂ) (hFun κ (x : ℂ) t)).re := by
    rw [← real_inner_comm, genRealization_inner, hgen, genFun_inSPosH]
  rw [hginner, hhinner, hcoef, show coefC Z (inSPosG Z x) = 2 * (Multiset.count (x : ℂ) Z : ℝ) from rfl,
    show coefC Z (inSPosH Z x) = -2 * (Multiset.count (x : ℂ) Z : ℝ) from rfl]
  have hshape := shape2_core κ s (x : ℂ)
  have hKeven1 : (K κ ((x : ℂ) - (s : ℂ)) ^ 2).re = (K κ ((s : ℂ) - (x : ℂ)) ^ 2).re := by
    rw [show (x : ℂ) - (s : ℂ) = -((s : ℂ) - (x : ℂ)) from by ring, K_even]
  have hKconjeq : (K κ ((starRingEnd ℂ) (x : ℂ) - (s : ℂ)) ^ 2).re = (K κ ((x : ℂ) - (s : ℂ)) ^ 2).re := by
    have hconjeq : (starRingEnd ℂ) ((x : ℂ) - (s : ℂ)) = (starRingEnd ℂ) (x : ℂ) - (s : ℂ) := by
      rw [map_sub, Complex.conj_ofReal]
    have hKconj : K κ ((starRingEnd ℂ) (x : ℂ) - (s : ℂ)) = (starRingEnd ℂ) (K κ ((x : ℂ) - (s : ℂ))) := by
      rw [← hconjeq, K_conj]
    rw [hKconj, ← map_pow, Complex.conj_re]
  rw [hKeven1, hKconjeq, hKeven1, ← hshape]
  ring

/-- **NN cell**: nonreal–nonreal, general (`z s : ↥(SPos Z)`, the four `K`-terms summed against
the four `SPosG/SPosH` Gram cells). -/
theorem cell_NN (κ : PCKernel) (Z : Multiset ℂ) (z s : ↥(SPos Z)) :
    (Multiset.count (z : ℂ) Z : ℝ) * (Multiset.count (s : ℂ) Z : ℝ) *
      ((K κ ((z : ℂ) - (s : ℂ)) ^ 2).re + (K κ ((z : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re
        + (K κ ((starRingEnd ℂ) (z : ℂ) - (s : ℂ)) ^ 2).re
        + (K κ ((starRingEnd ℂ) (z : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re)
      = coefC Z (inSPosG Z z) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z z)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inSPosG Z z) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z z)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z z) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z z)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z z) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z z)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2 := by
  have hgg : (inner ℝ (genRealization κ Z (inSPosG Z z)) (genRealization κ Z (inSPosG Z s)) : ℝ)
      = (∫ t : ℝ, gFun κ (z : ℂ) t * (starRingEnd ℂ) (gFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, genFun_inSPosG, genFun_inSPosG]
  have hgh : (inner ℝ (genRealization κ Z (inSPosG Z z)) (genRealization κ Z (inSPosH Z s)) : ℝ)
      = (∫ t : ℝ, gFun κ (z : ℂ) t * (starRingEnd ℂ) (hFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, genFun_inSPosG, genFun_inSPosH]
  have hhg : (inner ℝ (genRealization κ Z (inSPosH Z z)) (genRealization κ Z (inSPosG Z s)) : ℝ)
      = (∫ t : ℝ, hFun κ (z : ℂ) t * (starRingEnd ℂ) (gFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, genFun_inSPosH, genFun_inSPosG]
  have hhh : (inner ℝ (genRealization κ Z (inSPosH Z z)) (genRealization κ Z (inSPosH Z s)) : ℝ)
      = (∫ t : ℝ, hFun κ (z : ℂ) t * (starRingEnd ℂ) (hFun κ (s : ℂ) t)).re := by
    rw [genRealization_inner, genFun_inSPosH, genFun_inSPosH]
  rw [hgg, hgh, hhg, hhh, show coefC Z (inSPosG Z z) = 2 * (Multiset.count (z : ℂ) Z : ℝ) from rfl,
    show coefC Z (inSPosH Z z) = -2 * (Multiset.count (z : ℂ) Z : ℝ) from rfl,
    show coefC Z (inSPosG Z s) = 2 * (Multiset.count (s : ℂ) Z : ℝ) from rfl,
    show coefC Z (inSPosH Z s) = -2 * (Multiset.count (s : ℂ) Z : ℝ) from rfl]
  have hshape := shape3_core κ (z : ℂ) (s : ℂ)
  have hKe1 : (K κ ((starRingEnd ℂ) (z : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re
      = (K κ ((z : ℂ) - (s : ℂ)) ^ 2).re := by
    have hc : K κ ((starRingEnd ℂ) (z : ℂ) - (starRingEnd ℂ) (s : ℂ))
        = (starRingEnd ℂ) (K κ ((z : ℂ) - (s : ℂ))) := by
      rw [← K_conj, map_sub]
    rw [hc, ← map_pow, Complex.conj_re]
  have hKe2 : (K κ ((starRingEnd ℂ) (z : ℂ) - (s : ℂ)) ^ 2).re
      = (K κ ((z : ℂ) - (starRingEnd ℂ) (s : ℂ)) ^ 2).re := by
    have hc : K κ ((starRingEnd ℂ) (z : ℂ) - (s : ℂ))
        = (starRingEnd ℂ) (K κ ((z : ℂ) - (starRingEnd ℂ) (s : ℂ))) := by
      rw [← K_conj]; congr 1; rw [map_sub, Complex.conj_conj]
    rw [hc, ← map_pow, Complex.conj_re]
  rw [hKe1, hKe2]
  linear_combination (-4 * (Multiset.count (z : ℂ) Z : ℝ) * (Multiset.count (s : ℂ) Z : ℝ)) * hshape

/-! ## Part A, §5 — real-casting wrappers, for applying the cells directly to `R1`/`R2` elements
without needing to name the "real value" argument by hand -/

/-- `coefC` on `R1`'s embedding is `1`, which equals `Z.count` there since `R1` is exactly the
multiplicity-one real elements. -/
theorem coefC_R1_eq (Z : Multiset ℂ) (x : ↥(R1 Z)) :
    coefC Z (inR1 Z x) = (Multiset.count (x : ℂ) Z : ℝ) := by
  rw [show coefC Z (inR1 Z x) = 1 from rfl]
  exact_mod_cast (mem_R1_count Z x.2).symm

/-- **RR cell, cast**: `cell_RR` with the real arguments supplied as `ℂ` points with `im = 0`,
avoiding the `x.re`-repacking boilerplate at each of the four `R1`/`R2` call sites below. -/
theorem cell_RR_cast (κ : PCKernel) (Z : Multiset ℂ) (x x' : ℂ) (hxim : x.im = 0)
    (hx'im : x'.im = 0) (w w' : ℝ) (a b : ι Z)
    (hgena : genFun κ Z a = fFun κ x) (hgenb : genFun κ Z b = fFun κ x')
    (hcoefa : coefC Z a = w) (hcoefb : coefC Z b = w') :
    w * w' * (K κ (x - x') ^ 2).re
      = coefC Z a * coefC Z b *
        (inner ℝ (genRealization κ Z a) (genRealization κ Z b) : ℝ) ^ 2 := by
  have hxeq : x = ((x.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hxim]
  have hx'eq : x' = ((x'.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hx'im]
  have step := cell_RR κ Z x.re x'.re w w' a b
    (by rw [hgena]; congr 1) (by rw [hgenb]; congr 1) hcoefa hcoefb
  rwa [show (((x.re : ℝ) : ℂ)) - (((x'.re : ℝ) : ℂ)) = x - x' from by rw [← hxeq, ← hx'eq]] at step

/-- **RN cell, cast**. -/
theorem cell_RN_cast (κ : PCKernel) (Z : Multiset ℂ) (x : ℂ) (hxim : x.im = 0) (w : ℝ)
    (s : ↥(SPos Z)) (a : ι Z) (hgen : genFun κ Z a = fFun κ x) (hcoef : coefC Z a = w) :
    w * (Multiset.count (s : ℂ) Z : ℝ) *
      ((K κ (x - (s : ℂ)) ^ 2).re + (K κ (x - (starRingEnd ℂ) (s : ℂ)) ^ 2).re)
      = coefC Z a * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z a * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z a) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2 := by
  have hxeq : x = ((x.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hxim]
  have step := cell_RN κ Z x.re w s a (by rw [hgen]; congr 1) hcoef
  rwa [← hxeq] at step

/-- **NR cell, cast**. -/
theorem cell_NR_cast (κ : PCKernel) (Z : Multiset ℂ) (x : ↥(SPos Z)) (s : ℂ) (hsim : s.im = 0)
    (w : ℝ) (b : ι Z) (hgen : genFun κ Z b = fFun κ s) (hcoef : coefC Z b = w) :
    (Multiset.count (x : ℂ) Z : ℝ) * w *
      ((K κ ((x : ℂ) - s) ^ 2).re + (K κ ((starRingEnd ℂ) (x : ℂ) - s) ^ 2).re)
      = coefC Z (inSPosG Z x) * coefC Z b *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z b) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z b *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z b) : ℝ) ^ 2 := by
  have hseq : s = ((s.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hsim]
  have step := cell_NR κ Z x s.re w b (by rw [hgen]; congr 1) hcoef
  rwa [← hseq] at step

theorem pairSum_re_eq_gram (κ : PCKernel) (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    (pairSum κ Z).re = ∑ a : ι Z, ∑ b : ι Z, coefC Z a * coefC Z b *
      (inner ℝ (genRealization κ Z a) (genRealization κ Z b) : ℝ) ^ 2 := by
  rw [pairSum_re_eq_toFinset_sum]
  rw [sum_toFinset_collapse2 hZ
    (fun z => ∑ s ∈ Z.toFinset, (Z.count z : ℝ) * (Z.count s : ℝ) * (K κ (z - s) ^ 2).re)]
  simp only [sum_toFinset_collapse2 hZ]
  simp only [count_conj_eq_count_bessel hZ]
  simp only [Finset.sum_add_distrib]
  have hRR : (∑ x ∈ RealZ Z, ∑ s ∈ RealZ Z,
      (Multiset.count x Z : ℝ) * (Multiset.count s Z : ℝ) * (K κ (x - s) ^ 2).re)
      = (∑ x : ↥(R2 Z), ∑ x' : ↥(R2 Z), coefC Z (inR2 Z x) * coefC Z (inR2 Z x') *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R2 Z), ∑ x' : ↥(R1 Z), coefC Z (inR2 Z x) * coefC Z (inR1 Z x') *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R1 Z), ∑ x' : ↥(R2 Z), coefC Z (inR1 Z x) * coefC Z (inR2 Z x') *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R1 Z), ∑ x' : ↥(R1 Z), coefC Z (inR1 Z x) * coefC Z (inR1 Z x') *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2) := by
    simp only [sum_RealZ_eq, Finset.sum_add_distrib]
    have h1 : ∑ x : ↥(R2 Z), ∑ x' : ↥(R2 Z),
        (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x':ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re
        = ∑ x : ↥(R2 Z), ∑ x' : ↥(R2 Z), coefC Z (inR2 Z x) * coefC Z (inR2 Z x') *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        cell_RR_cast κ Z (x:ℂ) (x':ℂ) (((Finset.mem_filter.mp x.2).2).1)
          (((Finset.mem_filter.mp x'.2).2).1) _ _ (inR2 Z x) (inR2 Z x') rfl rfl rfl rfl))
    have h2 : ∑ x : ↥(R2 Z), ∑ x' : ↥(R1 Z),
        (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x':ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re
        = ∑ x : ↥(R2 Z), ∑ x' : ↥(R1 Z), coefC Z (inR2 Z x) * coefC Z (inR1 Z x') *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        cell_RR_cast κ Z (x:ℂ) (x':ℂ) (((Finset.mem_filter.mp x.2).2).1)
          (((Finset.mem_filter.mp x'.2).2).1) _ _ (inR2 Z x) (inR1 Z x') rfl rfl rfl (coefC_R1_eq Z x')))
    have h3 : ∑ x : ↥(R1 Z), ∑ x' : ↥(R2 Z),
        (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x':ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re
        = ∑ x : ↥(R1 Z), ∑ x' : ↥(R2 Z), coefC Z (inR1 Z x) * coefC Z (inR2 Z x') *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        cell_RR_cast κ Z (x:ℂ) (x':ℂ) (((Finset.mem_filter.mp x.2).2).1)
          (((Finset.mem_filter.mp x'.2).2).1) _ _ (inR1 Z x) (inR2 Z x') rfl rfl (coefC_R1_eq Z x) rfl))
    have h4 : ∑ x : ↥(R1 Z), ∑ x' : ↥(R1 Z),
        (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x':ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x':ℂ)) ^ 2).re
        = ∑ x : ↥(R1 Z), ∑ x' : ↥(R1 Z), coefC Z (inR1 Z x) * coefC Z (inR1 Z x') *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2 :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        cell_RR_cast κ Z (x:ℂ) (x':ℂ) (((Finset.mem_filter.mp x.2).2).1)
          (((Finset.mem_filter.mp x'.2).2).1) _ _ (inR1 Z x) (inR1 Z x') rfl rfl (coefC_R1_eq Z x)
          (coefC_R1_eq Z x')))
    rw [h1, h2, h3, h4]
    abel
  have hRN : (∑ x ∈ RealZ Z, ∑ x_1 ∈ SPos Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ (x - x_1) ^ 2).re)
      + (∑ x ∈ RealZ Z, ∑ x_1 ∈ SPos Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ (x - (starRingEnd ℂ) x_1) ^ 2).re)
      = (∑ x : ↥(R2 Z), ∑ s : ↥(SPos Z), (coefC Z (inR2 Z x) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inR2 Z x) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2))
        + (∑ x : ↥(R1 Z), ∑ s : ↥(SPos Z), (coefC Z (inR1 Z x) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inR1 Z x) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    simp only [sum_RealZ_eq, ← Finset.sum_coe_sort (SPos Z)]
    have h1 : ∑ x : ↥(R2 Z), ∑ x_1 : ↥(SPos Z),
        ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
          + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((x:ℂ) - (starRingEnd ℂ) (x_1:ℂ)) ^ 2).re)
        = ∑ x : ↥(R2 Z), ∑ s : ↥(SPos Z), (coefC Z (inR2 Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inR2 Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
        rw [show (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re
            = (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) *
                ((K κ ((x:ℂ) - (s:ℂ)) ^ 2).re + (K κ ((x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re) from by ring]
        exact cell_RN_cast κ Z (x:ℂ) (((Finset.mem_filter.mp x.2).2).1) _ s (inR2 Z x) rfl rfl))
    have h2 : ∑ x : ↥(R1 Z), ∑ x_1 : ↥(SPos Z),
        ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
          + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((x:ℂ) - (starRingEnd ℂ) (x_1:ℂ)) ^ 2).re)
        = ∑ x : ↥(R1 Z), ∑ s : ↥(SPos Z), (coefC Z (inR1 Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inR1 Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
        rw [show (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re
            = (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) *
                ((K κ ((x:ℂ) - (s:ℂ)) ^ 2).re + (K κ ((x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re) from by ring]
        exact cell_RN_cast κ Z (x:ℂ) (((Finset.mem_filter.mp x.2).2).1) _ s (inR1 Z x)
          rfl (coefC_R1_eq Z x)))
    rw [h1, h2]
  have hNR : (∑ x ∈ SPos Z, ∑ s ∈ RealZ Z,
        (Multiset.count x Z : ℝ) * (Multiset.count s Z : ℝ) * (K κ (x - s) ^ 2).re)
      + (∑ x ∈ SPos Z, ∑ x_1 ∈ RealZ Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ ((starRingEnd ℂ) x - x_1) ^ 2).re)
      = (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (coefC Z (inSPosG Z x) * coefC Z (inR2 Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z (inR2 Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2))
        + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (coefC Z (inSPosG Z x) * coefC Z (inR1 Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z (inR1 Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2)) := by
    have hsplit4 : (∑ x ∈ SPos Z, ∑ s ∈ RealZ Z,
        (Multiset.count x Z : ℝ) * (Multiset.count s Z : ℝ) * (K κ (x - s) ^ 2).re)
        = (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re) := by
      simp only [sum_RealZ_eq, ← Finset.sum_coe_sort (SPos Z), Finset.sum_add_distrib]
    have hsplit7 : (∑ x ∈ SPos Z, ∑ x_1 ∈ RealZ Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ ((starRingEnd ℂ) x - x_1) ^ 2).re)
        = (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re) := by
      simp only [sum_RealZ_eq, ← Finset.sum_coe_sort (SPos Z), Finset.sum_add_distrib]
    rw [hsplit4, hsplit7]
    have hmerge2 : (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z),
          (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
        + (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re)
        = ∑ x : ↥(SPos Z), ∑ x_1 : ↥(R2 Z),
            ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
              + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
                  * (K κ ((starRingEnd ℂ) (x:ℂ) - (x_1:ℂ)) ^ 2).re) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => (Finset.sum_add_distrib).symm)
    have hmerge1 : (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z),
          (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
        + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re)
        = ∑ x : ↥(SPos Z), ∑ x_1 : ↥(R1 Z),
            ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
              + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
                  * (K κ ((starRingEnd ℂ) (x:ℂ) - (x_1:ℂ)) ^ 2).re) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => (Finset.sum_add_distrib).symm)
    rw [show (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
          + ((∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re))
        = (∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z),
              (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + ∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z),
              (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + ∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re) from by abel]
    rw [hmerge2, hmerge1]
    have h1 : ∑ x : ↥(SPos Z), ∑ x_1 : ↥(R2 Z),
        ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
          + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (x_1:ℂ)) ^ 2).re)
        = ∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (coefC Z (inSPosG Z x) * coefC Z (inR2 Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inR2 Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
        rw [show (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re
            = (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) *
                ((K κ ((x:ℂ) - (s:ℂ)) ^ 2).re + (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re) from by ring]
        exact cell_NR_cast κ Z x (s:ℂ) (((Finset.mem_filter.mp s.2).2).1) _ (inR2 Z s) rfl rfl))
    have h2 : ∑ x : ↥(SPos Z), ∑ x_1 : ↥(R1 Z),
        ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (x_1:ℂ)) ^ 2).re
          + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (x_1:ℂ)) ^ 2).re)
        = ∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (coefC Z (inSPosG Z x) * coefC Z (inR1 Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inR1 Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
        rw [show (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re
            + (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ)
                * (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re
            = (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) *
                ((K κ ((x:ℂ) - (s:ℂ)) ^ 2).re + (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re) from by ring]
        exact cell_NR_cast κ Z x (s:ℂ) (((Finset.mem_filter.mp s.2).2).1) _ (inR1 Z s)
          rfl (coefC_R1_eq Z s)))
    rw [h1, h2]
  have hNN : (∑ x ∈ SPos Z, ∑ s ∈ SPos Z,
        (Multiset.count x Z : ℝ) * (Multiset.count s Z : ℝ) * (K κ (x - s) ^ 2).re)
      + (∑ x ∈ SPos Z, ∑ x_1 ∈ SPos Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ (x - (starRingEnd ℂ) x_1) ^ 2).re)
      + ((∑ x ∈ SPos Z, ∑ x_1 ∈ SPos Z,
        (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ) * (K κ ((starRingEnd ℂ) x - x_1) ^ 2).re)
        + (∑ x ∈ SPos Z, ∑ x_1 ∈ SPos Z, (Multiset.count x Z : ℝ) * (Multiset.count x_1 Z : ℝ)
            * (K κ ((starRingEnd ℂ) x - (starRingEnd ℂ) x_1) ^ 2).re))
      = ∑ x : ↥(SPos Z), ∑ s : ↥(SPos Z), (coefC Z (inSPosG Z x) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inSPosG Z x) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z (inSPosG Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
        + coefC Z (inSPosH Z x) * coefC Z (inSPosH Z s) *
          (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2) := by
    simp only [← Finset.sum_coe_sort (SPos Z)]
    rw [show (∑ x : ↥(SPos Z), ∑ s : ↥(SPos Z),
            (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) * (K κ ((x:ℂ) - (s:ℂ)) ^ 2).re)
          + (∑ x : ↥(SPos Z), ∑ x_1 : ↥(SPos Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((x:ℂ) - (starRingEnd ℂ) (x_1:ℂ)) ^ 2).re)
          + ((∑ x : ↥(SPos Z), ∑ x_1 : ↥(SPos Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
              * (K κ ((starRingEnd ℂ) (x:ℂ) - (x_1:ℂ)) ^ 2).re)
            + (∑ x : ↥(SPos Z), ∑ x_1 : ↥(SPos Z), (Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (x_1:ℂ) Z : ℝ)
                * (K κ ((starRingEnd ℂ) (x:ℂ) - (starRingEnd ℂ) (x_1:ℂ)) ^ 2).re))
        = ∑ x : ↥(SPos Z), ∑ s : ↥(SPos Z),
            ((Multiset.count (x:ℂ) Z : ℝ) * (Multiset.count (s:ℂ) Z : ℝ) *
              ((K κ ((x:ℂ) - (s:ℂ)) ^ 2).re + (K κ ((x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re
                + (K κ ((starRingEnd ℂ) (x:ℂ) - (s:ℂ)) ^ 2).re
                + (K κ ((starRingEnd ℂ) (x:ℂ) - (starRingEnd ℂ) (s:ℂ)) ^ 2).re)) from by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => by ring)]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => cell_NN κ Z x s))
  have hRHS : (∑ a : ι Z, ∑ b : ι Z, coefC Z a * coefC Z b *
      (inner ℝ (genRealization κ Z a) (genRealization κ Z b) : ℝ) ^ 2)
      = (∑ x : ↥(R2 Z), ∑ x' : ↥(R2 Z), coefC Z (inR2 Z x) * coefC Z (inR2 Z x') *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R2 Z), ∑ x' : ↥(R1 Z), coefC Z (inR2 Z x) * coefC Z (inR1 Z x') *
          (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R1 Z), ∑ x' : ↥(R2 Z), coefC Z (inR1 Z x) * coefC Z (inR2 Z x') *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR2 Z x')) : ℝ) ^ 2)
        + (∑ x : ↥(R1 Z), ∑ x' : ↥(R1 Z), coefC Z (inR1 Z x) * coefC Z (inR1 Z x') *
          (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inR1 Z x')) : ℝ) ^ 2)
        + ((∑ x : ↥(R2 Z), ∑ s : ↥(SPos Z), (coefC Z (inR2 Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inR2 Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inR2 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2))
          + (∑ x : ↥(R1 Z), ∑ s : ↥(SPos Z), (coefC Z (inR1 Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inR1 Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inR1 Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2)))
        + ((∑ x : ↥(SPos Z), ∑ s : ↥(R2 Z), (coefC Z (inSPosG Z x) * coefC Z (inR2 Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inR2 Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR2 Z s)) : ℝ) ^ 2))
          + (∑ x : ↥(SPos Z), ∑ s : ↥(R1 Z), (coefC Z (inSPosG Z x) * coefC Z (inR1 Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inR1 Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inR1 Z s)) : ℝ) ^ 2)))
        + (∑ x : ↥(SPos Z), ∑ s : ↥(SPos Z), (coefC Z (inSPosG Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inSPosG Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inSPosG Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inSPosG Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inSPosG Z s)) : ℝ) ^ 2
          + coefC Z (inSPosH Z x) * coefC Z (inSPosH Z s) *
            (inner ℝ (genRealization κ Z (inSPosH Z x)) (genRealization κ Z (inSPosH Z s)) : ℝ) ^ 2)) := by
    show ∑ a : ↥(R2 Z) ⊕ ↥(SPos Z) ⊕ ↥(R1 Z) ⊕ ↥(SPos Z),
        ∑ b : ↥(R2 Z) ⊕ ↥(SPos Z) ⊕ ↥(R1 Z) ⊕ ↥(SPos Z), _ = _
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, inR2, inSPosG, inR1, inSPosH]
    abel
  rw [hRHS, ← hRR, ← hRN, ← hNR, ← hNN]
  abel

/-! ## Part C — the assembly: `tensor_bessel`, `keyProposition_holds`, `simpleReal_ge` -/

/-- **The tensor-Bessel inequality.** Combines Part A (`pairSum_re_eq_gram`) with Part B
(`sum_sq_le_gram_of_orthonormalBasis`, applied to `e := eBasis κ Z`, `M := W κ Z`,
`v := genRealization κ Z`, `c := coefC Z`) via `alpha`'s own Gram-diagonal form
(`alpha_eq_sum_coefC`). This discharges the single hypothesis `keyProposition_holds_of` /
`simpleReal_ge_of` (from `PairCorrelationKey.lean`) were left carrying. -/
theorem tensor_bessel (κ : PCKernel) (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    ∑ j : J κ Z, (alpha κ Z j) ^ 2 ≤ (pairSum κ Z).re := by
  rw [pairSum_re_eq_gram κ Z hZ]
  have hB := sum_sq_le_gram_of_orthonormalBasis (W κ Z) (eBasis κ Z) (eBasis_mem_W κ Z)
    (orthonormal_eBasis κ Z) (card_J_eq_finrank_W κ Z) (genRealization κ Z)
    (genRealization_mem_W κ Z) (coefC Z)
  simp_rw [← alpha_eq_sum_coefC κ Z] at hB
  exact hB

/-- **`KeyProposition κ` holds unconditionally.** -/
theorem keyProposition_holds (κ : PCKernel) : KeyProposition κ :=
  keyProposition_holds_of κ (fun Z hZ => tensor_bessel κ Z hZ)

/-- **Lamzouri's Proposition 2.1**, closed: `#{simple real zeros} ≥ 2|Z| − Σ_{z,s} K(z-s)²`. -/
theorem simpleReal_ge (κ : PCKernel) (Z : Multiset ℂ) (hZ : IsConjInvariant Z) :
    (simpleReal Z : ℝ) ≥ 2 * (Multiset.card Z : ℝ) - (pairSum κ Z).re :=
  simpleReal_ge_of κ (fun Z hZ => tensor_bessel κ Z hZ) Z hZ

end RiemannHypothesis.PairCorrelationKey
