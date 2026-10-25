import SpherePacking.ModularForms.LimUnderLemmas
import SpherePacking.ModularForms.Cauchylems

/-!
# `SymmetricSumInterface` — the algebra of conditionally convergent sums

Wraps the package's `limUnder`/Cauchy-sequence vocabulary: `limUnder atTop` commutes with
addition, subtraction, and scalar multiplication on Cauchy sequences, is invariant under
eventual equality, and computes a `tsum` over `ℤ` as the limit of symmetric partial sums over
`Finset.Ico (-N) N`. Also wraps the symmetric-Cauchy + even-function ⟹ terms-tend-to-zero lemma
`cc`, and the equivalence between Cauchy convergence of symmetric `Icc`-sums and `Ico`-sums.

This is the mirror-paired symmetric partial-sum register in which W3's derived explicit formula
(`Σ_ρ = lim_T Σ_{|γ|≤T}`) should land: our current `explicit_formula_windows` carries `Summable`
as the STRONGER hypothesis, whereas the vocabulary here only needs Cauchy convergence of the
symmetric partial sums. Statements are wrappers over package theorems; fillers adjust name
resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.SymmetricSumInterface

open Filter

/-- **`limUnder` commutes with addition** on Cauchy sequences (package `limUnder_add`). -/
theorem limUnder_add {α : Type*} [Preorder α] [(atTop : Filter α).NeBot] (f g : α → ℂ)
    (hf : CauchySeq f) (hg : CauchySeq g) :
    (limUnder atTop f) + (limUnder atTop g) = limUnder atTop (f + g) :=
  _root_.limUnder_add f g hf hg

/-- **`limUnder` commutes with subtraction** on Cauchy sequences (package `limUnder_sub`). -/
theorem limUnder_sub {α : Type*} [Preorder α] [(atTop : Filter α).NeBot] (f g : α → ℂ)
    (hf : CauchySeq f) (hg : CauchySeq g) :
    (limUnder atTop f) - (limUnder atTop g) = limUnder atTop (f - g) :=
  _root_.limUnder_sub f g hf hg

/-- **Constant scalar multiplication commutes with `limUnder`** on Cauchy sequences (package
`limUnder_mul_const`). -/
theorem limUnder_mul_const {α : Type*} [Preorder α] [(atTop : Filter α).NeBot] (f : α → ℂ)
    (hf : CauchySeq f) (c : ℂ) :
    c * limUnder atTop f = limUnder atTop (c • f) :=
  _root_.limUnder_mul_const f hf c

/-- **`limUnder` is invariant under eventual equality** along `atTop`, given Cauchy convergence
of the reference sequence (package `limUnder_congr_eventually`). -/
theorem limUnder_congr_eventually (f g : ℕ → ℂ) (h : ∀ᶠ n in atTop, f n = g n)
    (hf : CauchySeq f) : limUnder atTop f = limUnder atTop g :=
  _root_.limUnder_congr_eventually f g h hf

/-- **A summable series over `ℤ` is the `limUnder` of its symmetric partial sums** over
`Finset.Ico (-N) N` (package `tsum_limUnder_atTop`). -/
theorem tsum_limUnder_atTop (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n, f n = limUnder atTop (fun N : ℕ => ∑ n ∈ Finset.Ico (-N : ℤ) N, f n) :=
  _root_.tsum_limUnder_atTop f hf

/-- **Symmetric-Cauchy + even ⟹ terms → 0**: if the symmetric partial sums over `Finset.Icc
(-N) N` form a Cauchy sequence and `f` is even (`f n = f (-n)`), then `f n → 0` (package `cc`).
-/
theorem cc (f : ℤ → ℂ) (hc : CauchySeq fun N : ℕ => ∑ m ∈ Finset.Icc (-N : ℤ) N, f m)
    (hs : ∀ n, f n = f (-n)) : Tendsto f atTop (nhds 0) :=
  _root_.cc f hc hs

/-- **Cauchy convergence of symmetric `Icc`-sums implies Cauchy convergence of `Ico`-sums**, for
even `f` (package `CauchySeq_Icc_iff_CauchySeq_Ico`). -/
theorem CauchySeq_Icc_iff_CauchySeq_Ico (f : ℤ → ℂ) (hs : ∀ n, f n = f (-n))
    (hc : CauchySeq (fun N : ℕ => ∑ m ∈ Finset.Icc (-N : ℤ) N, f m)) :
    CauchySeq (fun N : ℕ => ∑ m ∈ Finset.Ico (-N : ℤ) N, f m) :=
  _root_.CauchySeq_Icc_iff_CauchySeq_Ico f hs hc

end ClassicalRH.Confluence.SymmetricSumInterface
