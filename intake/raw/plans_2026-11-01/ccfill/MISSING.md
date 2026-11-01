# N1 / N2 (Connes–Consani Theorems 7 and 11): audit and the lemmas still missing (2026-11-01)

Verdict: **neither is proved, neither is degenerate.** Every Lean statement below typechecks against the frozen
definitions in `CCFill.lean` (same folder; `lake env lean` exit 0; the proved parts print the pure trio).

## 1. Audit of the frozen definitions
* `theta g ξ x = ∫ g(w) e^{-w/2} ξ(x e^{-w}) dw`: the dilation `ξ ↦ e^{-w/2}ξ(e^{-w}·)` is unitary on `L²(ℝ)`, so each
  `∫‖theta g ξ‖²` is a genuine finite integral (no Bochner-zero degeneracy). `ENNReal.ofReal` of it is the true value.
* `epsForm ε g = ∫ autocorr g · ε`: `autocorr g` is continuous and compactly supported, `ε` continuous, so the integrand is
  integrable (no degeneracy). `archPart g`: `ĝ` is Schwartz and `archKernel` grows like `log τ`, so it is integrable.
* `IsWindow x g` with `poleMoment g = 0` is satisfiable by nonzero `g` (the sealed `exists_Qpre` builds them).
* `sonTr g` is a sup over finite orthonormal Schwartz Sonin families, i.e. a Hilbert–Schmidt norm squared `‖ϑ(g) S_Schwartz‖²`.
  It is not identically `⊤` and not computable from the definition: finiteness for `g` is `‖ϑ(g)S‖_HS < ∞`, which fails for
  the naive count (the kernel of `ϑ(g)` restricted to `|y| > 1` has HS norm `∫ dy/y = ∞`); it holds only through the
  Fourier-side cut `S ≤ P̂` (CC's prolate decay (71)).
* `ENNReal.toReal ⊤ = 0` does make `sonTr_nonneg` vacuous at `⊤`, but N1's first clause excludes `⊤` where it matters.
* N2 does not follow from `hid` plus simple facts. `hid` says `epsForm ε g = sonTr g − archPart g`; the bound needs
  `sonTr g ≤ archPart g + 17 ĝ(0)²` (lemma U), which is CC's numerical Toeplitz estimate. `eps_form_bound_of_upper` is
  the exact reduction (proved).
* Not vacuous: for `x ≤ 2` the autocorrelations `autocorr g` of photon-free windows are rich enough that the identity of N1
  looks to fix `ε` on `(−log x, log x)` (read, not proved). So N2 cannot be discharged by choosing a convenient `ε`.
* Two risks that the frozen statement carries over CC's: (i) M1 and M2 below (if the Schwartz Sonin space were `{0}`, then
  `sonTr ≡ 0` (`sonTr_eq_zero_of_no_sonin`, proved) and N1 would need `archPart g = −epsForm ε g` for a continuous `ε`,
  impossible by the `log λ` growth of `archPart` against `ε(0)‖g‖²` on concentrating windows, which would make N1 false and
  N2 vacuous; I could neither show the Schwartz Sonin space nonzero nor trivial). (ii) normalization (`1/π`, `2π`).

## 2. What was proved (CCFill.lean, pure trio)
`sonTr_family_le`, `sonTr_eq_zero_of_no_sonin`, `eps_form_bound_of_upper`, `sonin_trace_identity_of_parts`, `N1_of_M3_M5`,
`N2_of_U`.

## 3. Missing lemmas (Lean statements in `CCFill.lean`, as `def ... : Prop`)
```lean
def SchwartzSoninInfinite : Prop := ∀ n : ℕ, ∃ ξ : Fin n → SchwartzMap ℝ ℂ, (∀ i, IsSonin 1 (ξ i)) ∧
    ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0          -- M1
def SchwartzSoninDense : Prop :=                                                     -- M2
  soninL2 ⊆ closure {f : Lp ℂ 2 volume | ∃ ξ : SchwartzMap ℝ ℂ, IsSonin 1 ξ ∧ f = ξ.toLp 2}
def SonTrFinite : Prop := ∀ x, 1 < x → x ≤ 2 → ∀ g, IsWindow x g → poleMoment g = 0 → sonTr g ≠ ⊤   -- M3
def SonTrFactorsThroughAutocorr : Prop := ∀ x, 1 < x → x ≤ 2 → ∀ g g', IsWindow x g → IsWindow x g' →
    autocorr g = autocorr g' → sonTr g = sonTr g'                                    -- M4
def SonTrIdentity : Prop := ∃ ε, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧ ∀ x, 1 < x → x ≤ 2 → ∀ g,
    IsWindow x g → poleMoment g = 0 → (sonTr g).toReal = archPart g + epsForm ε g   -- M5
def SonTrUpper : Prop := ∀ x, 1 < x → x ≤ 2 → ∀ g, IsWindow x g → poleMoment g = 0 →
    (sonTr g).toReal ≤ archPart g + 17 * (∫ w, g w) ^ 2                              -- U
```
N1 = M3 ∧ M5 (`N1_of_M3_M5`, proved). N2 = U given `hid` (`N2_of_U`, proved).

What each needs, none of it in the tree (Mathlib has `Lp.fourierTransformₗᵢ` and Plancherel, but no trace class,
Hilbert–Schmidt operators, spectral theorem for compact self-adjoint operators on `Lp`, or Slepian functions):
* **M1, M2**: a construction of Sonin vectors that are Schwartz (the L² space is infinite-dimensional by Landau–Pollak, but
  its elements are not obviously Schwartz) and their density.
* **M4**: Fubini on `∫‖ϑ(g)ξ‖²dx = ∫ A_g(t) ⟨ϑ(t)ξ,ξ⟩ dt` for Schwartz `ξ` and compactly supported smooth `g`; elementary,
  not done here because it alone does not move N1 (it needs M3 and M5 to be used).
* **M3, M5** (CC §4–5): the pair of projections `(P, P̂)` on `L²(ℝ)_even`; the angle operator and its spectral
  decomposition (the prolate eigenfunctions `ζ_n`, eigenvalues `λ(n)`, with decay (71)); the operator inequality
  `Σ λ(n)² |ζ_n⟩⟨ζ_n| ≤ P P̂ P`; the trace of `ϑ(g)` restricted to `S` as a convergent series
  `ε(ρ) = Σ λ(n)/√(1−λ(n)²) ⟨ξ_n|ϑ(ρ⁻¹)ζ_n⟩` (convergence in CC's Appendix F); continuity of `ε` and the jump `ε'(1⁺)`.
* **U** (CC Theorem 11, §6): `E∘Q = −2ε'(1⁺)(Id − K)` with `K` Hilbert–Schmidt on `L²([1/2,2], d*ρ)`; its spectrum
  from discretised Toeplitz matrices, a guessed closed formula and finite-rank conditioning (numerical in the paper); this
  step produces the constant `c ∈ (13, 17)` and uses `ĝ(0)`. Needs rigorous interval linear algebra on an infinite
  operator. The frozen N2 (constant 17, one-sided) is weaker than the paper's `c < 17`, as flagged at read-back.
