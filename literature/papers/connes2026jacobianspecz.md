# connes2026jacobianspecz — "On the Jacobian of Spec Z̄" (Connes, Consani, 2026)

PDF: `connes2026jacobianspecz.pdf` (53 pages). Header "J. Noncommut. Geom. (submitted)"; PDF creation date 2026-07-12.
Fetched from `https://alainconnes.org/wp-content/uploads/JNcG2026-1.pdf` on 2026-11-08 at Tom's request ("read the paper,
save it to the ref, then extrac thte math into lean and compare it to what we are working on"). The bib entry is from the title
page; there is no arXiv id or DOI on the PDF. Read 2026-11-08 in full: §§1–9, Appendices A–B, references. Nothing here is
verified except what `intake/raw/plans_2026-11-08/jacobian_specZ/` proves.

## What it claims
- §2 (pp. 8–18). Arithmetic divisors `Σ n_p {p}`, `n_p ∈ ℤ ∪ {∞}`, finitely many negative, correspond to the rank-1 subgroups
  of `ℚ` via `L(D)` (Prop 2.4). `Pic(Spec ℤ)` is the set of isomorphism classes of torsion-free rank-1 groups (Prop 2.7). Its
  monoid law is `⊗`, i.e. the sum of divisors (Prop 2.9). It is isomorphic to `ℚ^× \ 𝔸_f / Ẑ^×` (Prop 2.11).
  - The Abel–Jacobi map is `p ↦ ℤ[1/p]` and on sets of primes `θ(S) = ℤ[S⁻¹]`.
  - `θ(S ∪ T) = θ(S) ⊗ θ(T)` (Thm 2.15), and the image of `θ` is exactly the idempotents (Thm 2.16).
- §3 (pp. 18–23). `Pic(Spec Z̄)` consists of pairs `(L, ‖·‖)` with a possibly zero semi-norm on `L ⊗ ℝ`. Thm 3.4 (= Thm 1.1):
  `X_ℚ = ℚ^× \ 𝔸 / Ẑ^× ≅ Pic(Spec Z̄)` as monoids. The value spectrum `I_a = a_∞ L_a ⊂ ℝ` is a complete invariant of a
  non-degenerate divisor (Lemma 3.8, Thm 3.11).
- §4 (pp. 23–25). `Jac(Spec Z̄) = Pic(Spec Z̄)/ℝ₊^× ≅ Pic(Spec ℤ) × {0, ∞}`, with `∞` absorbing. The extended Abel–Jacobi map
  sends `p ↦ ℤ[1/p]`, `∞ ↦ (ℤ, 0)` and `η ↦ ℤ` (4.1).
- §5 (pp. 25–27). A divisor gives a sheaf `O(D)` over the `F₁` structure sheaf of `Spec Z̄` (Prop 5.1).
- §6 (pp. 27–30). The fibres of the visible part over `p`, `∞` and `η`:
  - over `p`: `C_p ≅ ℝ₊^×/p^ℤ ≅ ℝ/(log p)ℤ` (§6.3.2: the stabiliser of `ℤ[1/p]` is `±p^ℤ`);
  - over `∞`: the absorbing point `(ℤ, 0)`;
  - over `η`: `ℝ₊^×`, dense.
- §7 (pp. 30–34). The class field functor (Thm 7.2, from [6]). The fibres of `Y_ℚ → X_ℚ`:
  - `F_p ≅ C_ℚ/ℚ_p^×` (Thm 7.4);
  - `F_∞ ≅ Ẑ^× ≅ Gal(ℚ^ab/ℚ)` (Thm 7.7);
  - `F_η ≅ C_ℚ` (Thm 7.9).
- §8 (pp. 34–43). Framed divisors `(L, ξ, τ)` with `ξ` generating `Hom(L, Ẑ)` and `τ : L → ℝ`. Rooted divisors replace `ξ` by
  a root `ρ : ℚ/ℤ → Tor(L^∨)`. `Y_ℚ` is isomorphic to both, with the product of adeles going to `⊗` (Thms 8.5, 8.6, 8.15). The
  product of roots is taken level-wise in `ℤ/n` (Prop 8.11, Lemma 8.14).
- §9 (pp. 43–47). Weil's explicit formula (9.2) as a Lefschetz trace formula for `C_ℚ` on `Pic̃(Spec Z̄)`:
  - the local term of a place comes from the scaling kernel `δ(ux − y)` on `ℚ_v`, whose diagonal integral is `1/|u − 1|` (§9.2);
  - the semilocal trace formula (9.5) of Connes 1999 is recalled, with its divergent term `2h(1) log λ`, assigned to the generic
    point;
  - the semilocal crossed products form a sheaf on `Spec ℤ` (Thm 9.1, from [6]).
- Appendix A: `𝔸_f ≅ Hom(ℚ, ℚ/ℤ)`, `L^∨ ≅ 𝔸_f/L^⊥`, and `Tor(L^∨) ≅ μ(S)`. Appendix B: `Pic(Spec ℤ)` is the monoid of points of
  the topos `N̂^×`.
- p. 8: Bombieri's 1996 remark that positivity in the explicit formula needs "something like the Jacobian". The paper offers
  `X_ℚ` as that object. It contains no positivity statement, inequality or estimate.

## Bearing on this repository
Read against `dag/ROUTES.md`. The Lean tests and the comparison are in `intake/raw/plans_2026-11-08/jacobian_specZ/` (see
`NOTES.md` there).
- (9.2) on the trivial character, the part that lives on the paper's `X_ℚ`, is the sealed
  `RH.P2M.ConnesRZ.explicit_formula` for Prove2me's `weilDistribution` (the normalisations matched by reading, not checked).
  Our `weilForm x g` equals `weilDistribution (g ⋆ g*)` only through `weilDistribution_conv_window`, an intake proof in
  `intake/raw/plans_2026-11-03/fill/FillM3M7.lean`, not a frozen statement.
- The §9.2 local terms match the sealed Weil form place by place. This is already tested in
  `intake/raw/plans_2026-11-08/knots_primes/` for the companion paper, `connes2026knotsprimes`.
- New here, in Lean:
  - the orbit length `log p` from the stabiliser of `ℤ[1/p]`, and `Λ(n) ≠ 0` iff `log n` is a period of some `C_p`;
  - the levels as the idempotents `θ(S) = ℤ[S⁻¹]` with `θ(S ∪ T) = θ(S)·θ(T)`.
- Nothing in the paper closes or discharges `RH.Stitch.TransferStep.widen_core`, or a hypothesis of any other route. It gives
  no bilinear form on the Picard monoid, so nothing for the `HodgeCore` fields of `rh_iff_nonempty_hodgeRealisation`.

Cited at: not cited in `LIVE_PROOF.md` or `dag/nodes.yaml`.
