# connes2026knotsprimes — "Knots, primes and class field theory" (Connes, Consani, 2026)

PDF: `connes2026knotsprimes.pdf` (28 pages, pp. 105–132), Contemporary Mathematics 842 (2026), doi 10.1090/conm/842/16852,
the authors' offprint fetched from `https://alainconnes.org/wp-content/uploads/Knotsprimes-and-class-field-theory2026-published.pdf`
on 2026-11-08 at Tom's request ("save the paper read it extract the math into lean and compare it with the proof we are workin
gon"). The bib entry is from the title page. Read 2026-11-08 in full (Introduction, §§1–5, references). The earlier preprint
it cites as [CC8] is a different paper (Connes–Consani, "Knots, Primes and the Adele Class Space", arXiv:2401.08401).
Nothing here is verified except what `intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean` proves.

## What it claims
- Setting: `Y_ℚ = ℚ^× \ 𝔸_ℚ`, `X_ℚ = Y_ℚ / Ẑ^*`. The points of `X_ℚ` are the points of the scaling topos. The periodic orbit
  `C_p ≅ ℝ_+^*/p^ℤ` is a circle of length `log p`, and `∞` is a single point.
- Introduction, p. 106: the place `v` enters Weil's explicit formula through the trace of `δ(y − λx)`,
  `∫ δ(x − λx) dx = 1/|1 − λ|`.
- Thm 2.12 (= Thm 0.1), pp. 119–120: `L ↦ X_ℚ^L = Y_ℚ ×_{Ẑ^*} Gal(L/ℚ)` is a contravariant functor from finite abelian
  extensions to finite covers. Its ramification is the conductor's primes together with `∞` (Prop 2.6, Cor 2.7). The
  monodromy of `C_p` is `Frob_p` (Thm 2.9 with Fact 2.11). The components over `C_p` are the places of `L` over `p`.
- Prop 2.4, p. 115: `π⁻¹(C_p)` is the mapping torus of multiplication by `p` on `∏_{v≠p} ℤ_v^*`, with nontrivial monodromy.
  Thm 3.2 (= Thm 0.2), p. 122: this is the mapping torus of `r^*(Frob_p)` in `π₁ᵉᵗ(Spec ℤ_(p))ᵃᵇ ≅ ∏_{v≠p} ℤ_v^*`
  (Prop 3.1, via Kronecker–Weber), and it determines the linking of `p` with every other prime.
- Thm 4.3 (= Thm 0.3), p. 126: the semilocal crossed products `S(𝔸_S) ⋊ ℤ_S^×` form a sheaf of algebras on `Spec ℤ`. Its
  stalk at `η` is `S(𝔸_ℚ) ⋊ ℚ^×` and its global sections are `S(ℝ) ⋊ {±1}`.
- §4.4, pp. 127–130: for `S = {p, q, ∞}` the `C^*`-algebra of the generic orbit and the three periodic orbits has
  `K₀ ≅ ℤ³` and `K₁ ≅ ℤ²`. This is stated without proof in [CC8] and proved here.
- Prop 5.1, p. 131: `Γ \ (𝔸_S × EΓ)` is locally compact of dimension `#S`, with a codimension-1 lamination.
- No positivity statement, no inequality, no estimate on `ζ` or on any `L`-function.

## Bearing on this repository
Read against `dag/ROUTES.md`, with the Lean tests in `intake/raw/plans_2026-11-08/knots_primes/` (`NOTES.md` has the
comparison). The p. 106 trace, computed at each place, is our sealed Weil form term for term. At `p` it gives the prime-comb
coefficient `Λ(p^m)/p^{m/2}` (`orbit_weight`, `primeComb_eq_orbits`). At `∞`, summed over `{±1}`, it gives the sealed Lévy
density (`levy_density_hasSum`). So the sealed ground-state identity is the explicit formula written as a sum over places
(`weilForm_eq_places`). Its double cover for a quadratic character `χ` has fibre `{±1}` and monodromy `χ(p)` at `C_p`.
Its orbit weights are the Dirichlet coefficients of `−(ζ·L(χ))′/(ζ·L(χ))` (`quadCover_weight`,
`LSeries_vonMangoldt_one_add_char`). That is the explicit-formula side of the golden route (`GoldenRH`, `ζ·L(χ₅)`), of
the photon doors (`ζ·L(χ₋₃)`) and of `GRHchi4` (`ζ·L(χ₋₄)`). The paper bounds none of these terms. Checked door by door
against all 99 doors of `dag/ROUTES.md` §2 and the 8 open statements (`NOTES.md` there): it discharges no hypothesis of
any of them. FLT's abelian Artin reciprocity (anthropics/fermats-last-theorem @ 6e837e75) would not either. Its closure
is 767 unvendored files; it was measured and not ported.

Cited at: not cited in `LIVE_PROOF.md` or `dag/nodes.yaml`.
