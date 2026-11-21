# crystal_bound (2026-11-21): the integrality ("crystallographic") restriction on the Hecke bounds, quick test

Tom: "why are we not using a crystaliagraphic restriction on the bounds". Record: the crystallographic restriction appears in
`RH.E8Fold` (the Coxeter element's orders 3 and 6 split from its quasicrystalline part) and in `GoldenDigamma` (the harmonics
`cos(2πk/n)` rational at `n = 3, 4, 6`); no record object applies it to the Ramanujan bound (no `det(8 − T₂²)`, no
Fekete–Szegő, no Coleman–Edixhoven in Lean or the notes).

**The restriction.** `T₂` on `S₂(Γ₀(p))` is an integer matrix, so for every integer polynomial `P` without a root at an
eigenvalue, `det P(T₂)` is a nonzero integer and `log |det P(T₂)| = Σ_λ log |P(λ)| ≥ 0`. For `P = 8 − t²` no eigenvalue is a root
(Coleman–Edixhoven: `a₂ ≠ ±2√2` in weight 2). This is the integrality form of the bound; the pencil (`level_pencil/`) used only
the linear form `Tr(8 − T₂²) ≥ 0`, which summed over the levels has main term `5 Σ w(p)(p − 1) ≈ x²/2`.

**Quick tests (scratch, not receipts).**
- `scratch/logdet_mu2.py`, `.out`: against `μ₂` (Kesten–McKay for the 3-regular tree, the levels' limit law),
  `∫ log(8 − t²) dμ₂ = 1.386294361 = log 4` exactly (and `∫ (8 − t²) dμ₂ = 5`, the pencil's constant); at `q = 3, 5, 7`,
  `∫ log(4q − t²) dμ_q = 1.9095, 2.5020, 2.8708`. So `log |det(8 − T₂²)| ≈ dim · log 4 > 0`: the restriction grows with the
  dimension, like the pencil.
- `scratch/scan_polys.py`, `.out`: `J(P) = ∫ log |P| dμ₂` over integer `P` of degree `≤ 4`, coefficients in `[−4, 4]`: the least
  `J(P)/deg` is `0.143846`, at `P = t` (then `t² ∓ t` `0.1586`, `t³ ∓ t²` `0.1537`, `t ∓ 1` `0.1733`, `t² − t − 1` `0.3845`). The
  four `−inf` rows are float cancellation of `(t ∓ 1)³` at a node (their value is `3 J(t ∓ 1) = 0.52`). The logarithmic potential
  `U(r) = ∫ log |t − r| dμ₂(t)` is `0.1438` at `r = 0`, `0.1733` at `±1`, `log 2` at `±2√2`; so every integer `P` has
  `J(P) ≥ 0.1438 · deg`.

**Already in the record** (Tom: "yes and we have that"): the average this restriction controls is the record's Serre
equidistribution, `LIVE_PROOF.md` item `247_finite_explicit_formula.sage` ("the tower AVERAGE is Serre equidistribution; the
POINTWISE upgrade = RH") and the 2026-11-12 entries (`2026-11-12_born_exact`, `breathing_ladder_2`: the Hecke-2 eigenvalues
follow Serre's `μ₂`, `D_PL(2) = 0.007`). This test adds only the integrality form and its gap.

**Reading.** The integrality restriction is a real constraint at every level (it is what forces the levels' eigenvalues to
spread, Serre's argument), but at `q = 2` it carries a positive arithmetic gap: no integer polynomial makes it tight, the least
main term is about `0.144` per eigenvalue per degree, so summed over the levels up to `x` it is a dimension-size inequality
(`≈ x²`), the pencil's failure in logarithmic form. It does not reach N4's `x^{1/2+ε}`. Not tested: the actual integers
`det(8 − T₂²)` at the levels (Sage modular symbols), polynomials of higher degree, `q > 2`.
