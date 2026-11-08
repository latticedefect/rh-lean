# jacobian_specZ — Connes–Consani, "On the Jacobian of Spec Z̄", against the live path (2026-11-08)

Tom: "https://alainconnes.org/wp-content/uploads/JNcG2026-1.pdf read the paper, save it to the ref, then extrac thte math into
lean and compare it to what we are working on".
Paper: `literature/papers/connes2026jacobianspecz.pdf` (53 pp., J. Noncommut. Geom., submitted; PDF dated 2026-07-12), read in
full. Lean: `Divisors.lean` (16 theorems) and `Orbits.lean` (9 theorems), no `sorry`, standard axioms (`axioms.out` is the
`#print axioms` output for every theorem). Compile: `lake env lean intake/raw/plans_2026-11-08/jacobian_specZ/<File>.lean`.

## The target
`dag/ROUTES.md` §1: the one open statement on the live path is `RH.Stitch.TransferStep.widen_core`. For `n ≥ 2`, `PFLevel n`
and a photon-free window `g` at level `n + 1` give `0 ≤ weilForm n g` (`widen_core_iff`: the same as `PFLevel (n + 1)`).

## What the paper is
A geometric reading of the adele class space. The Riemann sector `X_ℚ = ℚ^× \ 𝔸 / Ẑ^×` is the Picard monoid of `Spec Z̄`: rank-1
torsion-free groups `L` with a semi-norm on `L ⊗ ℝ` (Thm 1.1 = Thm 3.4, p. 20). Its quotient by `ℝ₊^×` is the arithmetic
Jacobian (Def 4.1, p. 24). The Abel–Jacobi map sends `p` to `ℤ[1/p]` and has the idempotents as image (Thm 2.16, p. 17). The
fibres over `p`, `∞` and `η` are the circle `C_p ≅ ℝ/(log p)ℤ`, a point, and `ℝ₊^×` (§6). In the universal cover they are
`C_ℚ/ℚ_p^×`, `Ẑ^× ≅ Gal(ℚ^ab/ℚ)` and `C_ℚ` (Thms 7.4, 7.7, 7.9). The full `Y_ℚ = ℚ^× \ 𝔸` classifies framed, equivalently
rooted, divisors (Thm 8.15, p. 42). §9 rereads Weil's explicit formula (9.2) as a Lefschetz trace formula for `C_ℚ` acting on
that space, and recalls the semilocal trace formula (9.5) of Connes 1999. Bombieri's 1996 remark is quoted on p. 8: positivity
needs "something like the Jacobian". The paper builds that space. It proves no inequality, no estimate and no positivity
statement.

## What it shares with our proof
1. **Our Weil form is (9.2) on the paper's Riemann sector** (reading). The sealed `RH.P2M.ConnesRZ.explicit_formula` states
   `ĝ(0) + ĝ(1) − primeSum g + archTerm g = Σ_ρ m(ρ) ĝ(ρ)` (`weilDistribution` in `Vendor/P2M/Definitions/Def_ConnesRZ_weil_defs`).
   This is (9.2) for the trivial character of `C_{ℚ,1} = Ẑ^×`. The trivial-character part lives on `X_ℚ`, the space of Thm 1.1.
   So `Pic(Spec Z̄)` is the space on which Prove2me's Weil distribution is a trace formula. Two links in this are not
   kernel-checked as one statement:
   - (9.2)'s normalisation is matched to `weilDistribution` by reading only;
   - our `weilForm x g = weilDistribution (g ⋆ g*)` is `weilDistribution_conv_window`, an intake proof in
     `intake/raw/plans_2026-11-03/fill/FillM3M7.lean`, not a frozen statement.
2. **The local terms (§9.2).** The paper gets the weight `1/|1 − u|` as the trace of the scaling kernel `δ(ux − y)`. That is the
   same computation as p. 106 of the companion paper "Knots, primes and class field theory" (its ref. [6]). It is already
   tested against our sealed Weil form in `intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean`:
   - `trace_real`, `padic_halfTrace` and `orbit_weight` compute the weight;
   - `levy_density_hasSum` gives the Lévy density `Σ 2e^{−(2n+½)u}`, from the real place summed over `{±1}`;
   - `primeComb_eq_orbits` writes the prime comb as a sum of orbit weights;
   - `weilForm_eq_places` is the sealed ground-state identity written place by place.

   It is not repeated here.
3. **The periodic orbits (§6.3, Lean here).** That unit takes the length `log p` of `C_p` as given. `Orbits.lean` derives it
   from the fibre:
   - the stabiliser of `ℤ[1/p] ⊂ ℝ` in `ℝ^×` is `±p^ℤ` (`stab_zInv_iff`), so `e^t ℤ[1/p] = ℤ[1/p]` iff `t ∈ (log p)ℤ`
     (`stab_zInv_exp_iff`);
   - the generic orbit of `ℤ` is free (`stab_zLat_exp_iff`);
   - for the prime comb: for `n ≥ 2`, `Λ(n) ≠ 0` iff `log n` is a period of some `C_p` (`vonMangoldt_ne_zero_iff_stab`), and
     then `Λ(n) = log p` is the primitive period, with `log n = k log p` (`vonMangoldt_eq_period`).
4. **The levels as idempotents (§2.6, Lean here).** `θ(S) = ℤ[S⁻¹] = L(Σ_{p∈S} ∞·{p})`, with `θ(S ∪ T) = θ(S)·θ(T)`
   (`theta_union`, both inclusions) and `θ(S)·θ(S) = θ(S)` (`theta_idempotent`). The reading: our level `x` corresponds to
   `S_x = {p ≤ x}`, the semilocal `S` of (9.5). The level-`x` comb reaches exactly the orbits of `p ∈ S_x`, and `Λ(n) ≠ 0` with
   `n ≤ x` forces `n`'s prime to be `≤ x`.
   - The widening `n → n + 1` changes `S` only when `n + 1` is prime, and then `θ(S_{n+1}) = θ(S_n)·ℤ[1/(n+1)]`.
   - When `n + 1 = p^k` with `k ≥ 2`, `S` is unchanged and the step adds the `k`-th winding of `C_p`.
   - Otherwise nothing changes, by the sealed `weilForm_succ_eq_of_vonMangoldt_zero`.

   The paper says nothing about how positivity behaves under `θ(S) ↦ θ(S)·ℤ[1/p]`.
5. **The pole terms (reading).** The `ĥ(0) + ĥ(1)` of (9.2) is our `2M₀(g)²` (the photon). Photon-free windows (`poleMoment g = 0`,
   `photonFree_iff_rh`) are the test functions on which those two terms vanish.
6. **The divergent term (reading).** The `2h(1) log λ` of (9.5), which the paper assigns to the image of the generic point,
   is the `2 log Λ` that the 2026-10-30 `cand_connes` run found: there the Sonin compression clips `Θ_S′ − 2 log Λ`
   (`LIVE_PROOF.md` §8, MIXED).
7. **Bombieri's remark and our Hodge door.** In the DAG, "positivity from a Jacobian" is the sealed equivalence
   `RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`. Its `HodgeCore` asks for:
   - a symmetric form `B` with a positive class `H`;
   - photon-free windows orthogonal to `H`;
   - `weilForm = −B(Ug, Ug)`;
   - a Hodge-index hypothesis.

   The paper builds the space (the Picard monoid, its Jacobian, the `C_ℚ` action) but no bilinear form on it, so it supplies none
   of these fields.

**Verdict: nothing in the paper closes or discharges `widen_core`, or any hypothesis of a route in `dag/ROUTES.md`.**
- A grep of `Definitions/` and the open statements for the paper's objects (Picard, Jacobian, supernatural, rank-one, Abel–Jacobi,
  adele, idele, scaling flow, periodic orbit) finds no match.
- The hits are unrelated: the quaternion `finiteAdeleBox`, the rank-10 lattice of `E8Hodge`, and `HodgeRealisation` (item 7).
- What the paper adds over the knots unit is the home of the levels (idempotents `θ(S)`) and of the orbit lengths (fibre
  stabilisers), both checked here. Neither is a mechanism for the sign that `widen_core` needs.

## Extracted (Lean)
- `Divisors.lean` covers §2, §3.5 and §8.4:
  - `sections D = L(D)` as a subgroup of `ℚ`;
  - Prop 2.9 (⊆): `mul_mem_sections_add` and `prodSet_le_sections_add`;
  - linear equivalence as scaling, `L(D + div q) = q⁻¹ L(D)`: `mem_sections_add_div`;
  - the coefficient computation of Thm 2.16: `idempotent_coeff_iff` and `idempotent_iff`;
  - Thm 2.15: `theta_union`, with `split_nat` and `not_dvd_den`;
  - Thm 2.16 (image ⊆ idempotents): `theta_idempotent`;
  - Lemma 3.8 and the reconstruction step of Thm 3.11 for subgroups of `ℝ`: `valueSpectrum_eq`, `eq_iff_valueSpectrum_eq`;
  - Prop 8.11 and Lemma 8.14: `root_product_modEq`, `root_product_consistent`;
  - §8.4.3: `hom_zmod_eq_zero_of_divisible`.
- `Orbits.lean` covers §6.3–6.5: `stab_zInv_iff`, `stab_zInv_exp_iff`, `stab_zLat_iff`, `stab_zLat_exp_iff` and
  `stab_zInv_nat_iff`, with the two links to `Λ` above.

## Not extracted
- Thm 1.1/3.4, §7 and Thm 8.15: they need adele and idele class quotients with valuations. At the pin Mathlib has
  `FiniteAdeleRing` but no idele class group of `ℚ`.
- Prop 2.2 and 2.4 in full. The converse step is a CRT argument. Here it is done only for the `θ(S)` case, inside
  `theta_union`.
- Prop 2.9 (⊇) for general divisors.
- §5: sheaves over the `F₁` structure sheaf, `Γ`-sets.
- Appendix A: `𝔸_f ≅ Hom(ℚ, ℚ/ℤ)` and the torsion of `L^∨`.
- Appendix B: the points of the topos `N̂^×`.
- (9.5): the semilocal trace formula is recalled from Connes 1999, not proved in the paper.
- Remarks 2.8 and 2.17 (effective cardinality).

## Slips in the paper (as read; none affects a statement used here)
- The proof of Prop 2.4 (p. 11) cites "Proposition 2.4" for the case `ℤ ⊂ H`. It means Prop 2.2.
- §7.4 (p. 33) writes the image of the generic point as "(Z, 0) (representing the group Z and a non-zero metric)". In (4.1),
  `(Z, 0)` is the zero norm, the point `∞`.
- The class field functor is cited as "Theorem 2.12 in [6]" (p. 4) and as "[6, Theorem 3.12]" (p. 31). In the published [6]
  (`literature/papers/connes2026knotsprimes.md`) it is Thm 2.12.

## Test: does h⁰ extend from the generic fibre to the prime circles? (registered 2026-11-08, before any Lean)
Tom: "Yes, test it" (after "does it connect new math or open anything up").

**The question.** The sealed `RH.RiemannRochAttack.arakelov_rr` is `h0Ar d − h0Ar (−d) = d`, with
`h0Ar d = log thetaR (e^{−2d})` and `thetaR t = Σ_{n∈ℤ} e^{−πn²t}`. This is van der Geer–Schoof `h⁰(L, ‖·‖) = log Σ_{x∈L} e^{−π‖x‖²}`
on the lattices `cℤ` (`c = e^{−d}`), the points of the paper's generic fibre `C_η`. The prime circle `C_p` consists of the
points `cℤ[1/p]` (§6.3).
- Does `h⁰` extend to them?
- If it does, does the extension carry anything the generic fibre does not? In particular, does its Riemann–Roch identity bring
  in the explicit formula's prime weights `Λ(p^m) p^{−m/2}` at `m log p`?

Scope: `h⁰` of the paper's arithmetic divisors `(L, ‖·‖)`. Adelic theta sums with `p`-adic coset data (Schwartz functions on
`ℚ_p` other than indicators of `p^jℤ_p`) belong to `Y_ℚ` and the characters, and are out of scope.

**What the Lean will check.**
- (a) Is the theta sum over `cℤ[1/p]` summable?
- (b) The chain of cyclic subgroups `J_k = (c/p^k)ℤ` exhausts `cℤ[1/p]`. Is `h⁰(J_k)` exactly the sealed `h0Ar` at degree
  `−log c + k log p`?
- (c) Riemann–Roch along the chain: what does the dual side do, given that the dual of `cℤ[1/p]` in `ℝ` is `{0}`?
- (d) Does the renormalised limit `lim_k (h⁰(J_k) − k log p)` exist, and is it a function on `C_p`, i.e. unchanged under
  `c ↦ pc`, which gives the same point?

**Verdict rule.**
- **NEGATIVE** if all of the following hold. Then `h⁰` on `C_p` reduces to the generic-fibre `h0Ar` plus the period `log p`,
  with no new input.
  - (a) the sum is not summable;
  - (b) every `h⁰(J_k)` is a sealed `h0Ar` value;
  - (c) Riemann–Roch along the chain is the sealed `arakelov_rr`, with the dual side tending to `h⁰({0}) = 0`;
  - (d) the renormalised limit moves by `log p` under `c ↦ pc`.
- **POSITIVE** if the extension produces a finite quantity or a Riemann–Roch term on `C_p` that is not a sealed `h0Ar` value.
  For example, a convergent theta sum over `cℤ[1/p]`, or a dual side that does not reduce to `h0Ar`.
- **MIXED** otherwise.

Expected (stated before the run): NEGATIVE.

**Result (`ThetaOrbits.lean`, 16 theorems, no `sorry`, standard axioms; `axioms.out`). VERDICT NEGATIVE, by the registered rule.**
- (a) Not summable: `not_summable_zInvScaled`. The points `c/p^k` of `cℤ[1/p]` each carry a term `≥ e^{−πc²}`.
- (b) On the generic fibre the theta sum over `cℤ` is `thetaR (c²)` (`hasSum_lattice`, through Mathlib's `jacobiTheta` and the
  vendored `jacobiTheta_I_mul_eq`), and `log thetaR (c²) = h0Ar (−log c)` (`h0_scale`). The chain `J_k = (c/p^k)ℤ` increases
  and exhausts `cℤ[1/p]` (`chain_mono`, `mem_zInvScaled_iff_chain`), and `h⁰(J_k) = h0Ar (−log c + k log p)` (`h0_chain`).
- (c) The dual of `J_k` is `(p^k/c)ℤ` (`dual_lattice`), with `h⁰ = h0Ar (log c − k log p)`. Riemann–Roch at level `k` is the
  sealed `arakelov_rr` at degree `−log c + k log p` (`rr_chain`). The dual of `cℤ[1/p]` is `{0}` (`dual_zInvScaled`), and the
  dual side tends to `0 = h⁰({0})` (`tendsto_dual_side`, from `ψ(t) ≤ e^{−πt}/(1 − e^{−πt})`, `psi_le`).
- (d) `h⁰(J_k) − k log p → −log c` (`renormalized_limit`). `c` and `pc` give the same point (`zInvScaled_mul_p`) with limits
  `−log c` and `−log c − log p` (`renormalized_moves`). The step `h⁰(J_{k+1}) − h⁰(J_k) → log p` (`increment_tendsto`): the
  only trace of `p` in the limit is the period of `C_p`, never a weight `p^{−m/2}`.

**Reading.** On the prime circles `h⁰` is the generic-fibre `h0Ar` read along the chain of cyclic subgroups, plus the period
`log p`. The Riemann–Roch door gains nothing on the primes this way. The prime terms of the explicit formula come from the
local traces (`knots_primes/`), not from `h⁰` of a divisor.

**Not touched** (outside the registered scope; none tested):
- Adelic theta sums with `p`-adic coset data. These are theta functions with characteristic, the Dirichlet-character side on
  `Y_ℚ`.
- Shift-invariant functionals of the chain, e.g. the periodisation `Σ_{j∈ℤ} h0Ar(−|d + j log p|)`. This is a genuine function on
  `C_p` built from `h0Ar`. By Poisson its Fourier modes sit on `2πn/log p`, the poles of the Euler factor at `p`. Whether any
  such functional carries `p^{−m/2}` was not asked.
- Connes–Consani's own Riemann–Roch for `Spec Z̄` over `𝕊`-algebras (not in this paper).
- Any definition of `h¹` other than through the dual lattice.

## Review (2026-11-08; Tom: "did you do it properly", "Lets get all of this into intake please")
**Checked and sound.**
- The paper was read in full: text of all 53 pages, with pp. 44–46 also read as images for the formulas.
- Every Lean file compiles with `lake env lean`, with no `sorry`. Every theorem's axioms are standard (`axioms.out`).
- The test was registered before any Lean (`2f4929ad`), and its verdict follows that rule.
- `lake build` passes, the forbidden scan is clean, and the lock check is ok. `FinalCheck` prints the expected `sorryAx` line.

**Slips, and what was done.**
1. **Stray record lines.** Commit `3913228a` also carried two lines from the `connes_quadratic` session: its `backlog.tsv` count
   for `Prop41.lean` (48 → 84) and its MANIFEST line. The shared files were checked before editing but not again before
   staging. That session committed `Prop41.lean` (84 theorems) in `41102eea`, so the record now matches a committed file; the
   commit was not amended. From here on, shared record files are staged hunk by hunk against a fresh diff.
2. **Duplicate file.** Parallel work was not checked before starting. A `LocalTerms.lean` duplicating
   `knots_primes/KnotsPrimes.lean` §A (the §9.2 local traces) was written and then deleted before any commit; item 2 above cites
   `knots_primes/` instead.
3. **Overclaims, corrected with this review.**
   - The literature note and the MANIFEST line said our Weil form "is" (9.2) through the sealed `ConnesRZ.explicit_formula`. That
     statement is about Prove2me's `weilDistribution`; the link to our `weilForm` is the intake `weilDistribution_conv_window`.
     Item 1 now says so.
   - The docstring of `increment_tendsto` said "the only trace of `p` left", which goes beyond its Lean. It now states the limit.
   - Two `Orbits.lean` docstrings were tightened to their Lean: the "`k`-th iterate" gloss on `vonMangoldt_eq_period` is gone,
     and "nonzero term" became "nonzero coefficient `Λ(n)n^{−½}`".
4. **The test was weak.** Checks (a)–(d) were facts expected before the run, so the registered rule left little room for a
   positive. The NEG closes only the plain extension: theta sums over `cℤ[1/p]` and their `p`-adic truncations. Untested:
   - shift-invariant functionals of the chain `J_k` on `C_p`, e.g. the periodisation `Σ_j h0Ar(−|d + j log p|)`, which are
     genuine functions on `C_p`;
   - coset thetas (the character side);
   - `𝕊`-algebra Riemann–Roch;
   - any other definition of `h¹`.
5. **Partial or thin extraction** (recorded, not changed).
   - Prop 2.9 is formalised only in the direction `⊆` for general divisors. `⊇` is done only for `θ(S)`, inside `theta_union`.
   - Thm 2.16's converse (every idempotent class is some `θ(S)`) is done only on divisor coefficients (`idempotent_iff`), not
     for isomorphism classes of groups.
   - `IsArithDiv` (Def 2.3's finiteness) is defined but used by no theorem. Prop 2.9 (`⊇`) and Prop 2.4 would need it.
   - `root_product_consistent` and `root_product_modEq` are `map_mul` and `Int.ModEq.mul`. They are faithful to the paper's
     one-line proofs and add nothing further.
   - Declaration docstrings carry the paper's section labels. That is fine in intake; they would be rewritten under the
     docstring rule before any freeze.
