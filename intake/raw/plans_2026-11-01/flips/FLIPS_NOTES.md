# Flips: the AHK deformation principle applied to widen_core (2026-11-01)

Tom: "yes do it". The brief: attack the open core with the one technique known to prove a Hodge index theorem without a
geometric object, the flip induction of Adiprasito–Huh–Katz (Annals 2018) and Brändén–Huh's Lorentzian polynomials.

File: `Flips.lean` (namespace `RH.Flips`, 635 lines). It has no `sorry`, no errors and no warnings at the pin. Every
theorem depends only on `[propext, Classical.choice, Quot.sound]`. See `LEDGER.md` for the list.

## 0. Verdict

- **The principle is proved, and so is its transfer to windows.** Along a continuous path, a photon-free form that is
  semidefinite at the start and non-degenerate all along is definite all along. The windowed version runs from the sealed
  level-2 base case to any family of level-`(n+1)` windows, and ends in `PFSpan`, index one, and `PFMat n φ`
  (via `gram_succ`).
- **The reduction does not lower the strength.** "Non-degenerate along the path" is not weaker than RH:
  - Along a fixed path it is equivalent to "definite along the path". This is a theorem: `pdOn_path_iff`.
  - Taken over all spans it is literally definiteness. This is a theorem: `psdOn_of_anisotropic`.
  - Taken over one canonical Galerkin chain it is equivalent to RH. This uses classical analysis that is not in Lean:
    strict positivity under RH, density, and continuity.
- **AHK's mechanism for proving non-degeneracy has no window analogue.** That mechanism is hard Lefschetz, obtained from
  an orthogonal decomposition of the flip into smaller pieces where HR holds by induction on dimension. For windows, the
  decomposition `V_{n+1} = V_n ⊕ V_n^⊥` has an O(1) cross term. That cross term is the measured failure of K2/K3 in
  `compute/receipts/2026-11-01_widen_budget/RESULTS.md`.
- **The de Bruijn–Newman path has the same structure, with zero margin.** RH is equivalent to "no collision on
  `(0, t₁]`", and collisions do occur at every `t < 0` (Rodgers–Tao).

## 1. Translation

| AHK (matroid Chow ring) | windows (rh-lean) |
|---|---|
| the degree-1 form `(x, y) ↦ deg(x · y · ℓ^{d-2})` on `A¹` | the arch+prime Gram form `A₀ = gram x φ` on a window span |
| ample class `ℓ` | the photon `x₀ = A₀⁻¹c` (pole direction; `Hodge.lean` §2: `photon_is_ample_class`) |
| HR in degree 1: signature `(1, n−1)`, negative on `ℓ^⊥` | index one: `A₀ ≥ 0` on `c^⊥`, one negative direction (`pfSpan_iff_index_le_one`, sealed) |
| hard Lefschetz in degree 1 / Poincaré duality | `A₀` non-degenerate on `c^⊥`. Sufficient: `det A₀ ≠ 0` and `R = c·x₀ ≠ 0` (`nondegOn_of_det_ne_zero`) |
| path of ample classes in a fixed ring | the **dilation path** `t ↦ φ^t = ψ(· log 2 / log t)`, `t ∈ [2, n+1]`: dimension fixed, form and photon both move |
| a flip `Σ₋ → Σ₊` (the ring changes) | adding support `L ↦ L + ε`. At a prime power `m` the term `Λ(m) m^{-1/2} A(log m)` switches on at the endpoint, where it is 0 (`crossAutocorr_endpoint_zero`), so the change is continuous |
| smaller pieces (stars and links of rays; HR by induction on rank) | **none**. The only "smaller" objects are lower levels of the same form, which is the circularity of door 1 and the ghost |
| orthogonal decomposition `A(Σ₊) = A(Σ₋) ⊕ ⊕ₖ xᵏ A(star)` | `V_{n+1} = V_n ⊕ V_n^⊥` is **not** orthogonal for `W`. The cross term `2B(Πg, g − Πg)` is O(1) (receipt, K2: λ_min = −0.59 … −1.13) |

### Answers to the brief's questions
- **What is a flip?** The right analogue is the continuous support increase `L ↦ L + ε`, realised as dilation. Adding one
  prime power is not a discrete jump of the Gram matrix: on level-`(n+1)` windows the new prime term is 0 at the endpoint
  (sealed `gram_succ`), and inside a dilation path it enters continuously.
- **What plays hard Lefschetz?** Non-degeneracy of `A₀(t)` on `c(t)^⊥`. Via `nondegOn_of_det_ne_zero`, this is
  "Poincaré duality" (`det A₀(t) ≠ 0`) plus a non-isotropic photon (`R(t) ≠ 0`). The receipt has `R = −1/2` to 7 digits
  at every level, so the photon half has visible slack. All the delicacy sits in `det`, i.e. in the photon-free ground
  state `λ`.
- **What plays the smaller pieces?** Nothing. See §3.
- **Is there a continuous path from level 2 to level `n+1`?** Yes, dilation: `isWindow_dilate`, `dilFam_undilate`,
  `isWindow_undilate`. Every level-`(n+1)` family is the end of exactly one such path from a level-2 family.
  - Continuity of `t ↦ (gram t φ^t, poleVec φ^t)` is stated as `DilationContinuous` and **not proved here**.
  - Expected proof: the pole term and arch term by dominated convergence, using `archKernel_abs_le` and `cosTransform_decay`.
  - The prime sum is `Σ_{m ≤ t} Λ(m) m^{-1/2} s A_{ψ_i,ψ_j}(log m / s)` with `s = σ t`. It is continuous across each `m`
    because `A(log 2) = 0`.
  - The entries are `C^∞` in `t` but **not analytic**: windows have compact support. So `det A₀(t)` can touch 0 without
    isolated zeros, and no analytic-continuation argument applies.
- **The crux.** Yes: photon-free positivity fails only through a zero-eigenvalue crossing.
  - `exists_threshold`: if the form is definite at `a` and not semidefinite at `b`, there is a `t*` where it is
    semidefinite and degenerate.
  - `exists_degenerate_of_not_pfMat` is the windowed form: if `PFMat n φ` fails, then somewhere on `[2, n+1]` the dilated
    family has a null ground state in the radical of the photon-free form.
  - This is the matrix sharpening of `paths/FirstFailure.lean`. The minimal counterexample is always preceded by an exact
    degeneracy at some real support `t* ≤ n + 1`.
  - So widen_core ⟸ "the photon-free Weil form never becomes degenerate as the support grows". That is
    `pfMat_of_nondeg_dilation` per family and `widenCore_of_dilation_galerkin` on a canonical chain.

## 2. Is "never degenerate" weaker than RH? No.

1. **Along one path, an equivalence (Lean).** `pdOn_path_iff`: (definite on `[a,b]`) ⟺ (semidefinite at `a` and
   non-degenerate on `[a,b]`). The two hypotheses differ only in kind. Non-degeneracy is an open condition, whose failure
   set is the hypersurface `{det = 0}`; definiteness is a sign condition.
2. **Over all spans, definiteness (Lean).** `psdOn_of_anisotropic`: a form with no isotropic vector in `c^⊥` and one
   positive vector is semidefinite.
   - Non-degeneracy of every one-dimensional span is exactly anisotropy. So "non-degenerate on every finite span" is
     already RH-strength at each level, with no path at all.
   - This is why `NondegAlong` is quantified per family, and why the global form uses one canonical chain.
   - Over all families it is not even satisfiable as written: a dependent family, or the zero family, is degenerate. So
     no "for all families" version is offered.
3. **On a canonical chain, equivalent to RH (classical, not in Lean).**
   - (⟸) Assume RH. For nonzero pole-free `g`, `W(g) = Σ_γ |ĝ(γ)|² > 0`: `ĝ` has exponential type, so it has `O(T)`
     zeros, while ζ has `~ T log T / 2π`. So the Gram form of a linearly independent family is positive definite on
     `c^⊥` at every support, hence non-degenerate.
   - (⟹) `widenCore_of_dilation_galerkin`, then the sealed `riemannHypothesis_of_matrices`.
4. **Margins.** The photon-free determinant contains the factor `λ(t)`. The receipt has `λ(2) = 0.547`,
   `λ(3) = 9.5e−4`, `λ(4) ≈ 1e−7`, `λ(8) ≈ 1e−26` (only `n = 2` is converged).
   - "Never degenerate" asks a function that collapses super-exponentially towards 0 never to reach it. That is the same
     edge as positivity: there is no slack.
   - In AHK, by contrast, hard Lefschetz is an exact algebraic statement with integer data, proved separately from HR.
5. **Relation to door 1.** `noNegPlane_step` (door 1) is the index half. `exists_degenerate_of_not_pfMat` says the index
   half fails only after a degenerate support. Neither statement is easier than the other.

## 3. Why AHK's way of proving hard Lefschetz does not transfer

AHK do not get hard Lefschetz from analysis. They get it from structure:
- **(a) A graded ring with a Lefschetz operator.** Multiplication by `ℓ` maps `A^k → A^{d−k}`. Windows carry one
  bilinear form and no product with degrees: no `A^k`, no Lefschetz map. The only degree that exists is the degree-1
  form, where hard Lefschetz reduces to Poincaré duality, which is `det ≠ 0` here.
- **(b) The flip decomposition is orthogonal for the Poincaré pairing.** So non-degeneracy of the pieces gives
  non-degeneracy of the whole.
  - The window analogue `V_{n+1} = V_n ⊕ V_n^⊥` carries the archimedean non-locality as a cross term of size O(1).
  - Receipt facts: K2 is refuted at every decided `n`. "The negative part is the nonlocal cross term
    `2B(Πg, g − Πg)`, not arithmetic", and it appears with the same size in the control.
- **(c) Induction on dimension.** The pieces are Chow rings of smaller matroids: different, smaller objects. The window
  "pieces" are the same form at lower support, so the induction is on support. That is widen_core itself, and the ghost
  split is circular (`doors/ghost`).
- **(d) Brändén–Huh.** Lorentzian polynomials certify signature `(1, n−1)` for every Hessian of a polynomial whose support
  is M-convex with nonnegative coefficients. The closure properties come from the M-convex support and positivity of
  coefficients.
  - The Weil form has negative prime coefficients (`−2Λ(m)m^{-1/2}`). Its "support" is the continuum of windows, not a
    discrete M-convex set.
  - The degree-2 Lorentzian shadow in rh-lean is log-concavity, i.e. the Turán inequalities, proved in `jensen/`.
  - Lorentzian closure under the operations that build higher Jensen polynomials is exactly what would be needed, and it
    is RH (Pólya / GORZ).

## 4. Candidate "hard Lefschetz for windows"

| candidate | what non-vanishing gives | status |
|---|---|---|
| `D(t) = det A₀(φ^t)` with `R(t) ≠ 0` | non-degeneracy on `c^⊥` (`nondegAlong_of_det`) | equivalent to RH on a canonical chain. `C^∞`, not analytic, in `t`. Super-exponentially small margin |
| leading compressed minors `D_1(t), …, D_N(t)` on a Galerkin flag | each is a sign constant along the path (`pos_of_ne_zero_path`). By Sylvester's criterion, all positive ⟺ definite | the same statement in determinant form. Equally sharp |
| Atkin–Lehner log-ratio `φ = (log Q − log P)/8`, Wronskian `P dQ − Q dP` | monotonicity of `φ`: a 2×2 determinant that never vanishes | the 2-dimensional case of the same principle. Per `collab/SETH_BRANCH.md`, no proved identification of P, Q with zeta or with the Weil form exists. Nothing to transfer |
| de Bruijn–Newman: no double zero of `H_t` on `(0, t₁]` | real-rootedness persists. Degree-2 shadow: `realRooted_of_no_collision` | §5. Equivalent to RH, with zero margin at `t = 0` |

## 5. The de Bruijn–Newman path as a second flip path

- **Normalisation.** `H_t(z) = ∫₀^∞ e^{t u²} Φ(u) cos(zu) du` (`polya/Polya.lean`). The thesis's `lambda_le_eighth`
  (`RHClose.DeBruijnStrip`, read only in its own summary, not checked here) is de Bruijn's 1950 bound: `Λ ≤ 1/8` in this
  normalisation, `1/2` in Rodgers–Tao's.
  - Sharper published bounds: Polymath15 `Λ ≤ 0.22`, Platt–Trudgian `Λ ≤ 0.2`, both in Rodgers–Tao's normalisation.
  - The sealed door is `RH.Thesis.Polya.rh_of_realRooted_near_zero`.
- **Collision is the only exit.**
  - For `t > 0`, all but finitely many zeros of `H_t` are real and simple (Ki–Kim–Lee). So as `t` decreases, zeros cannot
    escape through infinity.
  - Real-rootedness can then be lost only through a collision (a double real zero), followed by a complex pair. This is
    exactly the degeneracy.
  - Hurwitz at `t = 0` gives RH from real-rootedness for `t ↓ 0`.
- **No collision ⟺ RH.**
  - (⟹) as above.
  - (⟸) If `H_{t₀}` is real-rooted, then `H_t` has only simple real zeros for `t > t₀` (de Bruijn; Csordas–Smith–Varga).
    RH gives `t₀ = 0`.
  - So "no collision on `(0, t₁]`" is not weaker than RH.
- **The margin is exactly zero.**
  - Rodgers–Tao (`Λ ≥ 0`): for every `t < 0` there are non-real zeros. Collisions happen arbitrarily close to `t = 0`
    from below.
  - Lehmer pairs at `t = 0` are near-collisions.
  - Going backward in `t`, the zero dynamics `ż_k = 2 Σ_{j≠k} 1/(z_k − z_j)` is attracting, so collisions are the generic
    fate.
  - The path runs in the direction where nothing protects non-degeneracy. RH says the first collision happens exactly at
    `t = 0` and not before.
  - Of the two paths, this one is the sharper "just before collapse". The window path is strictly definite at every
    finite support under RH; it degenerates only asymptotically (`λ → 0`).

## 6. What would be needed to use this

1. Prove `DilationContinuous`. It is analytic, not RH-strength, and is a self-contained work item, likely 300–600 lines.
   This would make `pfMat_of_nondeg_dilation` depend on `NondegAlong` alone.
2. Find an independent source of non-degeneracy: an exact identity forcing `det A₀(t) ≠ 0`, the role played by AHK's
   orthogonal decomposition. Neither the receipts nor the structure (non-local kernel, no grading) suggest one.
3. Not tried: a `W`-orthogonal flag of `V_{n+1}`, the closest analogue of the orthogonal flip decomposition.
   `W`-Gram–Schmidt produces one exactly when every step of the flag is non-degenerate, which is the hypothesis itself.

## 7. Not done

- No `lake build`. All compiles were single `lake env lean` runs and LSP diagnostics on this file.
- The full Sylvester law (constancy of the number of negative eigenvalues for every index `k`) is not formalised. The
  index-0 case on `c^⊥` is what widen_core needs. Index one for the whole `A₀` follows through the sealed
  `pfSpan_iff_index_le_one` (`index_le_one_of_dilation`).
- No `compute/` experiment was run. The numbers quoted are from the existing receipt `2026-11-01_widen_budget`.
