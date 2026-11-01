# Door 4 LEDGER: the Casimir transfer, plus reflection / Hankel / Mertens (2026-11-01)

File: `Door4.lean` (this folder, 539 lines). Checked through the shared LSP at the pin (Lean v4.33.1, Mathlib 0df444a):
0 errors, 2 `sorry` warnings. No `lake build`. No `lake env lean` run on the final file: `pgrep -x lean` never fell
below 3 (5 to 7 processes, all idle LSP servers/workers of the four doors), so the "wait until fewer than 3" rule could not be met
in 8 minutes; one earlier `lake env lean` run on the first 25-line stub (with count 5, before I had the helper) compiled it
in 3 s. Everything after that went through the LSP. Nothing written outside this folder.

## Verdict in one line
The Casimir transfer is **literally RH** (proved both ways, `casimirTransfer_iff_rh`), and so is every positivity/limit
statement I could write that would imply it and is not about a fixed bounded level. The reflection and Mertens doors are
restatements. What the door produced that was not in the repo: an **exact explicit formula for the zero side of the Casimir
moments** (zero side = archimedean part + von Mangoldt sum, no Brandt datum anywhere), and an **RH-equivalent Hankel
criterion** in the Casimir coordinate with one open lemma. Neither moves RH; both say precisely why the Brandt tower cannot
supply a reason.

## Shape
```
RiemannHypothesis (Mathlib)  <-  rh_of_thesisRH  <-  RH.Thesis.RiemannHypothesis
 A. CasimirTransfer <-> RH.Thesis.RH                      (casimirTransfer_iff_rh; transfer = constant sequence)
 B. IharaRoot lam s, lam^2 <= 8  ==>  Casimir floor        (casimir_floor_of_ramanujan, generalises 167/41/83)
 E. m_0(a(1-a)) = (A'/A(a) - sum Lambda(n) n^{-a})/(2a-1)  (moment_zero_explicit)   <- zero side = prime side
 C. Hankel(moment C0) PSD for all h   <->   RH             (hankel_psd_iff_rh; ONE sorry, the converse)
 D. tower of Ramanujan levels: Hankel PSD at each level (LevelAtoms.hankel_posSemidef), PSD passes to the limit
    (hankel_posSemidef_of_tendsto), HankelLimit <-> RH (hankelLimit_of_rh + rh_of_hankelLimit), BrandtZeroTrace -> RH
 F. Mertens: MertensSqrt -> RH (sealed) ; RH -> MertensSqrt (Littlewood, ONE sorry)
```

## Filled (all `#print axioms` = `[propext, Classical.choice, Quot.sound]`, via lean_verify)
| name | statement (short) |
|---|---|
| `rh_of_thesisRH` | `RH.Thesis.RiemannHypothesis -> _root_.RiemannHypothesis` (sealed `RH.riemann_hypothesis_of_zeta_ne_zero` + `riemannZeta_ne_zero_of_one_le_re`). Did not exist as a named bridge. |
| `casimirTransfer_of_rh`, `casimirTransfer_iff_rh`, `rh_of_casimirTransfer(_mathlib)` | `CasimirTransfer` (stated for `IsNontrivialZero`) is equivalent to RH. The transfer is not a reason, it is RH. |
| `normSq_of_ihara_quadratic`, `casimir_floor_of_ramanujan` | any real `lam` with `lam^2 <= 8` and any root `u` of `2u^2 - lam u + 1`: `normSq u = 1/2`; hence every Ihara root `2^{-s}` of a Ramanujan eigenvalue has `C(s)` real and `>= 1/4`. Generic version of `casimir_floor_167/41` (no matrix). |
| `summable_hadamard_term` | for real `s < 0` or `s > 1`, `sum_rho m_rho (1/(s-rho) + 1/rho)` is summable (bound by `m_rho/|rho|^2`, from the sealed `xiZeros_summable_divisor_inv_sq`). The sealed Hadamard log-derivative theorem does not expose summability. |
| `xi_ne_zero_real`, `logDeriv_xi_one_sub` | `xi` has no real zero outside `[0,1]`; `(xi'/xi)(1-s) = -(xi'/xi)(s)`. |
| **`moment_zero_eq_logDeriv`** | `moment (a(1-a)) 0 = logDeriv xi a / (2a-1)` for real `a > 1` (so `C0 = a(1-a) < 0`). Partial fractions `1/(C(rho)-C0) = (1/(2a-1))(1/(a-rho) - 1/((1-a)-rho))` against the sealed `logDeriv_xi_eq_add_tsum`. |
| `xi_eq_archFactor_mul`, `archFactor_differentiableAt`, `archFactor_ne_zero`, `logDeriv_xi_real` | `xi = archFactor * zeta` on `Re s > 0`, `archFactor s = s(s-1)/2 * Gammaℝ s`; `xi'/xi = archFactor'/archFactor + zeta'/zeta` at real `a > 1`. |
| **`moment_zero_explicit`** | `moment (a(1-a)) 0 = (logDeriv archFactor a - LSeries Lambda a) / (2a-1)`. The sum over the zeros of `1/(C(rho) - C0)` is an archimedean term plus `sum Lambda(n) n^{-a}`: Weil's explicit formula at one test function, with the von Mangoldt function on the prime side. |
| `hankel_posSemidef_of_atoms` | positive real atoms give a PSD complex Hankel matrix. |
| `isClosed_posSemidef`, `hankel_posSemidef_of_tendsto` | PSD matrices are closed; moment-wise limits of PSD Hankel matrices are PSD (any nontrivial filter). |
| `hankel_moment_posSemidef_of_rh` | RH implies every Hankel matrix of the Casimir moments is PSD (strengthens the sealed `det_hankel_mem_cone_of_rh`, which gives only determinants). Via `atom_mem_cone_of_rh`, finite sets of zeros, closure. |
| `LevelAtoms`, `LevelAtoms.ofIhara`, `LevelAtoms.hankel_posSemidef` | finite-level data (floor values, nonnegative weights); built from Ramanujan Ihara roots; PSD Hankel at every finite level. This is everything Ramanujan buys. |
| `hankel_psd_of_hankelLimit`, `rh_of_hankelLimit(_mathlib)`, `hankelLimit_of_brandtZeroTrace`, `rh_of_brandtZeroTrace` | the tower route, conditional on `BrandtZeroTrace` and the one open Hankel converse. |
| `hankelLimit_of_rh` | RH implies the limit statement (exhaustion of the zero set by finite sets, `Equiv` to `Fin n`). So `HankelLimit` is exactly RH, no stronger. |
| `rh_of_mertensSqrt_mathlib` | sealed `rh_of_mertensSqrt` in Mathlib form. |

## Open sorries (exactly two)
1. `rh_of_hankel_moment_posSemidef (C0 : R) (hC : C0 < 0) (hpsd : forall h, (hankel (moment C0) h).PosSemidef) : RH.Thesis.RiemannHypothesis`.
   **True, and RH-strength** (with `hankel_moment_posSemidef_of_rh` it makes `hankel_psd_iff_rh`; one `C0 < 0` suffices because
   whether the atom `r = 1/(C(rho)-C0)` is real does not depend on `C0`). It is the hard direction of a Hamburger-type
   statement: the moment sequence of the zeros is a Hamburger moment sequence iff all atoms are real.
   Proof sketch, not formalised, believed correct: PSD of all Hankel matrices says `Q(p) = sum_rho m_rho r_rho p(r_rho)^2 >= 0` for every
   real polynomial `p`. Suppose some atom `r0` is non-real (off-line zero; real zeros in the strip do not exist, sealed `xiZero_im_ne_zero`,
   and `Im C(s) = Im s (1 - 2 Re s)`). Take `p = (a + b x) * prod_{|r_rho| >= eps, r_rho not in {r0, conj r0}} (x - r_rho) / norm`.
   The linear factor `a + b x` takes any complex value at `r0` (`r0` non-real), so `Re(r0 p(r0)^2)` can be made `-1`.
   For `|x| < eps` the ratio `|p(x)|/|p(r0)|` is bounded independently of `eps` (factors with `|r_rho| < 0.37 |r0|` are `<= 1`, the finitely
   many others are a fixed constant). The tail is `<= C sum_{|r_rho| < eps} m_rho |r_rho| -> 0` (from `|r_rho| <= K/|rho|^2` and
   `xiZeros_summable_divisor_inv_sq`). So `Q(p) < 0` for small `eps`, contradiction. Estimated 250 to 400 lines (finite products over `Finset XiZeros`
   with multiplicity, conjugate pairing, the uniform bound). Plausibly attackable as a stand-alone lemma, but it only converts the door
   into the equivalence "RH <-> Casimir moments are a Hamburger sequence"; it does not make the hypothesis side easier. Not attempted beyond the sketch.
2. `mertensSqrt_of_rh (h : RH.Thesis.RiemannHypothesis) : MertensSqrt`. **True** (Littlewood 1912; Titchmarsh 14.27: RH gives
   `M(x) = O(x^{1/2 + eps})`), needs Perron's formula and zero-density bounds; Mathlib has neither; hundreds of lines. Only its role matters:
   with the sealed converse the Mertens door is an equivalence, so it adds no independent content. Not attackable here.

Not a sorry but the real wall: `BrandtZeroTrace C0` (a definition in `Door4.lean`, section D). As written (arbitrary Ramanujan spectra,
arbitrary weights and lifts) it is **equivalent to RH** (`rh_of_brandtZeroTrace`; under RH take the levels to be exhaustions of the zero set,
`lam = 2 sqrt 2 cos(gamma log 2)`, `s = rho`). With `lam j` forced to be the photon-free spectrum of an actual Brandt matrix `B_2(p_j)` and uniform
weights it is **false** (next section). There is no intermediate, true, non-RH-strength statement between them that I could find.

## Why no arithmetic reason is hiding in the level tower (the honest analysis)
* **The transfer is RH-strength as stated.** `CasimirTransfer` for an off-line zero asks for real floor points `C(t_k) -> C(rho)`, but `C(rho)` is not real
  (`Im C = Im s (1 - 2 Re s) != 0`), and the floor is closed. So the transfer holds exactly when RH does. For an on-line zero it is trivially true
  (constant sequence) and, independently of zeta, true from Serre density: Hecke angles at level `p -> inf` are dense in `[0, pi]` and the lifts
  `t = (+-theta + 2 pi k)/log 2` come within any `eps` of any real `gamma`. The tower has no way to see which `gamma` are zeros.
* **Equidistribution points the wrong way (Serre 1997).** For fixed `q = 2` the empirical measure of the photon-free eigenvalues of `T_2` at level `p`
  converges, as `p -> inf`, to the absolutely continuous `2`-adic Plancherel measure on `[-2 sqrt 2, 2 sqrt 2]`. Through the (any) lift to `s`, the Casimir atoms
  `r = 1/(C - C0)` then converge to an a.c. measure, never to the zero measure, which is atomic. Both are determinate (compact support), so no
  normalisation and no lift rule makes the Hankel moments converge to `moment C0 k`. `BrandtZeroTrace` with the actual Brandt spectra is false for this
  reason (and the lift is a free choice in the period lattice, which the data does not determine).
* **zeta is in the photon part (sealed `sigma_localization`).** The Eichler-Selberg/Brandt trace formula's divisor-sum term is `sigma_1(n)`, with
  `L(sigma_1, s) = zeta(s) zeta(s-1)`. That term is the Eisenstein (photon) eigenvalue `q + 1`, which the photon-free Casimir atoms exclude by
  construction. The cuspidal side of the trace formula has Hurwitz class numbers and no zeta zero. The thesis's own `ClassicalRH/EichlerSelberg.lean`
  states the trace formula as an axiom that only says *an Eisenstein eigenvector exists* (a note in the file says the full formula would give eigenvalue `Norm v + 1`);
  it says nothing about zeros. I did not import it.
* **`moment_zero_explicit` shows what the right trace formula would have to be.** The zeros' Casimir moments are Dirichlet series in `Lambda(n)` over *all* `n`
  (the derivatives in `C0` give `sum Lambda(n) (log n)^j n^{-a}` against explicit gamma terms). Finite-level Brandt data at fixed `q = 2` enters only through
  closed walks on a tree (Kesten-McKay), which have no `Lambda(n)`. A link would have to use all Hecke operators `T_n` at once, with the von Mangoldt weights,
  and that is the Weil explicit formula again (Connes' trace formula), not the Ramanujan tower.
* The Ricci gap (sealed `RicciBrandt167.ricci_gap_eigen`, `3 - 2 sqrt 2`) is a statement about one finite graph; see the OAI check below.

## Reflection door
`rh_iff_reflect_fixed` (reflection `s -> 1 - conj s` has only fixed points) is the same fixed-set statement as `casimir_floor_iff`; no new content, nothing added.

## OpenAI geometry check (Tom: "you don't see the calabi manifolds"), `OAI/Geometry/`
Looked at `RCD/Main.lean`, `PrescribedRicci/`, `PrescribedPotential/` (Calabi estimates, Chern-Lu inequalities, Bochner formulas), `SmoothYau/Spectrum/`.
No Lichnerowicz theorem, no first-eigenvalue lower bound from a Ricci bound, no spectral-gap statement of any kind (grep for
lichnerowicz / spectral gap / first eigenvalue / Cheeger / Bakry: only "Bakry" hits inside RCD harmonic-coordinate estimates). Contents are local regularity (bi-Lipschitz
charts at regular RCD points, `C^3` Calabi estimates for Monge-Ampere, Bochner formulas in charts). Nothing is a continuous analogue of the floor `C >= 1/4`
and nothing carries the graph Ricci gap to a limit. The only transferable item is `SmoothYau/Spectrum/CompactPerturbedEigenvectors.lean`
(`compact_perturbed_eigenvectors`: if `S_n -> T` in operator norm, `S_n z_n = mu z_n`, `mu != 0`, then `T` has eigenvalue `mu`): upper semicontinuity of the point spectrum for compact operators.
That is the wrong direction for the transfer (we need zeros to be limits of finite-level data, i.e. lower semicontinuity, which needs self-adjointness and a limit operator whose
spectrum is the zeros; that operator is the Hilbert-Polya operator). Nothing ported (v4.34 to v4.33 drift not tested).

## Other doors read (round 2)
* Door 1 ledger (`widen_core` as matrix inertia): RH-strength, two sorries (`noNegPlane_step`, `ghost_approx`). No overlap with mine.
* Door 2 ledger (`EvenSectorPositive <-> RH`, `KreinRep`): structurally parallel to `hankel_psd_iff_rh`. Door 2's `KreinRep` is "weilForm = integral of ghat^2 against a positive
  measure"; mine is "Casimir moments = moments of a positive measure". Both are RH-equivalent positive-measure representations at different test-function families;
  neither derives from the other, and the same hard direction (positive representation implies location of zeros) is open in both. Retry of my sorry 1 after reading them: no change
  (Door 2's easy direction `evenSectorPositive_of_rh` has the same shape as my `hankel_moment_posSemidef_of_rh`).
* Door 3 had no LEDGER.md when I looked (`Door3.lean`, `Door3Gas.lean`, scratch only).

## Is anything plausibly attackable?
* Sorry 1 (the Hankel converse): yes in the sense that it is a true, self-contained lemma with a rigorous finite-polynomial proof (sketch above, 250 to 400 lines).
  It would give Lean the equivalence "RH <-> the Casimir moment sequence of the zeros is Hamburger". It would not shorten the road to RH.
* Sorry 2 (Littlewood): true, classical, heavy infrastructure; no value for the door.
* `BrandtZeroTrace`, the Casimir transfer, the Mertens door: not attackable (equivalent to RH, or false with the arithmetic data).
* The one genuinely new object is `moment_zero_explicit`. If someone wants a Casimir-coordinate positivity criterion that can be tested on **primes alone**, it is this: the sequence
  of `C0`-derivatives of `a -> (archFactor'/archFactor(a) - sum Lambda(n) n^{-a}) / (2a - 1)` is a Hamburger sequence iff RH. That is a Li/Keiper-type criterion in a new coordinate
  (the Stieltjes-function property of the log-derivative of xi in the variable `C = s(1-s)`), checkable numerically to any order from `Lambda(n)`. No receipt was run (no sage/python
  numerics; rules); a Hankel-determinant sign scan of those moments, with a registered proposal first, would be the natural experiment.
