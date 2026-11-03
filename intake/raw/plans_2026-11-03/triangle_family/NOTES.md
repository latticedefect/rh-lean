# Every hyperbolic triangle group (p,q,r): the non-hyperbolic kernel, the group dependence, Bring/Klein/Bolza (2026-11-03)

Tom: "Bring's curve should be for the hyperbolic difference depending on the D and the E8 spectrum and group depending on the D",
"try it in lean". Extends `../triangle_geometric/` (`NOTES.md`, `TriangleGeometric.lean`, `Scattering.lean`) from the (2,3,n) ladder to
every triangle group. Lean: `TriangleFamily.lean` (this folder; intake, not built; checked with lean-lsp only; `lean_verify` on the
main theorems: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/axiom/`native_decide`/`partial def`/`#eval`). Parts 0-5 are a
verbatim copy of `TriangleGeometric.lean` and Part S a verbatim copy of `Scattering.lean` (intake files are not modules); Parts 6-8 are new.
Conventions (Selberg normalisation, `ellipticTerm m = ellipticKernel m / 2`, `g(u) = (1/2pi) int h e^{-iru}`) are those fixed in
`../triangle_geometric/NOTES.md` section 1 and are **not re-checked against the books** here (same status as there).

## 1. Result in one paragraph

For `p q s : N∞` (`⊤` = cusp) let `nhKernel p q s r = (Area/4pi) r tanh(pi r) + E_p + E_q + E_s`, `Area = 2pi(1 - 1/p - 1/q - 1/s)`,
`E_m = ellipticTerm m` (`E_⊤ = 0`: a cusp enters through the parabolic term). Then

    nhKernel p q n r  -  nhKernel p q ⊤ r  =  -(r tanh(pi r))/(2n) + E_n(r)         for every p, q   (nhKernel_sub_cusp)

so the corners p, q cancel exactly, and the whole (2,3,n) theory (pointwise limit, uniform bound, dominated convergence, remainder
against the cusp's psi-term) holds verbatim for every (p,q): `nhKernel_sub_cusp_limit`, `nh_geometric_limit`, `nh_remainder_vs_cusp`,
all with the **same** limit `-(1/2pi)[Re psi(1/2+ir) + log 2pi]` and the same `g(0) log n`. The group enters only through the
**cusp kernel** `nhKernel p q ⊤` (and, at finite n, the rung kernel), and two groups differ by the closed form of `nhKernel_corner_diff`.

## 2. What is proved (`TriangleFamily.lean`, namespace `RH.Plans.TriangleFamily`)

| Part | Lean name | Content |
|---|---|---|
| 6 | `nhKernel`, `groupArea`, `invOrd`, `ellTerm` | orders in `N∞`; `invOrd ⊤ = 0`, `ellTerm ⊤ = 0` |
| 6 | `nhKernel_two_three_coe/top` | `nhKernel 2 3 n = triKernel n`, `nhKernel 2 3 ⊤ = pslKernel` (the old file is the (2,3,·) slice) |
| 6 (a) | `nhKernel_sub_cusp`, `groupArea_sub_cusp` | exact difference above; `Area(p,q,n) - Area(p,q,∞) = -2pi/n` |
| 6 (a) | `nhKernel_sub_cusp_eq_tri`, `nhKernel_ladders_coincide` | the difference does not depend on (p,q): the subtracted ladders `(p,q,n)` and `(p',q',n)` coincide termwise |
| 6 (a) | `nhKernel_sub_cusp_limit`, `nh_geometric_limit`, `nh_remainder_vs_cusp` | pointwise / integrated / against-the-cusp limits, any (p,q) (`h`, `r h` integrable) |
| 6 (b) | `nhKernel_corner_diff` | `nh(p,q,s) - nh(p',q',s) = identity(2pi(1/p'+1/q'-1/p-1/q)) + E_p+E_q-E_p'-E_q'`, any `s` |
| 6 (b) | `nhKernel_cusp_diff_eq_rung_diff` | `nh(p,q,⊤) - nh(p',q',⊤) = nh(p,q,n) - nh(p',q',n)` for every n |
| 6 (b) | `nhKernel_two_four_sub_two_three(_closed)`, `groupArea_two_four_sub_two_three` | `(2,4,s) - (2,3,s) = r tanh(pi r)/24 + [(cosh(pi r/2)/(4 sqrt2) + 1/16) - cosh(pi r/3)/(3 sqrt3)]/cosh(pi r)`, every s (finite or cusp); area difference `pi/6` |
| 7 | `ellipticTerm_two/three/four/five/seven/eight` | closed forms (section 3) |
| 7 (c) | `nhKernel_bring`, `nhKernel_klein`, `nhKernel_bolza` | non-hyperbolic kernels in closed form (section 3) |
| 7 (c) | `groupArea_bring/klein/bolza/icosahedral`, `isHyperbolic_*`, `not_isHyperbolic_icosahedral`, `groupArea_pos` | areas `pi/10, pi/21, pi/12`; `(2,3,5)` has "area" `-pi/15` and is not hyperbolic |
| 7 (c) | `bring_riemann_hurwitz`, `bring_euler`, `klein_/bolza_riemann_hurwitz`, `genus_of_degree`, `icosahedral_euler` | `120 * Area(2,4,5) = 12 pi = 4pi(4-1)` (genus 4, `S_5`); `168 * pi/21 = 4pi*2`; `48 * pi/12 = 4pi*1`; `60(1/2+1/3+1/5-1) = 2` (sphere, `A_5`) |
| 8 | `HyperbolicData T`, `SpectralData T`, `TraceFormula adm D`, `IsCompactData`, `AdmIntegrable` | structures / Props, **no proof of the trace formula** (section 5) |
| 8 | `nhKernel_continuous/bound`, `integrable_h_nhKernel` | `h * nhKernel` integrable when `h`, `r h` are |
| 8 | `ladder_identity`, `ladder_limit` | the two trace formulas subtracted (conditional): `[S_n - S_inf^disc] - [Hyp_n - Hyp_inf] = int h (nh_n - nh_inf) + Cont_inf - Par_inf`, and its `n -> ∞` limit with `g(0) log n` removed |
| 8 | `hypDiff_limit`, `spectralLimit_of_hypDiff_limit` | `SpectralDifferenceLimit σ` <=> convergence of `Hyp_n - Hyp_inf`; limit `σ - (L + Cont_inf - Par_inf)` |
| 8 | `cont_scattering_integrated`, `ladderLimit_add_cont` | integrated `cont_density_split`; `L(h) + int h (Gamma-part + zeta-part) = -g(0) log(2pi^2) + zetaPart h` (Gamma-parts cancel) |
| 8 | `hypDiff_limit_zeta`, `hypDifference_carries_primes` | the exact implication of section 5 |

Conventions of the Lean statements: `ellTerm m = ellipticTerm m.toNat`, `invOrd m = (m.toNat)⁻¹` (so `1/⊤ = 0`; junk value `0` at `m = 0`, which
a triangle group never has: `TriType.IsHyperbolic` requires all orders `>= 2` and `1/p+1/q+1/r < 1`).

## 3. Closed forms (all Lean, `E_m = ellipticTerm m`; each integrates to `(m - 1/m)/12`, checked numerically to 1e-12 inline, not in Lean)

    E_2 = 1/(8 cosh pi r)
    E_3 = cosh(pi r/3) / (3 sqrt3 cosh pi r)
    E_4 = (cosh(pi r/2)/(4 sqrt2) + 1/16) / cosh pi r
    E_5 = (cosh(3 pi r/5)/sin(pi/5) + cosh(pi r/5)/sin(2pi/5)) / (10 cosh pi r)
    E_7 = (cosh(5 pi r/7)/sin(pi/7) + cosh(3 pi r/7)/sin(2pi/7) + cosh(pi r/7)/sin(3pi/7)) / (14 cosh pi r)
    E_8 = (cosh(3 pi r/4)/sin(pi/8) + sqrt2 cosh(pi r/2) + cosh(pi r/4)/sin(3pi/8) + 1/2) / (16 cosh pi r)

(the term `k` and `m-k` of the defining sum are equal, so the sum halves.)

| group | Area | identity density `(Area/4pi) r tanh` | non-hyperbolic kernel (`nhKernel_*`) |
|---|---|---|---|
| **Bring (2,4,5)** | `pi/10` | `r tanh(pi r)/40` | `r tanh(pi r)/40 + [3/16 + cosh(pi r/2)/(4 sqrt2) + (cosh(3pi r/5)/sin(pi/5) + cosh(pi r/5)/sin(2pi/5))/10] / cosh pi r` |
| **Klein (2,3,7)** | `pi/21` | `r tanh(pi r)/84` | `r tanh(pi r)/84 + [1/8 + cosh(pi r/3)/(3 sqrt3) + (E_7 numerator)/14] / cosh pi r` |
| **Bolza (2,3,8)** | `pi/12` | `r tanh(pi r)/48` | `r tanh(pi r)/48 + [1/8 + cosh(pi r/3)/(3 sqrt3) + (E_8 numerator)/16] / cosh pi r` |
| PSL2(Z) (2,3,∞) | `pi/3` | `r tanh(pi r)/12` | `pslKernel` (old file) |

Integrated elliptic constants `int (E_p+E_q+E_s)` (by hand from `(m - 1/m)/12`; numerics agree): Bring `67/80`, Klein `463/504`, Bolza `289/288`.
`int (E_4 - E_3) = 13/144`.

Riemann-Hurwitz (Lean): Bring surface = genus 4, `Aut = S_5` of order 120, covers the `(2,4,5)` orbifold with degree 120
(`120 * pi/10 = 12 pi = 4 pi (4-1)`; Euler form `120(1 - 1/2 - 1/4 - 1/5) = 6 = 2*4 - 2`). That the Bring surface *is* a degree-120 quotient by
`S_5` with these branch orders is classical and **not** proved (no curve in Lean; same status as Klein/Bolza in `../../plans_2026-11-02/rh_curves/NOTES.md`).

## 4. Which terms depend on the group, and which do not

For the rung `(p,q,n)` against its own cusp group `(p,q,∞)`:

* **Depends on (p,q)** and on nothing else: the cusp kernel `nhKernel p q ⊤ = (2pi(1 - 1/p - 1/q)/4pi) r tanh(pi r) + E_p + E_q`
  (corners and area only), and, if the cusp group's trace formula is used, its cusp data: discrete spectrum, scattering term `Cont`, remainder
  `Par - cuspPsiTerm`, hyperbolic term `Hyp_inf`. None of these is in the Lean kernels.
* **Does not depend on (p,q)**: the rung-minus-cusp kernel `-(r tanh(pi r))/(2n) + E_n`, its limit `-(1/2pi)[Re psi(1/2+ir) + log 2pi]`
  (equivalently `(1/2pi) Re[-(psi(1/2+ir) + log 2pi)]`, "the cusp-limit kernel"), the divergence `g(0) log n`, and the comparison with the
  cusp's local term `cuspDiff r = Re psi(1+ir) - Re psi(1/2+ir) - log pi`.
* Two groups (p,q) and (p',q') therefore differ, at every rung and in the cusp, by the same `n`-free function (`nhKernel_cusp_diff_eq_rung_diff`):
  that difference is the entire "group" content of the geometric side. For Bring against the (2,3,·) family, `(2,4,s) - (2,3,s)` is the
  closed form of section 2 and is the same for every third corner including the cusp.
* Caveat: the width-one-cusp assumption behind `cuspPsiTerm` (universal local part of the parabolic term, `-g(0) log 2 - (1/2pi) int h Re psi(1+ir)`)
  holds for `PSL2(Z)`; for a general `(p,q,∞)` the cusp width and the scattering matrix are group data and are not asserted here.

Net: all the hyperbolic geometry that distinguishes the groups sits in the hyperbolic term `Hyp` and in the cusp's spectral data; the
non-hyperbolic kernels differ only by corners and area, by closed forms.

## 5. The hyperbolic part: named data, named Props (nothing here is claimed to hold)

* `HyperbolicData T`: index type `ι` of primitive hyperbolic classes, `len : ι -> R` positive, `finite_below` (discrete length spectrum, finite
  multiplicities), the hyperbolic term as a functional `term`, and `term_spec : term h = ∑' i, ∑' k, ℓ_i/(2 sinh(kℓ_i/2)) g(kℓ_i)`.
  `T` is a label only: the structure does not assert that the data is the length spectrum of `Δ(T)`. `tsum` is junk if not summable; for admissible
  `h` the classical sum converges.
* `SpectralData T`: a `HyperbolicData` plus `disc` (`Σ_j h(r_j)`), `cont`, `par` (zero for compact `T`, `IsCompactData`).
* `TraceFormula adm D`: `disc + cont = ∫ h * nhKernel + hyp.term + par` for `adm h`. (The trace formula is not in Mathlib.)
* **Conditional theorem** (`ladder_limit`, `hypDiff_limit`): assuming `TraceFormula` for the compact rungs `(p,q,n)` and for `(p,q,∞)`,
  `[S_n - S_inf^disc - (Hyp_n - Hyp_inf)](h) - g(0) log n -> L(h) + Cont_inf(h) - Par_inf(h)`, `L(h) = int h (-(Re psi(1/2+ir) + log 2pi)/2pi)`.
  Hence `Hyp_n - Hyp_inf` converges iff `S_n - S_inf^disc - g(0) log n` does, and the limits differ by `L + Cont_inf - Par_inf`
  (`spectralLimit_of_hypDiff_limit` is the converse).
* **What `ζ'/ζ(1+2ir)` needs (PSL2(Z), `Gamma-part` cancels).** With `Cont_inf = ∫ h (Gamma-part + zeta-part)` (`ContIsScattering`, integrated
  `cont_density_split`, Part S) and `h * (zeta density)` integrable (`ZetaDensityIntegrable`), `ladderLimit_add_cont` gives
  `L + Cont_inf = -g(0) log(2pi^2) + zetaPart`, `zetaPart h = (1/pi) ∫ h Re ζ'/ζ(1+2ir) dr`, and `hypDiff_limit_zeta` gives

      Hyp_n(h) - Hyp_inf(h)  ->  σ(h) + g(0) log(2pi^2) + Par_inf(h) - zetaPart(h)        if  S_n - S_inf^disc - g(0) log n -> σ.

  The named open Props:
  * `SpectralDifferenceLimit adm Dn Dc σ`: the accumulating spectrum has the limit σ (nothing known about existence or value);
  * `SpectralLimitIsLocal adm σ a b`: `σ = a g(0) + b h(0)` (the only two evaluation functionals blind to the primes; this is a *formulation*, not derived);
  * `ZetaPartIsPrimeSum adm`: `zetaPart h = -2 Σ_m Λ(m) m^{-1} g(2 log m)` (classical, conditionally convergent on `Re s = 1`, not formalised);
  * `ContIsScattering adm Dc`, `ZetaDensityIntegrable adm`, `AdmIntegrable adm`, `TraceFormula`.

  Theorem `hypDifference_carries_primes`: these together imply `HypDifferenceCarriesPrimes (a + log 2pi^2) b`, i.e.
  `Hyp_n(h) - Hyp_inf(h) -> (a + log 2pi^2) g(0) + b h(0) + Par_inf(h) + 2 Σ_m Λ(m) m^{-1} g(2 log m)`.
  Reading: for the primes of `ζ'/ζ(1+2ir)` to come out of the hyperbolic difference, the classes of `Δ(2,3,n)` against those of `PSL2(Z)` would
  have to produce, in the limit, terms of "length" `2 log m` and weight `2Λ(m)/m`. Nothing says they do; for `n` outside Takeuchi's finite list
  `Δ(2,3,n)` is not arithmetic and has no Hecke algebra (`../triangle_geometric/NOTES.md` section 4).
* The same Props for `(p,q) = (2,4)` (Bring's family) would need the scattering data of the cusp group `(2,4,∞)`, which this file does not have, so
  `ContIsScattering` is stated for `(2,3,∞)` only; `ladder_identity`, `ladder_limit`, `hypDiff_limit` are stated for every `(p,q)`.

## 6. Tom's request: the group depends on D. The open question.

Request (Tom): the hyperbolic difference and the group should depend on D, with the E8 spectrum at D = 8 (the lattice ladder D = 1, 2, 4, 8, 16 of unit 29;
D = 8m rungs of `attack_curves`: E8 at 8, 16, Leech at 24). Lean here gives the *interface*: once a map `D |-> (p_D, q_D, r_D)` is given, `nhKernel p_D q_D r_D`,
its closed form, the area, the Riemann-Hurwitz degree/genus (`genus_of_degree`), and the difference between any two D's (`nhKernel_corner_diff`) are all
available; the hyperbolic difference is `HyperbolicData` of the chosen groups.

**The map `D |-> (p,q,r)` is Tom's and has not been given.** The record suggests these candidates (listed, **not chosen**):

| candidate | triple | type | what the record attaches to it |
|---|---|---|---|
| E8 by McKay | `(2,3,5)` | spherical (area `-pi/15`; `A_5`, `|2I| = 120`) | binary icosahedral group = affine E8 graph; the formula degenerates (negative "area"); `not_isHyperbolic_icosahedral` |
| Bring | `(2,4,5)` | hyperbolic, area `pi/10`, genus 4, `S_5` of order 120, degree 120 | the same order 120 as `2I`; closed form `nhKernel_bring` |
| Klein | `(2,3,7)` | hyperbolic, area `pi/21`, genus 3, `PSL2(7)` of order 168 | Klein point counts, Weil `|α| = sqrt p` checked (`rh_curves/`); `nhKernel_klein` |
| Bolza | `(2,3,8)` | hyperbolic, area `pi/12`, genus 2, `GL2(F_3)` of order 48 | `rh_curves/`; the `(2,3,8)` rung; `nhKernel_bolza` |

Observation offered, not in the record (standard Coxeter-Dynkin fact, from memory, not checked here): the Dynkin diagrams `E_N` are the star `T_{2,3,N-3}`;
`E8 = T_{2,3,5}` (spherical), `E9 = affine E8 = T_{2,3,6}` (Euclidean, area `0`), `E10 = T_{2,3,7}` (hyperbolic, Klein's triple). This would make `D |-> (2,3,D-3)`
a candidate in which the Euclidean/hyperbolic transition occurs at D = 9 -> 10, but it does not match the lattice ladder D = 1, 2, 4, 8, 16 and is **not** proposed.
The decisions needed from Tom: (i) the map D to (p,q,r) (one triple per D, or a family in n at fixed D?); (ii) whether "E8 spectrum" means the E8 lattice theta/Eisenstein
data attached to the group, or the McKay graph spectrum; (iii) whether the spherical (2,3,5) at D = 8 is wanted as an honest member (then the geometric side is a sphere,
`Area < 0`, no continuous spectrum, and the trace formula is replaced by the Weyl-type character formula, not the Selberg formula used here).

## 7. Not claimed / blockers

* The trace formula (any version) and the hyperbolic terms: not in Mathlib, not computed. Every statement involving `Hyp`, `disc`, `cont`, `par` in
  Part 8 is conditional on the named Props.
* That the Bring/Klein/Bolza surfaces have the quoted automorphism groups and covering degrees (only the arithmetic is proved).
* The cusp data of `(p,q,∞)` other than `(2,3,∞)`: scattering matrix, cusp width, `Par`; whether those groups exist as lattices with a cusp is not used.
* The integrated limit needs `h`, `r h(r)` integrable (no evenness); using it inside the trace formula needs the trace formula's own hypotheses on `h`.
* Normalisation of `ellipticTerm` (`ellipticKernel / 2`) and of the identity term follow `../triangle_geometric/NOTES.md`; not re-checked against Hejhal/Iwaniec.

## 8. Files

* `TriangleFamily.lean`: Parts 0-5 (copy of `TriangleGeometric.lean`), Part 6 (family kernel, corner cancellation, differences), Part 7 (closed forms, Bring/Klein/Bolza,
  areas, Riemann-Hurwitz), Part S (copy of `Scattering.lean`), Part 8 (hyperbolic data and Props, conditional ladder theorems). Checks: one file, lean-lsp, no `lake build`.
