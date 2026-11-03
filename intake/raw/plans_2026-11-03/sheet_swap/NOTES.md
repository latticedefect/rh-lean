# SheetSwap: one sheet swap, four places (2026-11-03)

Tom: "yep that pair is on the brandt matrix 167 and golden prime and is the sheet swap", "this is turoks sheet swap and
hartnolls work", "lets try it". File: `SheetSwap.lean` (intake, not built; checked with lean-lsp, no `sorry`).

## What is proved

`lean_verify` axiom line, for `RH.Plans.SheetSwap.one_swap_four_places`, and also for `coxE8_phi30`, `zeta5_sheets`,
`sigma_ne_W`: `[propext, Classical.choice, Quot.sound]` (standard, no non-standard axioms). Kernel certificates are
`decide +kernel` (as in the sealed files).

**The swap, as an honest Galois action.** `K5 = QuadraticAlgebra ℚ 5 0` is Mathlib's `ℚ(√5)` (a field by `no_sqrt5`).
`sigma : K5 ≃ₐ[ℚ] K5` is Mathlib's quadratic conjugation (`star`), with `sigma_r5 : σ√5 = −√5`, `sigma_ne_id`, `sigma_sigma`,
and `sigma_fixed_iff`: the fixed field is exactly `ℚ`. On matrices it is `sigmaMat`, entrywise `σ` on `M_n(ℚ) ⊗ ℚ(√5)`; it
fixes every integer matrix (`sigmaMat_castZ`). It is not a substitution `t ↦ −t`: `E_map` transports the sheet projector
along any semilinear ring hom, `F (E t X) = E (τ t) (F X)`. The same swap also appears as a ring automorphism of FLT's `ℤ[ζ₅]`
(`CyclotomicUniv.R₀ 5`, `ζ ↦ ζ²`, inverse `ζ ↦ ζ³`: `sig2`) and as `star` on `ℚ(√5) ⊗ ℝ = QuadraticAlgebra ℝ 5 0 ≅ ℝ ⊕ ℝ`
(`star_jK`: `jK` intertwines `σ` and `star`), where it is literally the exchange of the two real embeddings.

**Core (Part 1).** In any algebra over a char-0 field `K`, for `t² = 5` and `X² + X − 1 = 0` (`X² = 1 − X`):
`E(t) = (½ + t/10)·1 + (t/5)·X` are idempotent (`E_idem`), `E(t)E(−t) = 0` (`E_mul_neg`), `E(t) + E(−t) = 1` (`E_add_neg`),
`X·E(t) = ((t−1)/2)·E(t)` (`X_mul_E`, eigenvalue `lam t`; `lam t + lam(−t) = −1`, `lam t · lam(−t) = −1`). In `ℚ(√5)`:
`lam √5 = φ⁻¹`, `lam(−√5) = −φ` (`lam_r5`, `lam_neg_r5`). `sheetPair`: with `F` a σ-semilinear ring endo fixing `X`,
`F` exchanges `E(√5)` and `E(−√5)`.

**(a) `goldE8`** (`sheets_goldE8`, `sheets_real`, Part 11). The two sheets of `M_8(ℚ(√5))` are complementary idempotents of
trace 4 each, exchanged by `σ`. Under `√5 ↦ ±√5` (`evK`) their images are exactly `E(±√5)` on the real `gR`, which is the formula
of `E8Fold.proj`; `golden_split` (the rank-4 ranges, `IsCompl`) is E8Fold's and is not reproved here (only trace 4).
Exponent classes: `coxE8_phi30` (`Φ₃₀(C) = 0`, kernel), `exps_are_units` (`{1,11,19,29} ∪ {7,13,17,23}` = units mod 30),
`eigG_par`/`eigG_perp` (in `ℤ[ζ₅]`, `G = C⁶ + C²⁴` has value `X = ζ + ζ⁴` on the parallel exponents and `σ₂X = −1 − X` on the
perpendicular ones), `sig2_eigG : σ₂(eig k) = eig(7k)` and `seven_swaps_exps` (`k ↦ 7k mod 30` swaps the two classes;
`7 ≡ 2 mod 5`, `7 ≡ 1 mod 6`, i.e. `σ₂` on `ζ₅` and trivial on `ζ₃`). Not formalised: that `Φ₃₀` is irreducible (so that
`Φ₃₀(C) = 0` pins the spectrum of `C` to the eight primitive 30th roots) and that `C` acts on the `k`-line by `ζ₃₀^k`; these
are the standard Coxeter-exponent facts.

**(b) `B₂(167)` on the golden plane** (`sheets_brandt167`). `B·gold1 = −gold2`, `B·gold2 = −gold1 − gold2` (kernel), so on
`span{gold1, gold2}` `B` is `Bplane = [[0,−1],[−1,−1]]`, `X² + X − 1 = 0`, trace −1 (consistent with the sealed
`order_five_golden_vendored`, included as a conjunct). The two sheets have rank 1 (trace 1), `B` acts on the sheet vectors of
the 15-space by `1/φ` and `−φ`, and `σ` carries the `+` sheet vector of an integral `w` to the `−` sheet vector of the same `w`.
`W` is the sealed `FLT167.frobMat` (Frobenius flip on the 15 supersingular classes = Fricke/Atkin–Lehner at 167; `frobMat_comm`
gives `WB = BW`): `W_iotaK : W = −1` on the golden plane (a scalar, by kernel `decide`), `sigma_comm_W : σ ∘ W = W ∘ σ`
(`W` has integer entries), and `sigma_ne_W`: on the `+` sheet vector of `e₀`, `W` gives `−v`, `σ` gives the `−` sheet vector,
and the two sheet vectors sum to `gold1 ≠ 0`, so `σ v ≠ W v`.

**(c) Order-5 elements of `SL₂(ℚ(√5))`** (`order5_sheet`, `companions`). Using the sealed
`golden_trace_of_order_five_vendored`: `tr A ∈ {1/φ, −φ}`; `A + A⁻¹ = A + A⁴ = tr A · 1`; `E(±√5)(A + A⁴)` is `1` on the sheet of
the trace and `0` on the other; `tr(A²) = σ(tr A) = tr(σA)` (the swap is `A ↦ A²` on traces: Frobenius at 2). The companions
of `x² − (1/φ)x + 1` and `x² + φx + 1` have order 5 (`sl2_pow_five`, the converse of the sealed trace lemma) and `σ` exchanges
them.

**(d) The order-5 image sum** (Part 9). `GD` copies, verbatim, the `GoldenDigamma` chain (`imageSum`, `imageSum_five`,
`harmonic_golden_pair`, `imageSum_five_rational`, `resolvent`, `imageSum_five_eq_resolvent_trace`; `gR` rebuilt on the sealed
`goldE8`). New: `contrib t x = cosh(x/2)/10 · tr(resolvent · E(t))` is the sheet-`t` part of the resolvent trace
(`imageSum_split : imageSum 5 x = contrib √5 x + contrib (−√5) x`), and `contrib_UV : contrib t x = (2/5)(U + t V)`, with `U`, `V`
those of `imageSum_five_orbits`, so the orbit pieces `U ± V√5` are the per-sheet contributions. In `R5 = QuadraticAlgebra ℝ 5 0`,
`ρ = (2/5)⟨U, V⟩`: `contrib √5 = evR ρ`, `contrib (−√5) = evR (star ρ)`, `star ρ ≠ ρ` (`V > 0`), and `ρ + star ρ = ⟨(4/5)U, 0⟩` is
`star`-fixed with `imageSum 5 x = (4/5) U`.

**Bundle.** `one_swap_four_places` states all of the above as one conjunction.

## What is a reading (no theorem connects it)

The identification of `σ` with **Turok's sheet swap** (Boyle–Finn–Turok CPT-symmetric universe: two copies glued, no interior)
and with **Hartnoll(–Yang)'s modular-billiard / absorption work** is a reading. The repo's own passages, and what they claim:

* `intake/raw/thesis_rh/Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny Graphs.md` l.178–182:
  "the arithmetic realisation of the CPT-symmetric construction of Boyle, Finn, and Turok (2018): the involution W replaces the
  black-hole interior with a CPT-reflected copy"; l.484–494 (§5.4): W = +1 sector maps to itself under the Wick rotation, W = −1
  (the golden pair) is the "mirror surface". This identifies **W** with the CPT reflection. An analogy in prose, no Lean.
* `intake/raw/thesis_rh/OPENAI_QUASI_RH_GAP_2026-10-19.md` l.297: "the thesis's Wick is a true quarter-turn on ℚ(ζ₅) whose square
  is CPT". Here the Wick is **σ₂ (Frobenius at 2)**, whose square is complex conjugation. This is the ℤ[ζ₅] statement proved above
  (`sig2`), but "square = CPT" is still a naming, not a theorem about Turok.
* `intake/raw/thesis_rh/proof_digest.md` l.236, 253: "J = sgn(S) = W = Wick(√5→−√5) = CPT", "J=sign(S)=Atkin-Lehner W". This
  asserts **W = σ**. The record refutes it (below).
* `intake/raw/thesis_rh/sage_audit.md` l.143–146 (paper flag): "Under the genuine Fricke involution the golden pair does **not**
  flip; the flip 1/φ↔−φ is **Galois conjugation** (√5→−√5), a different involution."
* `intake/raw/thesis_rh/HARTNOLL_ORBITS_HEEGNER_GOLDEN_RH_2026-09-19.md` l.55–62: the directed flip cycles of `B_{P,Q}` are **not**
  equated with Hartnoll's BKL billiard orbits ("does **not** equate the directed flip cycles with Hartnoll's BKL billiard orbits");
  `LIVE_PROOF.md` l.3783: "Hartnoll–Yang's zeros-as-absorption-spectrum on the modular domain is `BKTheta` in its simplest form"
  (a bit of the thesis's own reading, with `BKModular`: S = Fricke on the imaginary axis, dilation = geodesic flow). The sheet
  swap `σ` does not appear in either. Nothing in `SheetSwap.lean` touches billiards, absorption or `BKTheta`.
* Tom's Turok material in the record: `LIVE_PROOF.md` l.1294–1296 (`notes/Turok Correspondance`, Boyle–Mygdalas "spacetime
  quasicrystals", "PSL₂(O_{167,∞}) on H⁵ ... the object nobody has built"); l.3311–3313 (the Krein space / ghost parity of
  `notes/turok_send/email.md` §4 is the same family of structures as the Born rule / Ward identity): about **W and the Krein
  inertia**, not σ.

**The record on σ versus W** (LIVE_PROOF.md, quoted from the repo):

* `LIVE_PROOF.md` l.3610 (§8 2026-10-26 `gross_waldspurger` TEST): "The golden twist is Frob₂ restricted to ℚ(√5) ... It is NOT
  the time mirror: W is −1 on both golden forms while σ exchanges them; the thesis's 'the time mirror IS the place swap' ...
  conflates a scalar with a permutation that act on the same 2-dimensional space at 167." Same in `dag/plans/2026-10-26_hints_register.md`
  H59 status (l.553–557). **This file proves exactly that** (`W_iotaK`, `sigma_comm_W`, `sigma_ne_W`).
* `LIVE_PROOF.md` §0.4 item 9, l.387–392: over ℝ the Fricke/Poisson swap `u ↦ 1/u` (null-coordinate exchange of a split form,
  conjugation of `ℚ ⊕ ℚ`) and the Galois conjugation of `ℚ(√5)` are one map (`ℚ(√5) ⊗ ℝ = ℝ ⊕ ℝ`), different over `ℚ`; the Wick
  signature change is `W`, not `σ`. Compatible with `star_jK` (σ becomes the exchange of the two real factors) and with
  `W`'s being a different map on the 15 supersingular classes.
* `LIVE_PROOF.md` §7.2 bit 13, l.1330–1345 (the 10-20 work): Elser–Sloane parallel `{1, 11, 19, 29}` / perpendicular `{7, 13, 17, 23}`
  exponents are swapped by `√5 ↦ −√5`, "the thesis's Wick as an exact quarter-turn on ℚ(ζ₅)", `σ₂` = Frobenius at 2
  (`wick_zeta5.sage`). **Now in Lean** (Part 11, `sig2`, `eigG_par`, `eigG_perp`, `sig2_eigG`, `seven_swaps_exps`). The same bit
  records the test of whether the Coxeter phase or the Elser–Sloane side predicts the sextic sheet as **NEG** (271 split primes,
  z = −1.15); nothing here bears on that.
* `LIVE_PROOF.md` §7.2 bit 11, l.1282–1296: `B_{167,∞} ⊗ ℚ(√5) ≅ (−1,−1)_{ℚ(√5)}` (the icosian algebra), the golden pair's `T₂`
  factor is an icosian norm, `x² + x − 1 | charpoly B₂(167)`, the icosian theta is pure photon (`ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s−1)`-type);
  "Not built: any Brandt or Hecke matrix for the level-(167) order in `(−1,−1)_{ℚ(√5)}`". Not touched here: `SheetSwap.lean` uses
  only the rational Brandt matrix, the factor `x² + x − 1`, and `ℚ(√5)` as coefficient field; it does not use the icosian algebra.

## FLT objects (Tom: "we must have FLT to pull from")

Used: `Vendor.FLT.Definitions.Def_CyclotomicUniv_Base` (`R₀ 5 = AdjoinRoot (cyclotomic 5 ℤ)`, `ζ₀`, `isPrimitiveRoot_ζ₀`): `ℤ[ζ₅]`
with an honest ring automorphism `sig2` (built by `AdjoinRoot.lift` and `AdjoinRoot.algHom_ext`; FLT's `lift₀` only targets fields,
so it is not used for the self-map), `√5 = 1 + 2(ζ + ζ⁴) ∈ ℤ[ζ₅]`, `sig2 √5 = −√5`, and the division-free sheets
(`zeta5_sheets`: `10·E(±√5)` at `X` and at `σ₂X`). From the sealed Nov01 vendor: `frobMat` (the explicit level involution) and
`Bridge167`/`Connect167`'s isogeny-count identification of `brandt167` as the `Φ₂` fibre count.
**Missing** (not used): `Def_ModularCurve_SSDegeneracyHecke` (`IsAtkinLehnerLevelAut`, `autOnPlaces`, `ssHeckeMatrixC`) and
`Def_HeckeGalois_EichlerShimura` (`HeckeAlg`, `eigenIdeal`, `FrobeniusQuadratic`, `mTorsionGaloisRep`) are generic over a field `K`
of char `p` and a level; no file in the repo instantiates them at `p = 167` or identifies `ssHeckeMatrixC 167 ...` with `brandt167`,
or the golden pair with an `IsAtkinLehnerLevelAut` eigen-class. `Vendor/Oct31/FLTAtkinLehner.lean` (`normIdeal Λ p = jΛ`) is about the
CM orders `Λ₀` (p = 3m+2) and `Λ₁` (p = 4m+3), not 167 or the golden pair. So `W` here is the explicit permutation `frobMat`, not FLT's
Atkin–Lehner automorphism; the bridge (`brandt167 = ssHeckeMatrixC 167 ...` and `frobMat = autOnPlaces atkinLehnerAut`) would be new work.

## One line on the Weil form and RH

This says nothing about the Weil form or RH: it is an algebraic identity (a Galois swap of two idempotents that are exchanged by
`√5 ↦ −√5`, with the sum of the pieces rational); the record's finding stands that **σ ≠ W** (the golden twist is not the
Atkin–Lehner/Fricke involution and not the Wick signature change), and no positivity or sign statement about the Weil form follows.
