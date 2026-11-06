# B2_jensen_debruijn — triage verdicts (2026-11-06)

Rows: `dag/triage/B2_jensen_debruijn.tsv` (1323 rows: 435 CANONICAL, 808 COPY, 48 NEW, 27 SPECIAL_CASE_OF, 5 IN_DAG; defs included, `eq_1`/`eq_def`/`mk.inj` skipped).
Evidence: `dag/dupscan.tsv` (Lean statement fingerprints), per-module `collectAxioms` over every compiled intake module (`work_scan/build`, scratch in `work_scan/agent_B2/`), text diff of statements and proof bodies across files, and `example`s checked in Lean against `Theorems`/`Vendor`/Mathlib (listed below).

## Summary

1. **Nothing in this batch touches the live path.** The root's only open input is `RH.Stitch.TransferStep.widen_core`; none of the 12 files reaches it. They serve either the sealed door `RH.Thesis.Polya.rh_of_realRooted_near_zero` (de Bruijn side) or doors that are not in `dag/ROUTES.md` (Jensen, Li).
2. **Jensen cluster is one chain, not four files.** `LogConcave ⊂ Jensen ⊂ JensenClosed ⊂ JensenHardyCollapse`. Statements and proof bodies are text-identical on every shared name (154 / 222 / 233 shared; the only body difference is `deriv_Phi_neg_of_lt`, `sorry` in Jensen.lean, proved in JensenClosed and JensenHardyCollapse). Canonical = **JensenHardyCollapse.lean** (250 names, a strict superset). `hammer/CubicDisc.lean` is also a copy of one of its theorems.
3. **de Bruijn cluster is also a chain.** `FillDeBruijn (168 decls) ⊂ DeBruijnWired (210 decls)`; DeBruijnWired = FillDeBruijn + all 37 decls of `FillM13.lean` (B1 batch) + 5 new wiring theorems. Canonical = **DeBruijnWired.lean**. `debruijn/Connect.lean` and `debruijn/DeBruijnLadder.lean` add nothing that DeBruijnWired lacks.
4. **`door_debruijn/DoorDeBruijn.lean` is not de Bruijn at all: it is a Keiper–Li door**, sorry-free, with equivalences `RH ↔ ∃C K, ∀n, -C(n+1)^K ≤ λ_n` and `RH ↔ ∀b>1 ∃C ∀n, -C b^n ≤ λ_n`. No Li/Keiper statement exists in `Theorems/`, `Definitions/`, `Vendor/` (grep). Genuinely new.
5. Only **3 real code-level `sorry`s survive in the canonical file** (`jensen_hyperbolic_of_rh`, `gorz`, and `rh_iff_jensen_hyperbolic` which depends on the first); Jensen.lean has one more (`deriv_Phi_neg_of_lt`, superseded). No `axiom`/`native_decide` anywhere; every other theorem is `[propext, Classical.choice, Quot.sound]`.
6. Files to file: **JensenHardyCollapse, DeBruijnWired, DoorDeBruijn**, plus two small off-route ones (GaussBoundary, PacketFlip minus `theta_flip`). SKIP the other seven.

### Cross-batch notes
- `FillM13.lean` (B1): every one of its 37 decls is statement- and body-identical inside DeBruijnWired (`RH.Plans.FillM13.*`). If DeBruijnWired is filed, FillM13 is `SKIP: superseded by DeBruijnWired`.
- `RH.DimensionCollapse.{E8Lines,D4Lines,D2Lines,rh_of_strip,rh_iff_e8Lines,rh_iff_d4Lines,e8Lines_iff_d4Lines,GRHchi4,d2Lines_iff,d2Lines_imp_higher}` (10 decls) appear in JensenHardyCollapse, `DimensionCollapse.lean` (B1) and `CollapseBridge.lean` (B3). B1/B3 should fix the canonical copy; in JensenHardyCollapse they are marked COPY and should be dropped from it.
- Inside DeBruijnWired the same 10 names exist twice, in `RH.Plans.FillM13` (named-Prop `DeBruijnStrip` version) and `RH.Plans.FillDeBruijn` (proved version): `StripAt, realRooted_iff_stripAt_zero, DeBruijnStrip, DeBruijnContraction, deBruijnStrip_of_contraction, H_zero_eq_zero_iff, near_line_of_zero_free, stripAt_zero_of_zero_free, realRooted_of_zero_free, stripAt_of_zero_free`. When filing, keep the FillDeBruijn-namespace (unconditional) versions and the M13 statements that are not duplicated; the wiring section (`*_filled`, `lambdaT_squeeze`) exists precisely to discharge the M13 hypotheses.
- dupscan skips `private` theorems: 39 of FillDeBruijn's and the same block in DeBruijnWired were not scanned; for those I compared statement and proof text, and checked the ones that could match sealed names in Lean.

## Routes this batch serves

| route | status | files |
|---|---|---|
| `RH.Thesis.Polya.rh_of_realRooted_near_zero` (hyp `∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t`) | sealed door, off live path | DeBruijnWired, FillDeBruijn, Connect, DeBruijnLadder |
| Jensen door `rh_of_jensen_hyperbolic` | NOT in ROUTES (new) | JensenHardyCollapse, JensenClosed, Jensen, LogConcave, CubicDisc, GaussBoundary |
| Li door `riemannHypothesis_of_li_subexp_lower` / `_poly_lower` | NOT in ROUTES (new) | DoorDeBruijn |
| `RH.DLadder` e8/d4/d2 lines (B1) | sealed pieces, not doors | JensenHardyCollapse (collapse extras) |
| none | | PacketFlip (photon context only), `DeBruijnLadder.ladder` |

What the de Bruijn side really proves (DeBruijnWired/FillDeBruijn, sorry-free): `RealRooted t` for all `t ≥ 1/8` (`realRooted_of_eighth`; Λ_thesis ≤ 1/8), and from `ζ≠0` on `Re s>θ`, `RealRooted t` for `t ≥ (θ-½)²/2`. The sealed door needs `RealRooted t` for arbitrarily small `t ≥ 0`, which is RH-equivalent (`RealRooted 0 ↔ RH`), so this side does not close the door; it supplies the `Λ ≤` ladder and the converse. The one unproved piece for general `t₀` (Newman monotonicity, `realRooted_mono`, `realRooted_ray`) is the named Prop `HadamardStripApprox` (a `def`, no `sorry`).

## New routes (RH-concluding or ↔ RH, not in DAG)

All use only sealed inputs (`RH.Hub.leaf_iff_*`, `Thesis.Xi.*`, `Polya.*`, Vendor Polya) unless noted.

| theorem | file (canonical) | exact hypotheses | conclusion | state |
|---|---|---|---|---|
| `rh_of_jensen_hyperbolic` | JensenHardyCollapse | `(h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0))` | `RiemannHypothesis` | sorry-free, trio axioms; proof via `Vendor.Nov01.Polya.rh_of_realRooted_approximants` (Hurwitz) |
| `rh_iff_jensen_hyperbolic` | JensenHardyCollapse | none | `RiemannHypothesis ↔ ∀ d n, Hyperbolic (jensenPoly d n)` | `→` rests on open `jensen_hyperbolic_of_rh` (sorryAx) |
| `RH.JHCollapse.e8Lines_of_jensen` | JensenHardyCollapse | `(h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0))` | `E8Lines` (`↔ RH` by `rh_iff_e8Lines`) | sorry-free |
| `RH.JHCollapse.d4Lines_of_jensen` | JensenHardyCollapse | same | `D4Lines` (`↔ RH`) | sorry-free |
| `RH.DimensionCollapse.rh_of_strip` | (B1 canonical) | `∀ ρ, ζ ρ = 0 → 0<re → re<1 → re = 1/2` | `RiemannHypothesis` | restates the definition; in JHC only as a copy |
| `rh_iff_e8Lines`, `rh_iff_d4Lines`, `d2Lines_iff` | (B1 canonical) | none | `RH ↔ E8Lines`, `RH ↔ D4Lines`, `D2Lines ↔ RH ∧ GRHchi4` | copies of B1 |
| `RH.Plans.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower` | DoorDeBruijn | `(hC : ∃ C K, ∀ n, -C * (n+1)^K ≤ liCoeff n)` | `RiemannHypothesis` | sorry-free |
| `LiXi.riemannHypothesis_of_li_subexp_lower` | DoorDeBruijn | `(hC : ∀ b>1, ∃ C, ∀ n, -C * b^n ≤ liCoeff n)` | `RiemannHypothesis` | sorry-free |
| `LiXi.thesisRH_of_li_poly_lower`, `thesisRH_of_li_subexp_lower` | DoorDeBruijn | same two hypotheses | `RH.Thesis.RiemannHypothesis` | sorry-free |
| `LiXi.thesisRH_iff_li_poly_lower`, `thesisRH_iff_li_subexp_lower` | DoorDeBruijn | none | `RH.Thesis.RiemannHypothesis ↔` the two bounds on `liCoeff` | sorry-free |
| `RH.Plans.FillM13.realRooted_zero_iff_rh` (also `Connect.realRooted_zero_iff_rh`) | DeBruijnWired | none | `RealRooted 0 ↔ RiemannHypothesis` (`→` direction is the sealed door at `t=0`) | sorry-free |
| `RH.Plans.FillM13.rh_of_lambdaT_le_zero` | DeBruijnWired | `(hne : ∃ s, RealRooted s) (h : LambdaT ≤ 0)` | `RiemannHypothesis` | sorry-free; `LambdaT = sInf {t \| RealRooted t}` |
| `RH.Plans.FillM13.lambdaT_eq_zero_of_rh` | DeBruijnWired | `(hRH : RiemannHypothesis)` | `LambdaT = 0` | converse of the above (not RH-concluding) |

`liCoeff n := Σ'_{u ∈ XiZeros} (xiDivisor u).toNat · Re(1 - (1 - 1/u)^n)` (Keiper–Li, real parts termwise). Only the RH-forward direction with a lower bound is proved, so these doors need exactly the Li coefficient bound.

## Open `sorry` / `axiom` (code level only)

No `axiom`, `native_decide`, `unsafe`, `partial def`, `#eval` in any file. Docstring mentions of "sorry" (DeBruijnLadder, LogConcave, FillDeBruijn, DeBruijnWired headers) are not code.

| file | decl | states | blocks |
|---|---|---|---|
| Jensen, JensenClosed, JensenHardyCollapse | `jensen_hyperbolic_of_rh` | RH ⇒ every Jensen polynomial `J^{d,n}` of Ξ is hyperbolic (Pólya 1927 converse; needs Laguerre–Pólya class) | only `rh_iff_jensen_hyperbolic` (`→`); not the door `rh_of_jensen_hyperbolic` |
| same three | `gorz` | GORZ 2019: `∀ d, ∃ N, ∀ n ≥ N, Hyperbolic (jensenPoly d n)` | nothing downstream; off route |
| same three | `rh_iff_jensen_hyperbolic` | depends on the first (sorryAx by axiom check) | not a blocker, a dependent |
| Jensen.lean only | `deriv_Phi_neg_of_lt` | Φ'<0 on (0,1/100) (Pólya 1926) | `deriv_Phi_neg` there; the JensenClosed/JHC copy proves it |

## Per file

### debruijn/Connect.lean — SKIP: superseded by hammer/DeBruijnWired.lean
11 decls: 6 COPY (`H_zero_eq_zero_iff`, `near_line_of_zero_free'`, `StripAt`, `realRooted_iff_stripAt_zero`, `stripAt_zero_of_zero_free'`, `realRooted_zero_iff_rh`), 3 SPECIAL_CASE_OF `FillDeBruijn` (checked in Lean: `stripAt_zero_of_zero_free`, `stripAt_zero_of_sevenEighths`, `realRooted_of_sevenEighths_of_transfer`), 2 NEW but dead (`DeBruijnTransfer` def, `realRooted_of_zero_free_of_transfer`, both superseded by the unconditional `FillDeBruijn.deBruijnStrip_at_zero` / `realRooted_of_zero_free`). Open sorries: none. Route: Polya door. New routes: `realRooted_zero_iff_rh` (copy).

### debruijn/DeBruijnLadder.lean — SKIP: superseded by DeBruijnWired
5 decls: `IsNontrivialZero` is the sealed def verbatim (IN_DAG `RH.Thesis.IsNontrivialZero`); `zeta_one_sub_eq_zero` is one line from sealed `RH.Thesis.MoebiusDoor.nontrivialZero_one_sub` (checked); `near_line_of_zero_free` COPY of FillDeBruijn's (FillDeBruijn's applies to this file's local `IsNontrivialZero`, checked); `zeros_near_line_of_sevenEighths` follows from it (checked); `ladder` is a `norm_num` identity (NEW, no route; file separately only if wanted). Open sorries: none (file header says it dropped a sorry-reaching import). Routes: Polya door (support). New routes: none.

### jensen/Jensen.lean — SKIP: superseded by JensenHardyCollapse (and JensenClosed)
229 rows, all COPY of JensenHardyCollapse. Contains the only extra `sorry` `deriv_Phi_neg_of_lt` (closed in the later files); `deriv_Phi_neg` depends on it. Routes: Jensen door. New routes: as the canonical file.

### jensen/LogConcave.lean — SKIP: subset of Jensen/JensenHardyCollapse
161 rows, all COPY (it is the `RH.Jensen.LC` namespace; Jensen.lean §7½ is a verbatim copy). Sorry-free, trio axioms. Route: Jensen door, rung d=2 (`phi_logConcave_of`).

### door_debruijn/DoorDeBruijn.lean — FILE whole (Keiper–Li door)
26 decls, all NEW, sorry-free (`lean_verify` equivalent: trio axioms by `collectAxioms`). Route: new Li door (see table). Depends on sealed `xiZeros_summable_divisor_inv_sq`, `xi_zero_iff`, `xi_one_sub`, `Hub.leaf_iff_mathlibRH`, `Hub.leaf_iff_thesisRH`, Vendor Hadamard/Xi. Rename suggestion: it is `LiKeiper`, not de Bruijn. Open sorries: none. (The NOTES honestly say the hypothesis is RH-strength.)

### fill/FillDeBruijn.lean — SKIP: superseded by hammer/DeBruijnWired.lean
All 168 decls are statement- and body-identical inside DeBruijnWired (verified by text diff). Local sealed duplicates: `xi_zero_conj` IN_DAG, `xi_one_sub` IN_DAG (private, so dupscan missed it; checked), `xi_zero_one_sub`, `xi_reflect`, `xiLine_differentiable` SPECIAL_CASE_OF sealed `Xi`/`Reflection` theorems; `natDegree_comp_shift('), leadingCoeff_comp_shift('), eval_eq_prod, sq_norm_shift` follow from Mathlib in 1–3 lines (checked). Open sorries: none (the file does not even carry a remaining-lemma sorry; the general-`t₀` gap is the Prop `HadamardStripApprox`). Route: Polya door (flow side).

### dimension_collapse/JensenHardyCollapse.lean — FILE except the 10 `RH.DimensionCollapse.*` decls (copies of dimension_collapse/DimensionCollapse.lean, B1) ; sorried decls become open statements
238 CANONICAL (Jensen chain incl. `jensen_two_hyperbolic`, `turan`, `phi_logConcave`, `rh_of_jensen_hyperbolic`, d=3 rung, `b_eq_gamma_avg`), 10 COPY (collapse), 3 SPECIAL_CASE_OF (`LC.mono_of`, `LC.anti_of` Mathlib; `hardy_pos` from sealed `RH.Hardy.hardy_zeta`), 6 NEW (`e8Lines_of_jensen`, `d4Lines_of_jensen`, `hardy_e8`, `hardy_d4`, `hardy_d2`, `ne_two_of_im`). Open sorries: `jensen_hyperbolic_of_rh`, `gorz` (and dependent `rh_iff_jensen_hyperbolic`). Routes: Jensen door (new), and RH.DLadder e8/d4/d2 lines for the Hardy/Jensen wiring. New routes: see table. Unconditional highlights: `jensen_two_hyperbolic`, `turan` (CNV 1986 Turán inequalities).

### hammer/CubicDisc.lean — SKIP: copy of JensenHardyCollapse `cubic_root_real_of_disc_nonneg`
One theorem, dupscan COPY (JensenClosed and JensenHardyCollapse; not in Jensen.lean). No Mathlib cubic-discriminant lemma found (`exact?`).

### hammer/DeBruijnWired.lean — FILE whole (canonical for FillDeBruijn + FillM13); drop the 4 sealed/Mathlib-duplicates and the M13/FD name duplicates
197 CANONICAL, 9 SPECIAL_CASE_OF, 2 IN_DAG (`xi_zero_conj`, `xi_one_sub`), 5 NEW wiring (`deBruijnTransfer_filled`, `lambdaT_le_of_zero_free_filled`, `lambdaT_le_eighth_filled`, `lambdaT_le_of_sevenEighths_filled`, `lambdaT_squeeze`). Sorry-free, trio axioms, no hypotheses beyond zero-free half-planes. Routes: Polya door (flow side); sealed P2M `debruijn_newman_constant_nonneg` for Part 0 bridge (Λ_thesis = Λ_CNV/4). New routes: `realRooted_zero_iff_rh`, `rh_of_lambdaT_le_zero`.

### hammer/GaussBoundary.lean — FILE whole (low priority)
5 decls, NEW, sorry-free: the Gaussian gives equality in the d=2 Turán and d=3 (HOT) inequalities. Route: Jensen door, boundary example only; off every route.

### hammer/JensenClosed.lean — SKIP: superseded by JensenHardyCollapse
240 rows, all COPY (statement and body text-identical; JHC = JensenClosed + 17 collapse/Hardy decls). Same 2 sorries.

### hammer/PacketFlip.lean — FILE except `theta_flip` (Mathlib `HurwitzZeta.evenKernel_functional_equation` + `evenKernel_eq_cosKernel_of_zero`; the in-file proof is those two rewrites)
`packet`, `packet_flip` (Riemann packet identity), `packet_pos`: NEW (no `packet` statement in Theorems; Hardy `theta4_flip` is different). Route: none (photon context of PhotonFree/photon_double doors, not wired). Low priority.

## Lean checks run (all compiled)
- Sealed/Mathlib closes: `MoebiusDoor.nontrivialZero_one_sub` ⇒ `zeta_one_sub_eq_zero`; `Reflection.xi_one_sub`; `Xi.xi_conj` ⇒ `xi_reflect`; `Xi.xi_differentiable` ⇒ `xiLine_differentiable`; `Hardy.hardy_zeta (max T 0)` ⇒ `hardy_pos`; `monotoneOn_of_hasDerivWithinAt_nonneg` / `antitoneOn_of_hasDerivWithinAt_nonpos` ⇒ `mono_of` / `anti_of`; `Polynomial.natDegree_comp`, `leadingCoeff_comp`, `C_leadingCoeff_mul_prod_multiset_X_sub_C`, `Complex.sq_norm` for four FD helpers.
- Connect ⇐ FillDeBruijn: `FillDeBruijn.stripAt_zero_of_zero_free`, `realRooted_of_sevenEighths`, `near_line_of_zero_free`, `realRooted_iff_stripAt_zero` close the Connect/Ladder statements (StripAt unfolds, `Iff.rfl` for the `StripAt` defs).
- `exact?` (Mathlib + Theorems + Vendor Polya) found no existing version of: `H_zero_eq_zero_iff`, `near_line_of_zero_free`, `realRooted_zero_iff_rh`, `xi_real_pos`, `cosh_le_exp_abs`, `1 + x²/2 ≤ cosh x`, `cubic_root_real_of_disc_nonneg` (so NEW/CANONICAL). This is a Mathlib-search miss, not proof of absence for the generic helpers.
- Not decided: whether a handful of tiny generic helper lemmas (`exp_neg_sq_le`, `lin_le_pi_exp`, `exp_two_mul_ge_half`, `cosh_pow_le`, `norm_eval_eq_prod`) have Mathlib one-liners; they are marked CANONICAL/NEW, not SPECIAL_CASE_OF.
