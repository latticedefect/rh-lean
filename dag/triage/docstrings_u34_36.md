# Docstring audit, units 34-36

149 statements. Source: `dag/triage/docstrings_u34_36.tsv`.

## Counts

| unit | ACCURATE | STALE | FALSE | MISSING | total |
|---|---|---|---|---|---|
| 34 | 27 | 8 | 2 | 13 | 50 |
| 35 | 12 | 22 | 0 | 21 | 55 |
| 36 | 16 | 7 | 6 | 15 | 44 |
| all | 55 | 37 | 8 | 49 | 149 |

Verdict rules: STALE = status words ("PROVEN", "sealed", "proved"), dates, "thesis"/file/label references that do not exist in the repo, fragments relying on deleted context. FALSE = claims more than the Lean states. ACCURATE rows may carry a note in `problem`.

## FALSE

- u34 `RH.Ruelle.Proof.lee_yang_three_spins_real`: overstated: names the 3-spin Lee-Yang theorem and says "PROVEN", but the Lean statement is only that one explicit product (1+a z₂)((1+a z₁)+z₃(a+z₁)) is nonzero (a factor 1+a z₂ times a two-spin polynomial in z₁,z₃), not a general 3-spin partition function
- u34 `RH.Ruelle.NSpinFull.lee_yang_at_level_167`: says J is "the normalized Brandt matrix", "n spins", "H(p) for general p", "the framework's"; the Lean statement is for ANY 15x15 real J that is nonnegative, symmetric and entry-bounded by 1, with no Brandt matrix in it
- u36 `RH.Hammer.WidenTwoQ.rung_two_Q`: says the n=2 rung "is the sign of" the h-integral "over all level-3 windows h", which is an equivalence; the Lean gives only that for each g some level-3 window h has the two integrals equal (one direction), and does not state ĝ=(τ²+¼)ĥ
- u36 `RH.Hammer.WidenEps.kernel_ineq_eventually_eps`: says "for every ε > 0", but the Lean requires 0 < ε ≤ 1; the mechanism sentence is also not stated
- u36 `RH.Hammer.WidenEps.kernel_ineq_fails_at_zero`: last sentence claims only "window-invisible frequencies (a level-n magic term)" can repair the comparison and that it is "pinned dead for every constant"; the Lean states only one strict inequality at τ=0
- u36 `RH.Hammer.ResonanceStrip.resonance_left_of_half`: concluding sentence ("no limit of spectra confined to Re s ≥ ½ can locate, move, or rule out an off-line zero") is not what the Lean says; also "φ" and "resonance" undefined here
- u36 `RH.Thesis.CC.Skel.Fill.N1_of_M3_M5`: "N1 is exactly M3 and M5" claims an equivalence with undefined labels; the Lean states only M3 and M5 together imply the combined statement
- u36 `RH.Thesis.CC.Skel.Fill.N2_of_U`: "N2 is exactly U" claims an equivalence with undefined labels; the Lean states only that U together with the identity implies the bound

## STALE

- u34 `RH.Ruelle.Proof.lee_yang_circle_two_spins`: status claim "PROVEN end-to-end"
- u34 `RH.Ruelle.Full.single_edge_nonvanishing`: status word "PROVEN"; the docstring describes the polynomial but never states the claim
- u34 `RH.Ruelle.AsanoLemma.biaffine_split`: refers to "NSpinFull.lean ... imported after this file", a file/ordering fact that does not exist in this repo
- u34 `RH.Ruelle.NSpinFull.ising_weight_le_one`: refers to a "module docstring" and to a ported `ising_weight_ge_one` that do not exist in the repo
- u34 `RH.Ruelle.NSpinFull.ruelle_asano_factorization`: points to `lee_yang_n_spin_ferromagnetic` "below" and explains a "kept for compatibility" hypothesis; the premise "the product of 1+zᵢ is nonzero" is not used by the proof
- u34 `RH.Ruelle.BrandtData.B167_threeRegular`: second sentence asserts a fact about Eisenstein series and the Hecke operator T₂ that is not in the repo
- u34 `RH.Ruelle.BrandtData.B167_eichler_relation`: refers to a file `DelignePSD167.lean` (not a statement file here) and to a claim about the "correct symmetric object carrying the Ramanujan bound" that the Lean does not state
- u34 `RH.Ruelle.Brandt167.lee_yang_brandt167`: dated status ("proved ... 2026-09-03"), file reference (NSpinFull.lean) and jargon ("pure trio")
- u35 `RH.ConnectLeeYang.rh_iff_realRooted_approximants`: relies on context from the deleted file ("the door", "conversely", "admissible") and states no hypotheses or conclusion
- u35 `RH.ConnectLeeYang.zeros_on_circle`: refers to the thesis file `ClassicalRH/LeeYang/Proof.lean :: zeros_on_unit_circle`, which is not in this repo
- u35 `RH.ConnectLeeYang.rh_of_leeYang_approximants`: cites thesis theorems `rh_of_leeYangRepresentation` and `HurwitzZeros.im_eq_zero_of_limit` that are not in this repo, and uses the word "sealed"
- u35 `RH.ConnectLeeYang.siteProd_LY`: fragment ("sealed `prod_sites`, diagonal") with no statement
- u35 `RH.ConnectLeeYang.siteProd_realZeros`: word "sealed" (status) in the parenthetical
- u35 `RH.ConnectLeeYang.rh_of_siteProd_approximants`: word "Sealed-instance door" (status/jargon); no hypotheses stated
- u35 `RH.ConnectLeeYang.rh_of_deBruijn_sequence`: cites thesis theorem `RealRootedClosed.rh_of_zero_mem` (not in this repo); is a fragment with no stated conclusion
- u35 `RH.ConnectRuelle.rh_of_leeYang_ising_approximants`: word "sealed" (status) and a proof-route narrative ("leaves exactly one hypothesis") rather than the statement
- u35 `RH.ConnectRuelle.realRooted_limit_realZeros`: word "Sealed" in the parenthetical (status)
- u35 `RH.Ruelle.PrimonFerromagnet.primonZ_zero_coupling`: label "S19" is not defined in the repo
- u35 `RH.Ruelle.PrimonFerromagnet.free_gas_zero_re_half`: label "S19" and the name `PrimonGasLeeYang.finite_gas_zero_re` are not in the repo
- u35 `RH.ConnectRuelle.rh_of_primon_stages`: word "sealed" and "door"; names no hypotheses or conclusion
- u35 `RH.ConnectRuelle.eichler_mass`: cites "the thesis" and "sealed masses" (not in this repo)
- u35 `RH.ConnectRuelle.ising167_ne_zero`: word "sealed" in "the sealed 167 graph"
- u35 `RH.ConnectRuelle.ising167_ne_zero_sealed`: "Same for the thesis coupling ... sealed" refers to context outside the statement
- u35 `RH.ConnectRuelle.ising167_zeros_on_circle_sealed`: "The same for the thesis coupling ... sealed" refers to context outside the statement
- u35 `RH.ConnectRuelle.brandt167_two_circle_theorems`: word "sealed" and the unexplained term "photon-free eigenvalue"
- u35 `RH.ConnectRuelle.ramanujan_iff_site`: word "sealed" (status)
- u35 `RH.ConnectRuelle.ising167_centered_zeros_real`: word "sealed" (status)
- u35 `RH.ConnectLeeYang.widenCore_of_leeYang_stages`: word "sealed" and the "discharged" status wording
- u35 `RH.ConnectLeeYang.L_ne_zero_of_stages`: word "sealed" (status)
- u35 `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`: word "sealed" and proof-route narrative (names of proofs for each direction)
- u36 `RH.Hammer.WidenHammer.weilForm_dilate`: word "sealed" and gives no formula
- u36 `RH.Hammer.WidenHammer.widen_iff_dilation`: figurative ("exactly the hole: no loss, no gain"), states nothing checkable
- u36 `RH.Hammer.ResonanceStrip.zeta_resonance_strip`: headline claims about "every ζ-resonance of the modular surface" and a "scattering matrix", neither of which is in the repo; the Lean concerns only s = ρ/2
- u36 `RH.Hammer.ResonanceStrip.denom_ne_zero_of_half_le_re`: refers to "φ", "the squeeze half-plane", "compact spectra", "resonance-free", none defined in the repo
- u36 `RH.Thesis.CC.Skel.Fill.eps_form_bound_of_upper`: names "N2", "CC Theorem 11", `MISSING.md` and "lemma U" (not in the repo) and says the upper bound "is missing" (status)
- u36 `RH.Thesis.CC.Skel.Fill.sonin_trace_identity_of_parts`: label "N1" is not defined in the repo
- u36 `RH.SquareWave.squareWaveConverges`: status "proved" and the name `scaffold_squareWaveConverges`, which does not exist in the repo
