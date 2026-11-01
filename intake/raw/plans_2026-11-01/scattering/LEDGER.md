# Scattering LEDGER: ζ's zeros as resonances of SL₂(ℤ)\ℍ (2026-11-01)

Files (this folder):
* `Scattering.lean`: 1226 lines, namespace `RH.Paths.Scattering`, 2 `sorry`. It imports sealed Vendor modules
  (`Vendor.Nov01.{XiConj, GraphCasimir, RealZeros, Ramanujan167}`) and targeted Mathlib, so it is visible to the LSP.
  Compile with `lake env lean intake/raw/plans_2026-11-01/scattering/Scattering.lean` (about 9 s at the pin).
* `NOTES.md`: sources, what is proved, the sorries, and the verdict.

No `lake build`, nothing installed, nothing committed, no branch switched, nothing written outside this folder.
The `#print axioms` check was piped through `lake env lean --stdin`, so no scratch file was written.
Forbidden-pattern scan of the file is clean: no axiom, native_decide, #eval, unsafe, extern, implemented_by or partial def.

## Verdict in one line
The door `RH ⟺ resonances of φ in 0 < Re s < ½ lie on Re s = ¼` is **proved** and so is the Eisenstein constant
term. Both are reformulations: the scattering structure is unitary on `Re s = ½`, the zeros sit at `Re s = ¼`,
and the only positivity available (Lax–Phillips contraction) gives `Re ρ ≤ 1`. No sorry is an RH-progress fill
candidate.

## Shape
```
RiemannHypothesis
 <-> rh_iff_resonances_quarter : RH <-> (0<Re s<1/2, IsPole phi s -> Re s = 1/4)        PROVED
      isPole_phi_iff : (0<Re s<1/2) IsPole phi s <-> zeta(2s) = 0                       PROVED (isolated zeros via sealed xi)
      rh_iff_zeta_two_mul, zeta_zero_strip                                              PROVED
 <-> rh_iff_resonances_re_le_quarter (one-sided; isPole_phi_reflect s -> 1/2 - conj s)  PROVED
 <-> rh_iff_casimir_parabola : resonance lambda on Re lambda = 3/16 + 4 (Im lambda)^2   PROVED
 <-> LaxPhillips.rh_iff_LP_vertical / rh_iff_LP_decay  (given L.ModularSpectrum)         PROVED
       laxPhillips_modular_exists                                                       SORRY (deep; abstract form, caveat in NOTES)
phi facts: phi_one_sub, phi_mul_one_sub_iff, phi_conj, norm_phi_critical, tendsto_phi_half (= -1),
           phi_differentiableAt_of_half_lt_re, resonance_im_ne_zero                     PROVED
three_floors (modular / archimedean / graph-167, one casimir)                           PROVED
Eisenstein: hypLap_constantTerm, summable_eisSummandS, eisensteinStar_eq_zeta_mul,
            integral_inv_sq_add_sq_cpow, hasSum_row_unfold, hasSum_integral_eisSummandS,
            phi_eq_classical, eisensteinE_constantTerm                                  PROVED
            hypLap_eisensteinE                                                          SORRY (routine, off the RH path)
Lax-Phillips: Z_add (semigroup law), norm_Z_le, eigen_re_nonpos, resonance_re_le_half_of_LP   PROVED
```

## `#print axioms` (printed from a stdin copy of the file, at HEAD 6957994d)
```
phi_one_sub, phi_mul_one_sub_iff, phi_conj, norm_phi_critical, tendsto_phi_half,
phi_differentiableAt_of_half_lt_re, isPole_phi_iff, rh_iff_zeta_two_mul, rh_iff_resonances_quarter,
isPole_phi_reflect, rh_iff_resonances_re_le_quarter, resonance_im_ne_zero, three_floors,
casimir_parabola_iff, rh_iff_casimir_parabola, casimir_resonance_on_line, hypLap_constantTerm,
summable_eisSummandS, phi_eq_classical, eisensteinStar_eq_zeta_mul, integral_inv_sq_add_sq_cpow,
eisensteinE_constantTerm, LaxPhillips.Z_add, LaxPhillips.eigen_re_nonpos,
LaxPhillips.rh_iff_LP_vertical, LaxPhillips.rh_iff_LP_decay
                                  : [propext, Classical.choice, Quot.sound]
hypLap_eisensteinE, laxPhillips_modular_exists
                                  : [propext, sorryAx, Classical.choice, Quot.sound]
```

## Open, exactly
* `hypLap_eisensteinE {s : ℂ} (hs : 1 < s.re) {z : ℂ} (hz : 0 < z.im) : hypLap (eisensteinE s) z = casimir s * eisensteinE s z`
* `laxPhillips_modular_exists : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (L : LaxPhillips H), L.ModularSpectrum`

## Seal candidates (for Tom; nothing staged)
The constant-term chain (`eisensteinE_constantTerm` and its five lemmas) and `LaxPhillips.Z_add` are sorry-free,
pure trio, and RH-independent. They are natural Gate A statements if wanted. The door
`rh_iff_resonances_quarter` is a pure-trio equivalence like `rh_iff_casimir_floor`.

## Note
During the session a post-bash hook reported `LOCK: Theorems/Thm_RH_Thesis_Polya_HZero_polya_even.lean is locked
but missing`. That file belongs to the unit-26 work on `node/unit26-hzero`; this pass did not touch it.
