# Jensen LEDGER: the Jensen-polynomial / Turán route at the 1D level (2026-11-01)

Files (this folder):
* `Jensen.lean`: 927 lines, namespace `RH.Jensen`, 4 `sorry`, all in §8 (skeleton). It imports `Mathlib`,
  `Vendor.Nov01.Polya` and the sealed `Theorems.Thm_RH_Thesis_Polya_{iteratedDeriv_xiLine_even, iteratedDeriv_xiLine_odd,
  HZero_polya_even}`. Compile with `lake env lean intake/raw/plans_2026-11-01/jensen/Jensen.lean` (about 5 s at the pin).
* `NOTES.md`: sources, what is proved, the exact sorries, the Turán answer, the GORZ assessment, the verdict.
* `phi_numerics.py`: a floating-point sanity check (pure `/usr/bin/python3`, no packages) for the numbers quoted in
  NOTES.md. It is not a `compute/` receipt.

No `lake build` was run, nothing was installed, nothing committed, no branch switched, and nothing was written outside
this folder except one scratch copy for `#print axioms`, in the session scratchpad. The forbidden-pattern scan of
`Jensen.lean` (the `scripts/forbidden-scan.sh` regex) is clean.

## Verdict in one line
Pólya's direction `(∀ d ≥ 1, J^{d,0} hyperbolic) → RiemannHypothesis` is **proved** end to end. The Turán inequalities
`(2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²` (= `J^{2,n}` hyperbolic) are **proved from one explicit kernel property**,
`PhiLogConcave` (log Φ(√s) concave). That property, Pólya's Φ′ < 0 near 0, the converse Jensen direction and GORZ are
the 4 sorries.

## Shape
```
RiemannHypothesis
 <- rh_of_jensen_hyperbolic : (forall d >= 1, Hyperbolic (jensenPoly d 0)) -> RH          PROVED
      tendstoLocallyUniformly_jensenApprox : J^{d,0}(-z^2/d) -> Xi locally uniformly     PROVED (Tannery + jw <= 1/j!, jw -> 1/j!)
      jensenApprox_realRooted : J^{d,0} hyperbolic -> zeros of J^{d,0}(-z^2/d) real      PROVED (positive coefficients)
      rh_of_realRooted_approximants (vendored door, Hurwitz)                             SEALED/VENDORED
 <-> rh_iff_jensen_hyperbolic (-> uses jensen_hyperbolic_of_rh)                           SORRY (LP theory) for ->
Hyperbolic (jensenPoly 2 n) <-> (2n+1) b n b(n+2) <= (2n+3) b(n+1)^2  [hyperbolic_two_iff_turan] PROVED
   <- turan_of_phiLogConcave (PhiLogConcave)                                              PROVED
        <- turan_of_monotone (general: f>0, moments, boundary, q monotone)                PROVED
   PhiLogConcave = phi_logConcave                                                         SORRY (CNV key lemma; not RH-strength)
Xi z = 4 sum (-1)^m b m z^(2m)/(2m)! = sum gamma m (-z^2)^m/m!   [hasSum_xiLine, _gamma]  PROVED
Phi > 0, b m > 0, gamma m > 0                                                             PROVED
HasDerivAt Phi (sum phiTermD) on u > 0; |Phi'| <= C e^{13u/2 - pi e^{2u}}                PROVED
Phi' < 0 on u >= 1/100                                                                    PROVED
Phi' < 0 on 0 < u < 1/100                                                                 SORRY (Polya)
gorz : forall d, exists N, forall n >= N, Hyperbolic (jensenPoly d n)                     SORRY (GORZ 2019)
```

## #print axioms (scratch copy of the file plus `#print axioms` lines, `lake env lean`)
`[propext, Classical.choice, Quot.sound]`: `Phi_pos`, `b_pos`, `hasSum_xiLine`, `hasSum_xiLine_γ`, `γ_pos`,
`quadratic_realRoots_iff`, `γ_turan_iff_b`, `hyperbolic_two_iff_turan`, `tendstoLocallyUniformly_jensenApprox`,
`jensenApprox_realRooted`, **`rh_of_jensen_hyperbolic`**, **`turan_of_monotone`**, `hasDerivAt_Phi`, `abs_deriv_Phi_le`,
`deriv_Phi_neg_of_ge`, **`turan_of_phiLogConcave`**, `jensen_two_hyperbolic_of_phiLogConcave`.

`[propext, sorryAx, Classical.choice, Quot.sound]`: `turan`, `deriv_Phi_neg`, `rh_iff_jensen_hyperbolic`, `gorz`.

## Remaining sorries (exact statements)
1. `theorem phi_logConcave : PhiLogConcave`, where
   `PhiLogConcave := MonotoneOn (fun t => -deriv Phi t / (t * Phi t)) (Set.Ioi 0)`.
2. `theorem deriv_Phi_neg_of_lt {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 100) : deriv Phi u < 0`.
3. `theorem jensen_hyperbolic_of_rh (h : RiemannHypothesis) (d n : ℕ) : Hyperbolic (jensenPoly d n)`.
4. `theorem gorz (d : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → Hyperbolic (jensenPoly d n)`.

Fill candidates: 1 is the one that pays. It is explicit, not RH-strength, and makes Turán unconditional. 2 is
self-contained numeric analysis. 3 needs Laguerre–Pólya infrastructure. 4 needs a uniform Laplace method. None of the
four would close RH.
