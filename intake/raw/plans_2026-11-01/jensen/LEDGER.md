# Jensen LEDGER: the Jensen-polynomial / Turán route at the 1D level (2026-11-01)

Files (this folder):
* `Jensen.lean`: 2537 lines, namespace `RH.Jensen`, 3 `sorry`, all in §8 (skeleton).
  - It imports `Mathlib`, `Vendor.Nov01.Polya` and the sealed
    `Theorems.Thm_RH_Thesis_Polya_{iteratedDeriv_xiLine_even, iteratedDeriv_xiLine_odd, HZero_polya_even}`.
  - Compile with `lake env lean intake/raw/plans_2026-11-01/jensen/Jensen.lean` (about 12 s at the pin).
  - §7½ is a verbatim copy of the body of `LogConcave.lean`, as `namespace LC`.
* `LogConcave.lean`: 1628 lines, namespace `RH.Jensen.LC`, 0 `sorry`, no warnings.
  - It proves `phi_logConcave_of`. The imports are as above, minus the two `iteratedDeriv` theorems.
  - Compile with `lake env lean intake/raw/plans_2026-11-01/jensen/LogConcave.lean` (about 9 s).
* `certgen/`: the certificate generators, in exact `fractions` under pure `/usr/bin/python3`.
  - `gen_points.py` computes the grid-point enclosures. `gen_s6.py` computes the shifted-Horner cells for `Φ⁽⁶⁾ ≤ 0`.
  - `emit.py` writes the generated §I block to `numerics.lean.txt`, and `splice.py` puts it into `LogConcave.lean`.
  - `plug.py` copies the `LogConcave.lean` body into `Jensen.lean` §7½ and closes `phi_logConcave`.
  - Rerun after any change, in this order: `emit.py > numerics.lean.txt`, then `splice.py`, then `plug.py`.
  - Every generated number is re-checked by `norm_num` in Lean. These scripts are not `compute/` receipts.
* `NOTES.md`: sources; what is proved, including §7½ (method, cut, grid, slack); the exact sorries; the Turán answer; the
  GORZ assessment; the verdict.
* `phi_numerics.py`: a floating-point sanity check (pure `/usr/bin/python3`, no packages) for the numbers quoted in
  NOTES.md. It is not a `compute/` receipt.

What was not done:
* No `lake build` was run. Every compile was a single `lake env lean`, one at a time.
* Nothing was installed or committed, and no branch was switched.
* Lean files were written only in this folder. The `#print axioms` checks ran on temporary copies, `scratch_*.lean`, in
  this folder, which were then deleted.
* Before the hook blocked such writes, a few exploratory floating-point Python scripts were written to the session
  scratchpad.

The forbidden-pattern scan of `Jensen.lean` and `LogConcave.lean` (the `scripts/forbidden-scan.sh` regex) is clean. No
`maxHeartbeats` option is used.

## Verdict in one line
**The Turán inequalities `(2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²`, equivalently `J^{2,n}` hyperbolic for every `n`, are
proved unconditionally.** `phi_logConcave` (log Φ(√s) concave) is now a theorem. Pólya's direction
`(∀ d ≥ 1, J^{d,0} hyperbolic) → RiemannHypothesis` is proved end to end. Three sorries remain: Pólya's Φ′ < 0 near 0,
the converse Jensen direction, and GORZ.

## Shape
```
RiemannHypothesis
 <- rh_of_jensen_hyperbolic : (forall d >= 1, Hyperbolic (jensenPoly d 0)) -> RH          PROVED
      tendstoLocallyUniformly_jensenApprox : J^{d,0}(-z^2/d) -> Xi locally uniformly     PROVED (Tannery + jw <= 1/j!, jw -> 1/j!)
      jensenApprox_realRooted : J^{d,0} hyperbolic -> zeros of J^{d,0}(-z^2/d) real      PROVED (positive coefficients)
      rh_of_realRooted_approximants (vendored door, Hurwitz)                             SEALED/VENDORED
 <-> rh_iff_jensen_hyperbolic (-> uses jensen_hyperbolic_of_rh)                           SORRY (LP theory) for ->
jensen_two_hyperbolic : forall n, Hyperbolic (jensenPoly 2 n)                             PROVED (unconditional)
Hyperbolic (jensenPoly 2 n) <-> (2n+1) b n b(n+2) <= (2n+3) b(n+1)^2  [hyperbolic_two_iff_turan] PROVED
   turan : forall n, (2n+1) b n b(n+2) <= (2n+3) b(n+1)^2                                 PROVED (unconditional)
   <- turan_of_phiLogConcave (PhiLogConcave)                                              PROVED
        <- turan_of_monotone (general: f>0, moments, boundary, q monotone)                PROVED
   PhiLogConcave = phi_logConcave = LC.phi_logConcave_of Phi_pos deriv_Phi_neg_of_ge     PROVED (cut u1 = 4/25)
        <- monotone_of_D : (D = t Phi Phi'' - t Phi'^2 - Phi Phi' <= 0 on t > 0)          PROVED (q' = -D/(t Phi)^2)
        <- D_nonpos_large : t >= 4/25                                                     PROVED (n = 1 dominates; tanh t <= t;
                                                                                                  polynomial certificate Rf_nonneg)
        <- D_nonpos_small : 0 < t <= 4/25                                                 PROVED (D = t^3 (Phi beta - alpha^2);
                                                                                                  alpha up, beta down, Phi down;
                                                                                                  5 grid cells, norm_num enclosures)
             S1_zero, S3_zero, S5_zero (Phi even: sealed polya_even + parity_deriv)        PROVED
             S6_nonpos : Phi^(6) <= 0 on [0, 4/25]                                        PROVED (3 shifted-Horner cells)
             hasDerivAt_S : Phi^(k) termwise on u > -1/4, k <= 6                          PROVED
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
`deriv_Phi_neg_of_ge`, **`turan_of_phiLogConcave`**, `jensen_two_hyperbolic_of_phiLogConcave`, and from this pass
**`phi_logConcave`**, **`turan`**, **`jensen_two_hyperbolic`**, `LC.phi_logConcave_of`, `LC.D_nonpos_small`,
`LC.D_nonpos_large`, `LC.S6_nonpos`, `LC.S5_zero`.

`[propext, sorryAx, Classical.choice, Quot.sound]`: `deriv_Phi_neg`, `rh_iff_jensen_hyperbolic`, `gorz`.

## Remaining sorries (exact statements)
1. `theorem deriv_Phi_neg_of_lt {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 100) : deriv Phi u < 0`.
2. `theorem jensen_hyperbolic_of_rh (h : RiemannHypothesis) (d n : ℕ) : Hyperbolic (jensenPoly d n)`.
3. `theorem gorz (d : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → Hyperbolic (jensenPoly d n)`.

Fill candidates:
- 1 is now a few lines from what §7½ already proves. For `t ≤ 17/200`, `Φ′(t)/t ≤ α(17/200) < 0`, from
  `LC.alpha_mono`, `LC.S1_a1` and `LC.chain_of`. It was not done in this pass.
- 2 needs Laguerre–Pólya infrastructure.
- 3 needs a uniform Laplace method.

None of the three would close RH.
