# thesis_band_rerun — proposal (registered 2026-11-08, before any computation)

Tom: "arb ball is what a week's calculation?", "run it". The thesis's band certificate
(`intake/raw/thesis_rh/stability_band_1_to_299.md` §§7–9; scripts `259_ball_certificate_multi.sage`, `265_lean_hypotheses_certificate.sage`,
both read end to end) discharges, in arb ball arithmetic, the five hypotheses of the thesis Lean's
`RiemannHypothesis.FiniteCertificate.headCertificate_of_finite` (`intake/raw/thesis_rh/lean_rh_final/`, Lean v4.28). At `x₁ = 7/2` the
reduction gives `0 ≤ W_x(g)` for every window at every level `x ∈ (1, 7/2]`, which includes level 3, the first open instance
of `widen_core`. This run repeats it at the pin's Sage.

## Disclosure
Nothing of this run has been computed. Seen before: the thesis's receipt `intake/raw/thesis_rh/sage/_out/265_lean_hypotheses_certificate.json`:
`x₁ = 7/2, T = 70, J = 70, prec 200, N = 160`, mp eigenvectors: `λ_cert = 8.649281669301568e−11`, all five hypotheses true, 19 s;
`x₁ = 299/100, T = 45, J = 45, prec 200, N = 64`: NOT certified (the falsifier the thesis registered). Scripts copied to
`compute/sage/thesis_band/`: 259 byte-identical; 265 identical except its receipt path (working directory instead of the script's
folder, line marked `PORT`), so the run writes nothing into intake.

## QUESTION
At `x₁ = 7/2, T = 70, J = 70, prec 200, N = 160` (mp eigenvectors), does 265 report all five hypotheses (`hJ, hJh, hlam, hdelta, hS`)
true, and does the N = 64 control at `x₁ = 299/100, T = 45, J = 45` fail?

## HYPOTHESIS
H: the 7/2 run is `all_hypotheses = true` with `λ_cert` equal to the thesis's to 6 significant digits; the control is not certified.

## WHAT WOULD REFUTE IT
The 7/2 run reports any hypothesis false, or `block_status` other than `CERTIFIED`.

## Verdict rule
positive: H. negative: the refutation. inconclusive: anything else (e.g. certified with `λ_cert` differing beyond 6 digits, or the
control certified).

## Scope (what a positive does not give)
Not kernel-checked: the five hypotheses rest on arb and the script. The thesis Lean's `weilForm`, `IsWindow` are its own (v4.28);
that they agree with the DAG's `RH.Thesis.weilForm`, `IsWindow` is not checked here, nor is the normalisation gap between the
thesis's `λ_cert` (head form, pole term kept) and `widen_budget`'s `λ(3) = 9.451e−4` (photon-free minimum).

## NODES
RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff (context only; no statement edited).
