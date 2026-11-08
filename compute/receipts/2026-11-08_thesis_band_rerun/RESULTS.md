# thesis_band_rerun — results

VERDICT: positive

| run | x₁ | T | J | N | block | λ_cert | hJ | hJh | hlam | hdelta | hS | all | time |
|---|---|---:|---:|---:|---|---:|---|---|---|---|---|---|---:|
| level 3 band | 7/2 | 70 | 70 | 160 | CERTIFIED | 8.649281669301568e−11 | ✓ | ✓ | ✓ | ✓ | ✓ | **✓** | 14.8 s |
| control (thesis falsifier) | 299/100 | 45 | 45 | 64 | NOT certified | 0 | ✓ | ✓ | ✗ | ✓ | ✗ | ✗ | 3.1 s |

`λ_cert` at 7/2 equals the thesis's receipt (`intake/raw/thesis_rh/sage/_out/265_lean_hypotheses_certificate.json`) to every printed
digit. The control fails as the thesis's did (too few quadrature nodes: the block's balls are too wide to certify).

## Reading (written after the run; the verdict above is the registered rule's)
- With the thesis Lean's reduction (`FiniteCertificate.headCertificate_of_finite`, `StabilityBand`; sorry-free, Lean v4.28), the five
  hypotheses discharged here give `0 ≤ W_x(g)` for every window at every level `x ∈ (1, 7/2]`: in the thesis's definitions, level 3.
- Not kernel-checked: the hypotheses rest on arb and the script, not on Lean.
- Not checked: that the thesis Lean's `weilForm` and `IsWindow` agree with the DAG's `RH.Thesis.weilForm` and `IsWindow`, and the
  normalisation gap between the thesis's `λ_cert` (the flattened head form at T = 70, pole term kept) and `widen_budget`'s
  photon-free `λ(3) = 9.451e−4`.
