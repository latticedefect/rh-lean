# icosian_e8 -- 2026-10-30

## Proposal
- QUESTION: Tom ("can you use it to prove we have this mapped to e8"; "add the coverage check and commit it"): certify in
  Lean that the icosian ring with the golden-twisted norm is E8.
- HYPOTHESIS: Conway–Sloane (SPLAG ch. 8): it is. Certificate, not a prediction test.
- NODES: none (a certificate; `Certificates/Cert_icosianE8.lean`).

## Environment
Sage 10.9 (`sage compute/sage/icosian_e8/icosian_e8.sage <out_dir>`); Lean v4.33.1 / Mathlib 0df444a (`lake build Certificates`).

## Commands (from the repository root)
    sage compute/sage/icosian_e8/icosian_e8.sage compute/receipts/2026-10-30_icosian_e8/data
    lake build Certificates

Wall clock: 21:3x – 21:5x EDT. The three 120-row checks use `decide +kernel` (plain `decide` exceeded the default budget);
no `maxHeartbeats` change, no `native_decide`.
