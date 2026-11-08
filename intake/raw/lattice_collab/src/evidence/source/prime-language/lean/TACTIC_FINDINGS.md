# Generated certificate integration follow-up

The semantic source and driver freeze in `AUTHOR_FREEZE.json` is unchanged.
Root requested compact follow-up probes of its first generated certificate
strategy. These tests do not constitute a validated research program.

- `build-verified.gh39vvd4`: candidate-01's rational `decide` certificates
  failed because rational multiplication/inversion did not reduce. Integer
  primality/root checks passed. The driver rejected the overall build.
- `build-verified.0iv31zm9`: staged expression simplification exposed an
  ambiguous unqualified `latticeQ` and unused prior-value simp arguments.
  `PrimeLang.latticeQ` must be distinguished from `DesertOctavian.latticeQ`.
- `build-verified.lj5lvr6a` and `build-verified.dpbhgb7t`: after qualification
  and selecting only referenced prior-value lemmas, broad `norm_num` still
  left literal vector indexing at coordinates two and above unreduced. The
  nested field-product proofs exceeded the default heartbeat limit as a
  consequence. Adding finite-coordinate lemmas inside `norm_num` did not
  resolve this probe. No limit was raised and no failed claim was accepted.

The exact existing supplier recipe to reuse is in V123 `ProfileWitness.lean`,
private theorems `forward_raw` and `reverse_raw`: first `simp only` unfolds
the algebra and the coordinate literals with `Matrix.cons_val_zero`,
`Matrix.cons_val_one`, `Matrix.cons_val`; then `norm_num` proves the rational
arithmetic. This is a pointer to an unchanged validated source, not a new
certificate strategy claimed verified here. Root is testing the repaired
compiler independently. No worker build remains running.
