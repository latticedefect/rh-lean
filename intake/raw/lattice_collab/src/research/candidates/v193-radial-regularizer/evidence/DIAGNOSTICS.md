# Bounded author diagnostics

The first three-target attempt compiled unchanged V192, then rejected the
unsupported `HasFDerivAt.div_const` API in the new derivative proof. Replace
it by `mul_const` on the reciprocal, with the literal division identified.
The first affected-only attempt then required explicit definitional alignment
of the composed scalar-times-identity map under `fderiv`; a `change` statement
resolved that without changing the mathematical statement. All other new
proofs elaborated before these corrections.

The corrected affected proof/audit and final fresh combined build passed
without warnings. Source/object/log hashes match for both affected targets;
the unchanged V192 supplier also matches the first fresh build. No proof limits,
assumptions, actual objects, or imported mathematical scopes were changed.
