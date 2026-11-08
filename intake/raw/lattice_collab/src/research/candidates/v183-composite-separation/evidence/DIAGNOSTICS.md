# Concise author diagnostics

- Initial sandbox Docker calls could not access the local socket. Authorized escalation enabled the offline read-only-source compile; no Lean compilation ran in the rejected socket calls.
- The metric helper first used Docker's default working directory; Lean rejected the source as outside `/opt/lean-audit`. Setting the source working directory resolved this without source changes. The first actual helper proof compilation passed with no diagnostics.
- The first main proof compile found that `rw` could not infer the `eval₂Hom` in the raw input evaluation. Supplying the exact ring homomorphism to `fieldNormPoly_map` resolved the elaboration; vector and profile normalization already compiled.
- The first coefficient endpoint compile needed explicit `ℤ` annotations before the real coefficient cast. Adding `((coeff ... : ℤ) : ℝ)` resolved all five elaboration errors. The next complete main-source incremental compile passed with no diagnostics.
- The first final Docker launch read a truncated mounted checker and reported Python `SyntaxError` at line 250. The host file was complete and passed `py_compile`; the unchanged command rerun read the complete file and passed. Its concise exact launch diagnostic is retained as `INITIAL_LAUNCH_DIAGNOSTIC.log`. No Lean target ran during that failed launch, and its output directory was empty.
- The final fresh eight-target build passed: seven mathematical logs are empty; Audit.log lists all 46 constants from both owned defining modules and their transitive axioms. No proof resource limit was changed.

Development runners, bytecode and intermediate objects are not release members. The final checker and retained command/environment/hash records reproduce the whole unit.
