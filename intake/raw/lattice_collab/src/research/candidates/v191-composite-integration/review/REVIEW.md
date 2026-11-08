# Independent V191 review

**PASS at the stated sphere-integration and finite-cost scope.** Independent
reviewer `/root/v191_review` did not author this candidate. No corrections
or unproved suppliers remain at this scope. All 30 frozen author artifacts
match; exact hashes, declarations and evidence are in `VALIDATION.json`.

The generic integrability statements cover arbitrary real b,i,j, epsilon>0
and every real t. Localized oscillation is integrable by V187 smoothness.
Weighted `exp(+I*t*phi)*D` is identified pointwise with
`S - I*t*localized`, where S is the full ordered sum of tangent derivatives
of the unchanged smooth V189 amplitudes. Thus profile zeros require no
false global continuity or differentiability assumption for the total-log
phase. Integrating S uses the existing original-sphere rotation result for
every r,s:Fin8, including diagonal pairs. The literal half in V189's
coefficient and the independent V190 divergence remain unchanged.

The generic identity and its physical-shell restriction hold for all real t,
including zero, every positive shell pair and every ordered b,i,j, with no
nonmatch, profile-nonzero or AE premise. Their sign is exactly
`I*t*localizedCorrelation = -integral(exp(+I*t*actualPhi)*D)`.
V179 and V187 supply exact restriction to the independently defined original
correlation. The inspected normalization retains physical k/12,
`(normSq b)^-1` and `(normSq i)^-1`, both b appearances in
`b star (h star (conj b star v))`, and literal R_j after R_i after A_b.
All integrals use the same normalized probability `sphereMeasure`.

The cost is independently defined as the integral of abs(D). Continuity of
V190 D on the compact sphere proves explicit integrability for arbitrary
real parameters and every real epsilon, including zero and negative values;
nonnegativity follows pointwise. The norm inequality retains all real t.
Only division introduces t!=0. The all-triple outer-correlation estimate
uses exactly the measure of `{norm C <= 2*epsilon}`. Only the last estimate
uses independent whole-sphere nonmatch; its single K precedes every shell,
triple, epsilon and time quantifier and multiplies exactly
`(m^8*n^8*(2*epsilon))^(1/3840)`. It bounds the localization error only.

Fresh offline pinned Lean 4.28.0 validation passes all 16 targets; all
source/object/log triples match the author. The 251 upstream identities and
30 compiler input pins agree. Exhaustive defining-module auditing covers
11 constants: 10 public, zero private and generated
`V187.localizedCompositeCorrelation.congr_simp`, despite its older namespace.
Only propext, Classical.choice and Quot.sound occur, at default proof limits.
Independent compiled inspection covers all 11 types, 13 direct suppliers and
five normalization definitions. Full build/log evidence is retained.

No uniform derivative-cost estimate, epsilon optimization, complete weighted
shell sum, quantitative height transfer, signed bound or RH result is proved.
The actual-height connection remains proved. Uniform H-G transfer,
independent signed every-height control and the exact RH implication remain
three separate open obligations. All review jobs are complete. Root owns
release integration and focused commit/push; no successor is started.
