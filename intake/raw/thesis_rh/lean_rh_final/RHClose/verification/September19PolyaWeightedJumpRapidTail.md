# Reusing Pólya decay for the weighted edge tail — 2026-09-19

`RHClose/PolyaWeightedJumpRapidTail.lean` was checked directly with
`LEAN_NUM_THREADS=2 lake env lean -j2 -M6144`. The selected file exited 0
without warnings. All twelve printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

The theorem stands on the existing public
`RiemannHypothesis.PolyaKernelSchwartz.polya_decay_two_sided`; its elementary
exponential comparison follows that source's private `exp_dominates`
argument. It proves that for every real rate `A`, `|Phi(u)| <= C exp(-A u)`
for all sufficiently large positive `u`.

The subsequent checked lemmas apply this tail on the two possible compact
support intervals of `f(w)-f(w+u)`, integrate over an interval of length
`u+log x`, and prove for every rate `A` an eventual bound
`weightedJump Phi f u <= D (u+log x) exp(-A u)`. Taking `A=20`, the existing
`vonMangoldt_le_log` and the real p-series API give
`Summable (fun n => n^12 * ‖primeEdgeLp f n‖^2)`. The elementary
`2ab <= a^2+b^2` comparison then proves
`Summable (fun n => n^5 * ‖primeEdgeLp f n‖)` for every `IsWindow x f` with
`x>1`. The formerly named analytic hypothesis in
`BrandtPeterssonEdgeError.edgeError_tendsto_zero_of_weighted_summable` is
therefore discharged. This does **not** construct an Eichler trace tower or
the archimedean/variance transport needed for RH.
