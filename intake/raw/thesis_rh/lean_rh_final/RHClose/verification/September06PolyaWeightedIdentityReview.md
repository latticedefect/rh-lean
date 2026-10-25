# Independent review: Pólya weighted identity continuation

Date: 2026-09-06

Scope: read-only mathematical and Lean-API review of the six continuation
modules below. No Lean process, MCP process, build, or Lean-source edit was
used for this review.

## Reviewed sources

| Module | Reviewed SHA-256 | Status at review time |
|---|---|---|
| `PolyaCutoffMoments.lean` | `202e935016cbc4698b09f2ad4aa1da15f0f236b1ac397b6ef5a966846315ca02` | selected-file CLI accepted |
| `PolyaWeightedJumpLimit.lean` | `fbac44c7fd4c9e39f766aa40b3faab6a43cd5e48635807a6711d76fd6c205087` | selected-file CLI accepted |
| `PolyaWeightedEnergyLimit.lean` | `f737b4b67254bef00b4708a95be0f859bb097b5161dcc14f5102eb6de8f0f03d` | selected-file CLI accepted |
| `PolyaLevyEnergyLimit.lean` | `2c59dccc9c85f87ec5cbb0eb73d71c2a4ac5078f2a5a3c88651b50517644e7d0` | selected-file CLI accepted |
| `PolyaPrimeEnergyLimit.lean` | `2217faeea57e23fd2e63a21145528296cd86367f261096cbac1af40fd7754e96` | selected-file CLI accepted, six public declarations standard-three only |
| `PolyaWeightedIdentity.lean` | `c96d4c39ad23a6cd5136ec5860999e55bedebb773f2198dbf6b730996326834e` | selected-file CLI accepted, eleven public declarations standard-three only |

## Mathematical audit

The constants in the chain are correct. `polyaTransform_holds` at zero and
`xi_zero` give

`poleMoment Phi = (1/2) * xi 0 = 1/4`.

Writing

`A = poleMoment (Phi * f)` and `B = poleMoment (Phi * f^2)`,

the finite cancelled energy tends to

`D = weilForm x (Phi * f) - 2*A^2 + (1/2)*B`.

The final correction is `4*B - 16*A^2`, so one eighth of it is exactly
`(1/2)*B - 2*A^2`. Consequently the proposed identity

`weilForm x (Phi * f) = polyaWeightedEnergy f - (1/8) * polyaVarianceCorrection f`

has the right sign and factor. Since `poleMoment Phi = 1/4`, the correction is
also the variance of `f` for the normalized weight `4*Phi(w)e^{-w/2} dw`, but
the formal identity does not rely on that interpretation.

The cutoff moment limit uses a genuine integrable envelope obtained from the
Mellin integrability of `Phi` at zero. The compact-support lemmas correctly use
the flat core of the cutoff and cover both `Phi*f` and `Phi*f^2` eventually
exactly.

For each fixed translation, the full weighted-jump integrand is integrable:
the squared translated difference has compact support when `f` does, and all
other factors are continuous. The cutoff factors are nonnegative, bounded by
one, increase with the cutoff index, and converge pointwise to one. The
dominated and monotone convergence arguments therefore have the required
measurability, domination, and sign conditions.

The infinite Levy component does not use the default value of an
unsummable `tsum`. First, each full translation integrand is proved integrable
with `MeasureTheory.integrable_of_tendsto`, using an eventual scalar bound on
the nonnegative cutoff energy. Monotone integral convergence identifies every
fixed exponential component. Uniform bounds on arbitrary finite subsets then
prove `Summable fullWeightedLevyTerm`; only after that does Tannery exchange
the cutoff limit with the series.

The infinite prime component likewise proves summability before using its
`tsum`. Every finite initial segment is eventually contained in the moving
prime range; the separately inserted index zero contributes zero because
`Lambda 0 = 0`. Fixed-shift convergence and the finite scalar bound yield
`Summable fullWeightedPrimeTerm`. The moving term has finite support, is
dominated by the now-summable full term, and Tannery gives the full prime limit.
Thus both components used by the final window identity are genuinely finite.

`polyaWeightedEnergy_nonneg` is stated for arbitrary `f`, while its two
summability theorems require `IsWindow x f`. For a non-window function the
bare real `tsum` can have its library default behavior if the family is not
summable, so this unrestricted nonnegativity theorem should not by itself be
advertised as an infinite-energy existence statement. This creates no loophole
in the exact identity or the final equivalence: every use there has an
`IsWindow` hypothesis, and both component summability theorems apply.

The quotient bridge covers the complete window domain. Proved strict
positivity of `Phi` makes `g/Phi` smooth; evenness and compact-window support
are preserved, and `Phi*(g/Phi)=g` pointwise. No positivity of `f`, Weil
positivity, RH, spectral assumption, or physical identification is smuggled
into the energy identity.

The exact scope of `polyaGap_iff_rh` is therefore:

`PolyaGap` for every `x > 1` and every `IsWindow x f` is equivalent to the
existing all-window Weil stability criterion, hence equivalent to RH. The new
identity gives an exact reformulation and a concrete remaining inequality; it
does not prove that inequality and is not an unconditional proof of RH.

## Resolved compile item and remaining checks

The first selected-file attempt for `PolyaWeightedIdentity.lean` had failed at the
result type of `polyaGap_iff_rh`: after `open RiemannHypothesis`, the token
`RiemannHypothesis` is ambiguous between the root proposition and the opened
namespace's proposition. Root repaired only this qualification, using
`RiemannHypothesis.RiemannHypothesis`. The final source then passed a
warning-free selected-file CLI check at `-j2 -M6144`; all eleven public
declarations reported only `propext`, `Classical.choice`, and `Quot.sound`.
The earlier `sorryAx` output belongs solely to the failed, unelaborated attempt
and is not an axiom result for the accepted source. The combined 43-declaration
Gate audit and final guarded MCP checks were still running at the time of this
review and may be appended separately.

## Conclusion

No mathematical constant, integrability, summability, cutoff-coverage, or
window-coverage defect was found in the reviewed chain. The unrestricted
nonnegativity theorem has the scope caveat above. The namespace ambiguity was
repaired without changing the mathematical statement, and no semantic blocker
remains in the six reviewed modules.

## Root verification addendum

The combined isolated import/axiom audit subsequently passed at `-j2 -M6144`
in 58.931 seconds, warning-free, with all 43 expected public declarations
present exactly once and only standard axioms. The exact checked block was
added to Gate; the full Gate/project was not built.

Both actual guarded MCP sessions completed, 20 successful complete requests
in total. The final session verified the full energy identity, quotient-window
lemma, and `polyaGap_iff_rh` with standard-only axioms and no warnings. All
returned source hashes match the accepted sources above. Both sessions exited
zero, and the final host Lean/Lake process check was empty. The acceptance
manifest and recovery directory use the `September06PolyaEnergyLimits` prefix.
