# Four-level golden Gross/Kohnen sign test (2026-09-20)

This is a finite arithmetic diagnostic for the RH proof path, not an RH
theorem. It uses the strict $T_2$ golden orbit, not merely any newform with
coefficient field ℚ(√5). At $P=67$ there are two quadratic newform orbits;
only PARI orbit 2 has $a_2=y-1$ and the strict golden factor.

## Reproduced results

| Outer level $P$ | Golden form root number | Tested negative $D$ with nonzero central twists | Finite supplier | Ratio result |
| ---: | ---: | --- | --- | --- |
| 23 | $+1$ | inert $-3,-4,-8,-24$ | unsigned left-order Gross vectors | both real-place spectral norm ratios agree with $\sqrt{|D|/3}$ times twisted-$L$ ratios |
| 67 | $+1$ | inert $-4,-15,-19,-23,-24,-35$ | unsigned left-order Gross vectors | both real-place spectral norm ratios agree with $\sqrt{|D|/4}$ times twisted-$L$ ratios |
| 107 | $-1$ | split $-7,-15,-20,-43,-51,-67$ | signed Kohnen $T(9)$ eigenform | both real-place Gross–Zagier-formula height ratios relative to $-15$ equal the signed coefficient squares |
| 167 | $-1$ | split $-15,-20,-23,-35$ | signed Kohnen eigenform | prior receipts 104 and 110 show the corresponding two-place square law; not rerun here |

The new reproducible checks are
[`sage/heegner_107_two_place_ratio_2026_09_20.gp`](sage/heegner_107_two_place_ratio_2026_09_20.gp)
and
[`sage/gross_positive_branch_ratio_2026_09_20.py`](sage/gross_positive_branch_ratio_2026_09_20.py).
The 107 script constructs the plus-space eigenform from the exact $T(9)$
matrix, verifies its $T(25),T(49)$ eigenvalues, then computes the ratios from
twisted $L$-values using receipt 104's Gross–Zagier normalization. Its 12
ratios have maximum relative discrepancy $3.676\times10^{-37}$. The
positive-level script rebuilds the Gross vectors from varying left orders,
projects each to the two $T_2$ eigenlines, and independently computes the
central $L$-value ratios; its 20 comparisons have maximum relative
discrepancy $6.218\times10^{-29}$. Both scripts exited zero.

The sign control is explicit. For $P=23,67$, $\chi_D(P)=-1$ gives twist root
number $+1$, while the tested split controls give root number $-1$ and
central value zero. For $P=107,167$, $\chi_D(P)=+1$ gives twist root number
$+1$, while the tested inert controls give root number $-1$ and central
value zero. This is a measured four-level selection pattern; it is not a
formal all-level root-number theorem.

At $P=107$, normalized signed coefficients for
$D=-7,-15,-20,-43,-51,-67$ are respectively
$-y,1,-1,y+1,2-y,2-2y$, where $y^2-y-1=0$. The two formula-derived
heights at $D=-15$ are approximately $0.1038828718263$ and
$0.0865785936974$ in receipt 104's normalization. These are not
independent geometric computations of Néron–Tate heights at 107;
the common normalization cancels in the tested ratios.

## Boundary for RH

The finite rule is sign-aware: the positive-root levels use central toric/Gross
data on inert negative discriminants; the negative-root levels use signed
Kohnen/Heegner-height data on split discriminants. It supplies no canonical
normalization across varying outer levels, no all-level packet construction,
and no same-window convergence of the *full* Brandt trace (including photon
and complementary cusp) to the Pólya variance and energy. Thus it identifies
a credible finite arithmetic mechanism but does not close RH.

The updated
[`HARTNOLL_ORBITS_HEEGNER_GOLDEN_RH_2026-09-19.md`](HARTNOLL_ORBITS_HEEGNER_GOLDEN_RH_2026-09-19.md)
adds a separate same-window control: its level-167 signed golden-pair probe
finds that no *fixed positive* combination of the two place energies matches
both tested Pólya variances. That floating-point, finite-level result does not
negate the twist/height square laws above; it shows why those laws alone do
not supply the full-Brandt continuum comparison. A separate
[`357_wolfram_signed_heegner_crosscheck.wls`](sage/357_wolfram_signed_heegner_crosscheck.wls)
quadrature reproduces the separated ratios; neither numerical check is an
interval-certified inequality.

## Toothwise quadratic twists are a different test

The earlier signed-packet test multiplies each golden eigenline by one scalar
Kohnen combination. A new
[`heegner_twisted_window_probe_2026_09_20.py`](sage/heegner_twisted_window_probe_2026_09_20.py)
instead evaluates the distinct coefficient-twisted packet
$\sum_{D=-15,-20}b_Dc_D^\sigma\sum_{1<n<167}\chi_D(n)a_\sigma(n)g_n(t)$
on all 51 prime-power teeth. This is a twisted automorphic coefficient model,
**not** the Hecke action on the original Heegner point. Kronecker characters
vanish on 7 and 10 of the teeth respectively, so ramified terms are included
as zeros rather than silently treated as signs.

With $b_{-15}=b_{-20}=1$, the two place-energy ratios for the bump radii
$0.7$ and $1.2$ are $9.33285$ and $11.74305$; the Pólya-variance ratio
$10.61560$ lies between them. Thus the untwisted two-window positive-scale
negative does **not** apply to this twisted packet. The positive place weights
that fit these two windows miss a third oscillatory window by about $57\%$.
When one relative $b_{-15}/b_{-20}$ is also allowed but held fixed across
windows, a numerical determinant finds two positive three-window fits
(relative weights about $-0.26318$ and $0.11097$). Both miss three held-out
windows by roughly $3$–$10\%$. The 4,001- and 8,001-point grids agree at
the shown precision.

The six signed discriminants in receipt 110,
$D=-15,-20,-23,-35,-40,-43$, give an exact rank-six matrix of Kronecker
values on these 51 teeth. Its character Gram has diagonal entries from
$41$ to $50$ and off-diagonal entries from $-5$ to $10$: six independent
finite twist channels, not exact orthogonality. The two-discriminant fit
therefore does not test the complete signed family. The equally weighted
six-discriminant packet also straddles the two-window variance ratio
($9.50830$ and $10.87200$) but, after fitting positive place scales there,
misses the third oscillatory window by about $56\%$.

These are finite floating-point diagnostics, not a certified all-window
obstruction or a new RH close. They show that toothwise twists add genuine
degrees of freedom; they do not provide an all-level tower, a full-spectrum
packet, or the continuum moment hypotheses in Lean.
