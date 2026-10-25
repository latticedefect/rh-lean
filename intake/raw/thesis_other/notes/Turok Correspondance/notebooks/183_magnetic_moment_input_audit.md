# 183 — Magnetic-moment sources: provenance, roots and the tau prescription

Tom Blackburn's scientific construction. This audit checks the existing lepton g−2
equation; it does not replace the mass model or update experimental reference values.

## Sources read

- Chapter 7, §§7.4–7.5, including the chiral-count and degree-ladder readings.
- All 1,145 lines of `07_mass_spectrum/SPECTRUM_DERIVATION.md` as supplied by Tom before
  this edit, including its explicit g−2 caveat and distinct muon output/comparison columns.
- The magnetic-moment passages in the original and current Turok letters.
- Chapter 7 receipts 09 and 85, the experimental receipt `ch07_spectrum/06_lepton_g2_banach.sage`,
  the g−2 stages of spectrum engines 15 and 16, and correspondence receipt 160.

The spectrum derivation already states that the sub-leading g−2 digits are not forced by
the mass-sector constraint solve. Engine 15 inserts the arrays explicitly in its g−2
stage. This is different from claiming that the whole spectrum derivation lacks formulas:
the particle-specific mass RHS tables and their cross-connections are present.

## The equation and its inputs

With $P_p(u)=\det(I-uB_2(p))$, define

$$
\mathcal R_p(u)=-uP_p'(u)/P_p(u),\qquad
\mu=288\pi\alpha^{-1},\qquad
\delta_\ell=\sum_{k=0}^{7}c_{\ell,k}/240^{k+1}.
$$

Then the closure is $\mu u=144+\delta_\ell+\mathcal R_p(u)$, or

$$uP_p'(u)+[\mu u-(144+\delta_\ell)]P_p(u)=0.$$

This audit uses **exact rational digit sums**, integer characteristic polynomials, and
the historical input **$\alpha^{-1}=137.035999084$** throughout. There is no refitting.

| lepton | level | supplied digits | root |
|---|---:|---|---|
| electron | 197 | (-53,97,60,87,52,14,-45,94) | 0.00115965218128000000004243619290061… |
| muon | 263 | (134,-85,19,6,59,90,-70,9) | 0.00116592059000000000040081088330382… |
| tau | 349 | (0,0,0,0,0,0,0,0) | 0.00116143880366387375823580756703761… |

The existing spectrum table already compares the muon result ending in 0590 with the
stored value ending in 0610. Their difference is approximately $-2.0\times10^{-11}$.
The electron root differs from its stored decimal target by $4.24\times10^{-23}$;
this is computational proximity to a supplied reference decimal, not experimental
knowledge of the extra digits.

## What the leading digits do establish

The direct matrix checks give

$$-\operatorname{Tr}B_2(197)^2=-53,\qquad
\operatorname{Tr}B_2(167)^4-144=278-144=134.$$

The latter is also the pion's first mod-three RHS value in the spectrum derivation.
These are exact self- and cross-sector identities. The magnetic interpretation, the
selection of these expressions, and the remaining seven entries do not follow from the
identities alone. No archived vocabulary-density test is rerun or newly certified here.

## Why the tau source is zero in the proposal

The special-CM chiral counts are $(2,4,0)$ at the lepton levels $(197,263,349)$.
The imaginary quadratic fields $\mathbb Q(\sqrt{-H(p)})$ have discriminants
$(-68,-23,-116)$ and Kronecker symbols $(+1,+1,-1)$ at 167. The signs require the
**imaginary** fields: $(H(p)/167)$ instead gives $(-1,-1,+1)$. The initial test using
positive $H$ failed precisely because that is a different quadratic-field question;
the receipt now records both choices explicitly.

Among these three prescribed fields, only the tau field is inert at 167. Chapter 7
combines this with the zero chiral count and the degree-load identification
$30-16=14$ to motivate a vanishing additional source. The arithmetic distinctions are
checkable; a law mapping them to a magnetic source is still required to force $\delta_\tau=0$.
They are not new level-selection results or a proof of zero magnetic response.

Indeed $\mathcal R_{349}(a_\tau)=0.00360440584878\ldots>0$; the determinant contribution
survives. A zero source does not make the Schwinger starting value the root.

## Reverse-source control, not a claim about fitting history

For any target $a$ away from the determinant's poles,

$$\delta_{\rm required}(a)=\mu a-144-\mathcal R_p(a).$$

Successively rounding the base-240 expansion of this value gives:

| target | recovered eight entries | matching prefix of supplied array |
|---|---|---:|
| electron 0.00115965218128 | (-53,97,60,87,52,14,-45,36) | 7 |
| muon 0.00116592059 | (134,-85,19,6,59,90,-72,-58) | 6 |
| muon comparison 0.00116592061 | (134,-85,53,73,73,-104,72,-67) | 2 |

These controls do **not** exactly reproduce the supplied full arrays and do not tell us
how those arrays were historically chosen. They show concretely why root agreement
alone cannot distinguish a separately derived source from a source encoding a target.
The rounded expansions have the checked tail bound $1/(2\cdot240^8)$.

## Validation and limits

**46 checks pass.** The script uses 320- and 900-bit calculations, checks agreement to
$2^{-285}$, and verifies polynomial residuals and the degree $H(p)+1$ without rounding
the coefficients to binary64. The legacy spectrum engine instead promotes binary64
coefficients into an 800-bit ring; that operation does not certify 800-bit accuracy
for the original exact-input equation. The new receipt avoids that limitation.

For the fixed-point map $f(u)=(144+\delta+\mathcal R_p(u))/\mu$, the nonnegative
row-sum-three matrices give the conservative bound

$$|f'(u)|\le\frac{3H(p)}{\mu(1-3u)^2}\qquad(0\le u<1/3).$$

It follows from the convergent walk expansion and
$0\le\operatorname{Tr}B^k\le H(p)3^k$. On the tested interval
$[0.99a_S,1.01a_S]$, $a_S=\alpha/(2\pi)$, the bound is below 0.001; the computed map
endpoints lie strictly inside the interval. The nonnegative walk coefficients make
the map monotone, so these endpoint checks cover its range. Endpoint comparisons are
high-precision numerical checks, not interval-arithmetic or Lean certificates.

Finally, the three roots satisfy stationarity and positive second derivative for
$\mathcal A(u)=\log P_p(u)+\mu u-(144+\delta)\log u$. This is an exact auxiliary
potential for the closure, not a derived microscopic electromagnetic action.

**Still open:** the independent source-selection rule, the physical implication behind
the tau prescription, and an electromagnetic-vertex derivation of the closure.
The new finite arithmetic checks are candidates for a Lean port; none is claimed here.

Run the companion script with Sage's Python mode. Its JSON and text receipts are in
`_out/183_magnetic_moment_input_audit.json` and `.txt`.
