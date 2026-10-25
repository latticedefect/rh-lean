# Other primes in the existing lepton construction

Tom Blackburn's thesis construction; direct extension of its existing prime census, 2026-09-08.

## Result

The existing mass construction was retained, not replaced by a defect-oscillator model. Chapter 7 receipt 94 already scanned 74 primes from 11 through 397. This calculation adds **all 90 primes from 401 through 997**, and independently recomputes the controls 263, 311 and 349.

- **Muon:** the combined census still admits only **263** within the reference mass uncertainty.
- **Tau:** with integer stiffness factor, the combined census admits **10 levels**, not just the two below 400.
- **The existing curve condition still distinguishes the assigned levels:** the prescribed muon point count 238 occurs only at 263, and the prescribed tau point count 370 only at 349. The complete Hasse-allowed prime windows were checked, so these two point-count statements are exhaustive over good-reduction primes for the fixed curve and targets, not limited to primes below 1000.

The script passes **189 named checks**, with additional fixed-point convergence and residual assertions. Exact Brandt characteristic polynomials and 220-bit arithmetic are used. Eigenvalue multiplicities are automatically retained by the logarithmic derivative.

## What was held fixed

The tested equation is the thesis's existing closure,

$$
n=b+\delta+c(p)\left[x\frac{P_p'(x)}{P_p(x)}-H(p)\right],
\qquad x=\varphi^n,\qquad m=m_ex,
$$

with

$$
c(p)=\frac{H(p)-17}{2}\frac{b}{144}.
$$

Both the unrestricted factor \(k=(H-17)/2\) and the subset with integer \(k\) are reported.

| Input | Muon | Tau |
|---|---|---|
| Backbone \(b\) | \(144/13\) | \(305/18\) |
| Digits | \(0,-1,-22,35,9,-85,-53,116\) | \(0,-21,-34,-49,89,-103,-116,86\) |
| Reference mass, MeV | \(105.6583755\) | \(1776.86\) |
| Reference uncertainty, MeV | \(0.0000023\) | \(0.12\) |

The electron anchor remains \(m_e=0.51099895000\) MeV. These are the **fixed historical reference values of receipt 94**, not a new experimental-data update. No backbone, digit, uncertainty, or stiffness rule was retuned. The tau stiffness at 349 is the integer-rule value \(305/432\), not the older calibrated \(33/46\).

## Mass-only census

Combining the earlier 74-prime receipt with the 90 new primes gives:

| Test | Admissible primes |
|---|---|
| Muon, factor unrestricted | 263 |
| Muon, integer factor | 263 |
| Tau, factor unrestricted | 311, 349, 409, 431, 433, 463, 541, 547, 557, 571, 613, 653, 659, 683, 701, 709 |
| Tau, integer factor | 311, 349, 431, 463, 541, 557, 613, 653, 701, 709 |

The statement in the earlier receipt that the tau admits two levels remains correct **below 400**; it is not global mass-only uniqueness. The wider scan adds eight integer-factor alternatives.

The control masses are reproduced:

$$
m_\mu(263)=105.6583753573298849\ldots\ \mathrm{MeV},
$$

$$
m_\tau(349)=1776.8515388985740330\ldots\ \mathrm{MeV},
\qquad
m_\tau(311)=1776.9086916968653318\ldots\ \mathrm{MeV}.
$$

These alternatives deliberately relax other parts of the thesis's level-selection construction. They are not proposed additional leptons, and they do not satisfy all the existing arithmetic conditions merely by passing this one mass comparison.

## Exhaustive check of the existing curve targets

Chapter 5's curve is

$$
E_{197}:\quad y^2+y=x^3-5x+4.
$$

For a fixed target count \(N=\#E(\mathbb F_p)\), the Hasse bound implies

$$
|p+1-N|\le2\sqrt p
\quad\Longleftrightarrow\quad
(\sqrt N-1)^2\le p\le(\sqrt N+1)^2.
$$

Thus each target has a finite, explicitly bounded set of possible primes. The script enumerates every prime in that window, checks the equivalent exact inequality \((p+1-N)^2\le4p\), excludes bad reduction, and computes the curve cardinality directly.

| Existing prescribed target | All matching good-reduction primes |
|---|---|
| \(156=12\cdot13\), vacuum | 167 |
| \(238\), muon | 263 |
| \(370\), tau | 349 |

Consequently, imposing the existing curve target in addition to the mass comparison retains precisely **263 for the muon and 349 for the tau**. This is why extending the mass-only census does not displace the thesis's assigned tau level.

The qualification is important: this establishes uniqueness **given this curve and these target counts**. It does not establish that the target counts follow from a microscopic action, that the curve is globally unique among all rational elliptic curves, or that the mass and curve conditions are statistically independent. The thesis's existing curve-selection discussion retains its own stated census bounds.

## Source and status

Sources read directly: Chapter 7's integer-stiffness and family-test passages, receipts 92–94 and the current receipt-94 outputs; Chapter 5's curve route and its existing source; the corrected correspondence census record. The 74 earlier mass results are reused, not silently claimed as newly recomputed; the three discriminating control primes are rerun.

The companion Sage script writes a per-prime JSONL log, a full JSON receipt, and text output under _out. This is a conditional discrimination test of the existing construction. The 8D/16D/24D defect picture remains background here, not a competing replacement mass model.

**Formalization:** exact cardinalities and rational inputs are Sage-verified. The finite Hasse-window witness sets can be ported to Lean; no new Lean certification is claimed.
