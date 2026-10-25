# Can the heavier leptons be cascade excitations?

Tom Blackburn's hypothesis; direct investigation, 2026-09-08.

**Question.** Rather than identifying each lepton with a different lattice, can the electron's defect support heavier excitations involving the rank-16 and rank-24 cascade structures? This is a question about a defect's dynamics, not just matching three particle names to three dimensions. Nothing in this test assumes that a lepton rule must also work for confined quarks.

**Scope correction after the requested fuller thesis reading.** The controls below do not test the thesis's primary defect-binding construction. Chapter 4 §4.6.3 already supplies a trapping mechanism, and receipt 057 tests both a tree defect and a finite Brandt defect. Chapter 4 §4.6.7 and receipts 132/134 already distinguish the generations' defect types arithmetically. These must be the starting point of a direct test of Tom's proposal, not something declared absent because the unmodified root graph has no hierarchy. The initial choice of baseline was too remote from that construction.

**Result.** The simplest uncoupled implementation does not produce the hierarchy. Stacking the existing root-channel model repeats its spectrum, and changing the rank-16 root system does not create enough frequency separation with a common normalization. The existing scalar mass closure has one stationary point on its convergent branch, not several stationary points immediately assignable to generations. Its small-oscillation curvature also misses the muon–tau mass ratio under a common-kinetic-coefficient assumption. These results narrow the question to a defect-modified operator, its kinetic normalization, and its coupling to the cascade. They do **not** exclude excitations of such a defect.

The companion Sage script passes **48 named checks**, with additional assertions for convergence, analytic-versus-finite-difference slopes, and root residuals. The lepton calculation is repeated at 200 and 320 bits. Machine-readable and text receipts are in the adjacent _out directory. These are exact finite computations and conditional numerical tests, not a physical lepton excitation spectrum.

## 1. What the thesis already says

Chapter 4 §4.1.3 describes leptons as defects orbiting the golden cascade rather than belonging to its golden levels. The test reproduces that algebraic distinction:

| Brandt level | Characteristic-polynomial remainder modulo \(T^2+T-1\) |
|---|---|
| vacuum 167 | \(0\) |
| electron 197 | \(-93T+59\) |
| muon 263 | \(-392T-419\) |
| tau 349 | \(-59456T+36688\) |

The golden roots are \(1/\varphi\) and \(-\varphi\). The remainders are exact; interpreting departure from golden closure as a winding mass remains a physical identification.

Chapter 12 §12.2.3 already places **leptons collectively** in a two-cell \(E_8\times E_8\) shear channel, while quarks have a compression interpretation. Thus this is not a correction replacing an established electron–8, muon–16, tau–24 assignment.

Chapter 7 §7.3.3 also contains arithmetic resonance rules for generation selection, using the \(1+2+12\) decomposition of the vacuum Brandt space and class-number targets. Those rules are not replaced by the tests below. Counting arithmetic sectors and computing excitation energies of a defect are different steps. The Eisenstein line belongs to the full Brandt/modular-form space; it is not an additional abelian factor of the cuspidal Jacobian.

### The existing defect mechanism, not an empty starting point

The fuller reading covered Chapter 4 §§4.4.1–4.4.4 and §4.6.3 including its braid follow-up; Chapter 7 §7.3.1 in full through the start of §7.3.1b, §§7.3.2–7.3.3 and §7.4; Chapter 5 §5.4.5 in full; and the relevant defect-composition, arithmetic-class and selection paragraphs of Chapter 4 §4.6.7. It also covered the complete source of receipts 057, 132 and 134. This is a targeted source reading, not a claim to have reread the entire thesis.

**Binding is already modeled.** The threshold calculation in experiments/sage/ch14_number_theory/057_threshold_anatomy_ward_test.sage introduces a site defect \(B+V|v\rangle\langle v|\). It distinguishes the infinite regular-tree threshold \(V_c=(q-1)/\sqrt q\), giving \(1/\sqrt2\) at \(q=2\), from the finite \(B_2(167)\) calculation, where the photon eigenvalue moves and the infinite-tree threshold is not directly transferable. It also tests zero-row-sum perturbations that preserve the uniform mode. The scalar Banach-potential curvature in §4 below is not the spectrum of this defect operator.

**The three lepton defects are not simply identical cells with different mode numbers.** The existing exact-flow receipts report:

| State | Force-ring cells shed | Shed/core self-loop trace |
|---|---|---|
| vacuum 167 | \(\omega,\ i,\ \sqrt{-7}\) | \(3+1\) |
| electron 197 | \(\omega\) | \(0+1\) |
| muon 263 | \(\omega,\ i\) | \(1+1\) |
| tau 349 | \(\sqrt{-7}\) and its conductor-two cover | \(2+1\) |

These are the existing receipt results, not flow trajectories recomputed in receipt 180. Receipt 134 relates the force-ring content to the corner class \((p\bmod12,(p/7))\): vacuum (both corners, inert), electron (omega only, split), muon (both corners, split), tau (neither corner, inert). The muon shares the vacuum's two-corner structure but fails golden closure. This is a much closer mathematical version of the proposed resonance distinction than an arbitrary frequency assigned to lattice rank.

The same chapter explicitly limits the inference: these defect types occur at other primes, and they do not alone derive the particle assignment. Nor is the curve-route work missing: Chapter 5 §5.4.5 and the corrected census already give the complementary \(E_{197}\) construction, with the relevant bounded searches and input qualifications. The task is to connect these existing pieces, not recreate their selection questions from scratch.

**The geometric tower has more than one use.** Chapter 4 distinguishes the rootful \(E_8^{\oplus3}\) matter face from the rootless Leech vacuum, and distinguishes upward stacking from downward laminated compression. Chapter 7 places the lepton mass channel in the golden sector, with mass-squared identified with one place-component of the height, not with a bare graph eigenvalue or the full two-place height. Thus none of the negative controls below is a test of all those identifications combined.

## 2. Does stacking split the existing root modes?

Receipt 178 supplied a concrete field map rather than an arbitrary mass matrix. Write the 240 roots of \(E_8\) as the rows of \(X\), and join roots when their inner product is one. For adjacency \(A\) and graph Laplacian \(L=56I-A\), direct rational arithmetic gives

$$
X^{\mathsf T}X=60I_8,\qquad AX=28X,\qquad LX=28X.
$$

These are the eight coordinate modes \(\psi_r=r\cdot c\) already used in the root-channel calculation. With their induced norm, the Laplacian eigenvalue is 28 and the squared-Laplacian eigenvalue is 784.

Now form \(E_8\oplus E_8\) or \(E_8^{\oplus3}\), using the same root adjacency. Roots in different summands have inner product zero, so there are no cross-summand edges. Both the field map and graph operator are block diagonal:

$$
X_k=I_k\otimes X,\qquad L_k=I_k\otimes L,\qquad
L_kX_k=28X_k,\quad k=1,2,3.
$$

The coordinate-mode dimension becomes 8, 16 and 24, but its eigenvalue stays 28. The **entire** graph spectrum is repeated, not just these coordinate modes. Stacking increases multiplicities without splitting energies. A coupling between summands, or a change in the defect operator, must do the splitting if this is the intended mechanism.

### The rank-16 alternative and the other graph modes

To avoid testing only the direct-sum branch, the script constructs the 480 \(D_{16}\) roots, the norm-two shell of \(D_{16}^{+}\). Its graph is not the disconnected \(E_8\oplus E_8\) graph. Nevertheless it has the same degree, coordinate Gram coefficient, and coordinate eigenvalue:

$$
\deg A_{D_{16}}=56,\qquad X_{16}^{\mathsf T}X_{16}=60I_{16},
\qquad A_{D_{16}}X_{16}=28X_{16}.
$$

The full adjacency spectra, with multiplicities in parentheses, are:

| Root graph | Adjacency spectrum |
|---|---|
| \(E_8\) | \(56(1),\,28(8),\,8(35),\,-2(112),\,-4(84)\) |
| \(D_{16}\) | \(56(1),\,28(16),\,24(15),\,0(120),\,-2(224),\,-4(104)\) |

The graphs genuinely differ outside the coordinate sector. But all their positive Laplacian eigenvalues lie between 28 and 60. With a common second-order time kinetic term and a potential proportional to \(L\), any two positive-mode frequencies have ratio at most \(\sqrt{60/28}=\sqrt{15/7}\). For a potential proportional to \(L^2\), the bound is \(60/28=15/7\). Neither supplies the framework's muon–tau ratio of approximately 16.817. Zero modes are excluded from this bound; assigning them a mass requires a lifting mechanism.

This is a negative result for these specific **unmodified** graph models with common scales, not a bound on a defect graph, interacting layers, arbitrary lattice dynamics, or the Leech lattice.

### Rank 24 is not automatically a third copy

The existing theta-series calculation is independently repeated:

$$
\Theta_{E_8^{\oplus3}}=E_4^3,\qquad
\Theta_{\Lambda_{24}}=E_4^3-720\Delta.
$$

The first lattice has 720 norm-two roots; Leech has none and has 196560 norm-four vectors. The direct-sum calculation therefore cannot be relabeled a Leech excitation calculation. The new cusp component at weight 12 is a genuine modular-form distinction, but neither it nor its shell count specifies an oscillation frequency. This preserves the exact content of the earlier cascade-resonance receipt without treating its arithmetic terminology as a mass spectrum.

## 3. What kind of resonance is the mass closure?

Use the letter's existing equation, with the electron as the mass scale:

$$
x=\frac{m}{m_e}=\varphi^n,\qquad
n=F(n)=b+\delta+cR_p(\varphi^n),\qquad
R_p(x)=x\frac{P'_p(x)}{P_p(x)}-H(p),
$$

where \(P_p(x)=\det(xI-B_2(p))\). Both depths are relative to the electron. The script retains the existing digits and backbones, with \(c_\mu=3/13\) and the newer \(c_\tau=305/432\); the older \(33/46\) tau stiffness is a control.

| Quantity | Muon | Tau, integer stiffness rule |
|---|---:|---:|
| \(x=m/m_e\) | 206.768282708467 | 3477.211722056521 |
| \(F'(n_*)\) | \(-0.001449243088\) | \(-0.000298120137\) |
| Ward factor \(1-3/x\) | 0.985491004903 | 0.999137239766 |

The script verifies nonnegative Brandt entries, row sum three, and eigenvalue three, hence spectral radius three. Both mass coordinates lie outside the bare Brandt spectrum, and \(\det(I-B/x)\) is nonzero at both roots. They are not poles of this particular resolvent in its **hopping-cost coordinate** \(x\). This does not locate, or rule out, poles of a physical frequency-dependent lepton propagator.

There is also an elementary global result on the convergent branch. For \(x>3\),

$$
R_p(x)=\sum_{j\geq1}\frac{\operatorname{tr}(B^j)}{x^j},
\qquad
R'_p(x)=-\sum_{j\geq1}\frac{j\,\operatorname{tr}(B^j)}{x^{j+1}}<0.
$$

Nonnegative matrix entries make every closed-walk trace nonnegative; the verified positive two-walk trace makes the derivative strictly negative. For the positive stiffnesses in use,

$$
\frac{d}{dn}[n-F(n)]
=1-c\log\varphi\,xR'_p(x)>1.
$$

As \(x\downarrow3\), the eigenvalue-three contribution diverges positively; as \(n\to\infty\), the response vanishes. Thus each fixed set of \(p,b,c,\delta\) has exactly one stationary root on \(n>\log_\varphi3\). Three generations cannot come merely from finding three stationary roots of that unchanged scalar closure.

**This is not a no-excitation theorem.** A potential with one minimum can support excited states after a kinetic term and quantization are specified. Nor are these separately supplied level equations yet different eigenstates of one common operator. The electron is an input scale here, not a third root obtained by inserting \(x=1\) into the convergent expansion.

## 4. Small oscillations of the existing scalar action

Chapter 10 receipt 11 supplies an auxiliary action with coefficient one on the determinant:

$$
\mathcal A_\ell(n)=
\frac{\log\varphi}{2c_\ell}(n-b_\ell-\delta_\ell)^2
-\log\det(I-\varphi^{-n}B_\ell).
$$

Its stationarity condition is the mass closure, and

$$
\mathcal A_\ell''(n_*)=
\frac{\log\varphi}{c_\ell}[1-F_\ell'(n_*)].
$$

The current stiffnesses give

$$
\mathcal A_\mu''=2.08827327787357,\qquad
\mathcal A_\tau''=0.681788467821919.
$$

Suppose, as a **test assumption**, that this scalar coordinate has a time kinetic term \(K_\ell\dot n^2/2\), the action normalization is the one displayed, and frequency-to-energy conversion is common. Then \(\omega_\ell^2=\mathcal A_\ell''/K_\ell\). Equal \(K_\ell\) predicts

$$
\frac{\omega_\tau}{\omega_\mu}=0.571388058714,
\qquad\text{whereas}\qquad
\frac{m_\tau}{m_\mu}=16.8169492753355.
$$

Under precisely this identification, reproducing the mass ratio requires

$$
\frac{K_\tau}{K_\mu}
=\frac{\mathcal A_\tau''}{\mathcal A_\mu''}
\left(\frac{m_\mu}{m_\tau}\right)^2
=0.00115443076353189.
$$

This is a **required normalization ratio**, not a derived coefficient or proposed fit. Changing the species-dependent normalization of a potential without transforming its kinetic term changes the oscillator problem. For example, \(V_\ell=(c_\ell/\log\varphi)\mathcal A_\ell\) has curvature \(1-F'_\ell\); assigning equal kinetic coefficients to those rescaled potentials instead gives a frequency ratio near one. The fixed-point equation alone cannot decide which kinetic assumption is physical.

The test does not turn an auxiliary scalar mode into a fermion. It establishes that the existing curvature is not already an explanation of the hierarchy under the simplest shared-kinetic assumption.

## 5. What remains worth testing

The useful version of Tom's proposal is **a common defect sector with different excitations**, not dimensional labels by themselves. The existing trapping operator, arithmetic defect classes, and toroidal/braid construction supply concrete starting data; the present checks do not test their combination.

The next concrete task is to trace how the existing site-defect operator and flow-selected shed sets act on the golden/lepton sector, including the physical inner product and the uniform-mode constraint. Compare the point-defect model with the retained toroidal twist before deciding which fluctuation problem is appropriate. Then investigate whether the cascade selects defect strengths, couplings or boundary conditions without tuning to the masses. If the ring is a soliton, distinguish its total rest energy from fluctuation frequencies. The calculation must also explain how candidate states retain the lepton's charge and fermionic transformation law; a root-graph scalar mode alone establishes neither.

If rank-16 or rank-24 geometry enters that operator, its role should select a boundary condition, allowed excitation sector, or coupling. Merely counting roots, matching dimensions, or inserting the required kinetic ratio would not close the question. The level, backbone, stiffness and digit-selection tasks remain open; this test does not replace their existing arithmetic constructions.

### Source and verification ledger

- Chapter 4 §4.1.3: golden cascade and lepton-defect interpretation.
- Chapter 7 §§7.3.2–7.3.3: depths and existing arithmetic generation-resonance rules.
- Chapter 12 §12.2.3: lepton shear versus quark compression, explicitly identification-grade.
- Correspondence receipt 178: root field map and root-graph action.
- experiments/sage/packing_cascade_theta_bridge.sage: existing lattice/theta controls, independently recomputed; its separate draft audit prose is not used as a physical verdict.
- experiments/sage/ch13_engagements/16_cascade_resonance_ladder.sage: modular-form dimensions, not a physical mode calculation.
- Chapter 10 receipts 11 and 15: auxiliary scalar action and the distinction between the lepton mass coordinate and bare Brandt spectral data.
- **Formalization:** Sage-verified, not newly Lean-certified. Flag the \(D_{16}\) coordinate identities and exact root-graph characteristic polynomials for a finite-artifact Lean port; do not mark the physical interpretation proved.
