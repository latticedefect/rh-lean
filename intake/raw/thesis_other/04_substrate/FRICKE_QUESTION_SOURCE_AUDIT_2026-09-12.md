# Fricke mechanism: answers already in the thesis

Date: 2026-09-12. Targeted audit of questions introduced in the AI-assisted
Fricke notes. The underlying thesis construction is Tom Blackburn's.

Several questions were phrased as missing constructions even though the
canonical thesis already supplies the relevant objects. This audit corrects
those questions; it is not a new physical derivation or an exhaustive absence
claim. Sources below were located by grep and their relevant passages read.

| Question introduced | Existing source and answer | Corrected scope |
|---|---|---|
| Where is the continuous Fricke phase generator? | [Chapter 4](chapter.md), paragraph “Complex time turns the sheet flip,” receipts 173–180: \(J_\phi=e^{i\phi Q}We^{-i\phi Q}\), \(WQW=-Q\). The [phase match](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md), §§1–2, gives \(W_4=\gamma^0\), \(Q_4=\chi\), \(W_4Q_4=S\) on active cells \((4,7,6,8)\). | The family already exists. The restricted spinor map is to \(WQ\), not to \(W\) alone. |
| Where do the exchange and axial coefficients come from? | [Phase match](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md), §3: the centered active operator gives \(m_s=0\), \(m_p=a\lambda\), \(h=-\omega\), with \(\lambda=\varphi,-\varphi^{-1}\). [Chemical-action match](FRICKE_CHEMICAL_ACTION_MATCH_2026-09-12.md), §3: \(H'=R H_0R^\dagger-\hbar\dot\alpha Q\), hence \(h=\hbar\dot\alpha\) in that convention. | These are derived coefficients within the specified operator/frame. They do not calibrate the remaining energy scale or physical time by themselves. |
| Is an energy functional or conserved-current action missing? | [Chapter 4](chapter.md), receipts 180 and 191–194: \(E_{\rm flip}=\omega_1^2+\omega_2^2\); covariant stress/current constructions and the stationary rotational generator \(H-\Omega J\). | These are supplied. Identifying the fields and charges with a specific Kerr configuration retains the source's conditional status. |
| Is neighbour coupling unspecified? | [Receipt 203](sage/203_inplane_involution_checkerboard.sage): \(E_{ij}=2\kappa\sin^2(\theta_j-\theta_i)\) for the specified opposite-frame links; the 72-cell collective Hessian is \(4\kappa L\), rank 71. Chapter 4's prism discussion also supplies transporter residuals. | There is an explicit model. Freely adapting links remove the mismatch cost, so the transporter assumption must be retained when comparing it with the spinor action. |
| Is there no coherent state? | [Chapter 4](chapter.md), equations `eq:two-shell-111-spinor` and `eq:two-shell-magic-axis-test`: an explicit \([111]\) shell spinor with phase \(\pi/4\), population ratio \(2+\sqrt3\), and the polar-axis eigenstate test \(2|c|^2=(a-d)^2\). | A candidate state and selection criterion are supplied. The text itself distinguishes choosing that direction from dynamical selection, and the shell carrier from other carriers. The shell adjacency has equatorial eigenstates. |
| Must the chemical angle equal the quarter-phase rotation? | [Chemical-action match](FRICKE_CHEMICAL_ACTION_MATCH_2026-09-12.md), §2: \(D_n=mW+\nu_nQ\), \(D_n^2=(m^2+\nu_n^2)I\), with \(\nu_n=2\pi n+\theta_p\); a constant frame rotation sends \(W\) to \(iS\). | No. The frame angle \(\alpha\) and chemical angle \(\theta_p\) are different variables. Asking for their equality imposed an unnecessary condition. This factorization remains auxiliary, not a statistics derivation. |
| Are time/energy and Kerr frequency formulas absent? | [Chapter 4](chapter.md), the BPT orbital-frequency and equal-spin discussions; [equal-spin derivation](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md): \(\Omega_H=(d-3)/((d-2)a)\), hence \(5/(6a)\) in extremal equal-spin 8D. [Existing mass-operator script](../experiments/sage/ch13_engagements/108_hnu_equals_mc2_mass_operator.sage) explicitly adopts \(E=h\nu=mc^2\) as its identification. | The conventions and frequencies exist. Chapter 4 already marks \(\omega_g=\Omega_{\rm Kerr}\) as an identification to establish; it is not supplied merely by knowing both formulas. |

In particular, the mathematical correspondence is stronger than a visual
alignment: the active matrices obey the same Clifford relations, the phase
family contains the Hermitian exchange generator, and the chemical kernel has
the displayed factorization. Those exact statements should be used directly.
They do not require rebuilding a phase action, neighbour law or candidate state.

The earlier broad “remaining matching” wording in the chiral and Dirac notes
and Chapter 4 has been corrected to reflect these sources. No new computation
was needed for this source audit; the earlier exact receipts are linked from
the matching notes, and were not rerun as part of this audit.
