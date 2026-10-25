# The lepton Banach attractor and its chemical/Ricci response

The object tested is the existing lepton mass fixed point. Its self-consistency already selects a mass for a specified arithmetic level and specified framework inputs. This calculation expresses that selection in chemical-phase variables and tests its response to the adopted graph Ricci tangent.

## Original equation

Sources read in full: `07_mass_spectrum/sage/07_lepton_tower.sage`, `experiments/sage/ch07_spectrum/04_lepton_exponents_are_vacuum_components.sage`, and the cited original engine `../fresh_derivation/40_action_and_banach/18_lepton_mass_from_lagrangian_inline.sage`. Chapter 7 §7.5.5 distinguishes the mass equation from the algebraic g−2 equation.

For B=B₂(p), H=dim B, x=φⁿ=m/mₑ:

    F(n) = b + δ + c[Z_p(x) − H]
    Z_p(x) = Tr[x(xI − B)⁻¹]
    n* = F(n*)

Muon: p=263, b=144/13, c=3/13, digits [0,−1,−22,35,9,−85,−53,116]. Tau: p=349, b=305/18, c=33/46, digits [0,−21,−34,−49,89,−103,−116,86]. Each δ is the sum of digit k divided by 240^(k+1), k=0,…,7. The electron is the anchor, mₑ=0.51099895069 MeV. No measured muon or tau mass enters the new test.

A trial mass specifies a resolvent scale; the entire prime-level spectrum supplies a correction; the corrected mass is substituted back. This does not identify one Brandt eigenvalue as the lepton mass.

## Contraction and potential

Put P(u)=det(I−uB), u=φ⁻ⁿ. Exact differentiation gives:

    Z_p − H = −u ∂_u log P(u)
    V(n) = ½(n−b−δ)² − [c/log φ] log P(φ⁻ⁿ)
    V′(n) = n − F(n)
    F_n = −c(log φ)x Σ_a λ_a/(x−λ_a)²
    V″ = 1 − F_n

The original iteration is exactly the unit-step gradient update n → n−V′(n) in this coordinate. This potential is an antiderivative of the existing equation, not a derivation of a microscopic action or physical kinetic term.

Sage 10.7, 220-bit arithmetic:

| Quantity | Muon | Tau |
|---|---:|---:|
| n* | 11.07952565046654 | 16.94470160162334 |
| Mass, MeV | 105.658375500000 | 1776.860000000000 |
| F_n at root | −0.00144924308777 | −0.000302920890690 |
| V″ at root | 1.00144924308777 | 1.00030292089069 |
| Rigorous bound on abs(F_n) over b±0.01 | <0.001729 | <0.000367 |

Real interval arithmetic using exact algebraic eigenvalues certifies that each map takes b±0.01 strictly inside itself and is a contraction there. This establishes a unique attracting root on each stated interval. Both interval endpoints converge to that root; the first five potential changes from each endpoint are independently checked to be negative. Numerical potential curvature agrees with 1−F_n.

These are computation-grade results conditional on the original inputs. Root accuracy does not establish the provenance of supplied digits or a new physical selection of the level prime.

## Exact conversion to chemical factors

[Hartnoll–Yang §6.1](https://arxiv.org/html/2502.02661v2#S6.SS1) uses charged oscillator factors L=(1−2r cos θ+r²)⁻¹, with r=q⁻ᵝ, frequency log q, and imaginary chemical potential iθ/β. Their local factor is quadratic. The lepton mass resolvent uses a linear determinant. The exact connection requires a change of variable.

At Hecke place q=2, take the small positive solution:

    x = t⁻¹ + 2t
    t = 2/[x + √(x²−8)]
    u = t/(1+2t²)
    det(I−uB) = det(I−tB+2t²I)/(1+2t²)^H

For each cuspidal eigenvalue λ_a=2√2 cos θ_a, set r=√2t. Its quadratic factor is precisely 1−2r cos θ_a+r². This is a correspondence of local factors at fixed Hecke place 2 across the level's eigenforms; it is not identification of this finite product with Hartnoll's full Euler product for one state. Keep the Eisenstein eigenvalue 3 separately: its factor (1−t)(1−2t) is outside the real cuspidal phase parametrization.

With D_a=1−λ_a t+2t² and N_a=(λ_a t−4t²)/D_a, algebra gives:

    Z_p − H = [Σ_a N_a + 4Ht²/(1+2t²)] / [(1−2t²)/(1+2t²)]

For cuspidal modes N_a is the twisted oscillator number expectation; it need not be positive. This formula retains the normalization term and the Jacobian. The single-factor rational identity was checked exactly; the determinant and summed identities were independently checked at both roots to better than 10⁻⁵⁵.

The existing mass equation can therefore be expressed as self-consistency of a response depending on chemical phases. Particle-production dynamics is not required to express this closure.

## Ricci response of the attracting mass root

Hold b,c,δ,φ,mₑ fixed. For a matrix deformation T(ρ), put R=(xI−T)⁻¹. Implicit differentiation gives:

    dn*/dρ = c x Tr(R Tdot R)/(1−F_n)

For simple eigenvalues the numerator equals cx Σ_a λdot_a/(x−λ_a)²; the matrix formula does not require simplicity. In chemical-phase coordinates each cusp contribution is:

    ∂n*/∂θ_a = −2√2 c x sin θ_a / [(x−λ_a)²(1−F_n)]

At fixed β, μdot_a=i θdot_a/β. If the effective temperature also varies through the mass-dependent change of variable, include its derivative. Using phases directly avoids discarding that distinction.

The new test computes the initial normalized Ollivier Ricci tangent independently at levels 263 and 349. Costs are graph shortest-path distances, transport uses exact rational PPL optimization, loop curvature is zero, P=B/3, and:

    Tdot_ij = B_ij [Σ_k P_ik κ_ik − κ_ij]

Every row sum of Tdot is zero, preserving the constant eigenmode at 3.

| Per unit adopted flow parameter ρ | Muon | Tau |
|---|---:|---:|
| dn*/dρ | −0.00001715458846558 | −0.00004583310571165 |
| d log m/dρ | −0.000008254990823669 | −0.00002205543244765 |

Re-solving the full fixed point at B±h Tdot, h=10⁻³ and 10⁻⁴, independently checks the derivative. At the smaller step, absolute errors in dn*/dρ are 5.75×10⁻¹⁷ and 4.12×10⁻²⁰. These are local sensitivities, not integrated Ricci trajectories or physical mass-running rates. Applying the graph flow at the particle levels is the declared extension being tested.

## Physical interpretation and limits

The Banach closure supplies stable mass selection within the mathematical model. Chemical phases specify the spectral response in that closure. Ricci deformation changes the phases and moves the attracting mass root according to the susceptibility above. The graph Ricci update and scalar Banach update act on different variables.

The remaining microscopic question is specific: does the black-hole-cell action induce this closure and couple its scalar relaxation to geometric evolution? Constructing an antiderivative establishes consistency of the fixed-point model, not that action derivation. It also does not replace the framework's separate arithmetic level-selection construction.

Receipt: `experiments/sage/lepton_banach_chemical_ricci.sage`; output: `experiments/sage/_out/lepton_banach_chemical_ricci.json`. All 119 assertions pass, covering identities, interval contraction, transport feasibility, response checks and potential descent. An independent Sol agent checked the source distinction and the determinant, potential and implicit-derivative identities.

## Addendum 2026-09-06 (the chapter checks)

- **The Ricci tangent used above is the row-normalised (Ward-preserving) variant, not the first step of Chapter 4 §4.6.7's flow** (receipts `04_substrate/sage/61`, `11_qm_brandt_arithmetic/sage/165`, independently). Same exact curvatures; the flow normalises globally on the total edge weight, so its tangent is $\dot W_{ij} = B_{ij}(\bar\kappa_w - \kappa_{ij})$ with non-zero row sums, and $V - \dot W = \operatorname{diag}(\text{local}_i - \bar\kappa_w)\,B$ exactly. The flow's own tangent gives $d\log m/d\rho = -2.90\times10^{-4}$ (muon) and $-9.22\times10^{-5}$ (tau), $35.16\times$ and $4.18\times$ the numbers above. Which normalisation the physics selects is the audit's item 6.
- **The same equation at the vacuum level is Chapter 6's $\alpha$ equation and Chapter 10's saddle** ($c = 1$, $b = 137$, $x = \beta$; receipts `06_alpha/sage/14`, `10_sm_lagrangian/sage/11`), with the fermionic sign and coefficient $1$ already present in Chapter 10's effective action; the kernel is a Wilson fermion on the isogeny graph with hopping $\kappa = u = m_e/m$ and critical hopping $1/3$ (receipt `10_sm_lagrangian/sage/12`).
- **The Grassmann determinant is Chapter 11's path-integral determinant at $t = 2^{-s}$**, $\det(I - uB)|_{u = t/(1+2t^2)} = \det(I - tB + 2t^2I)/(1+2t^2)^H$, exact in $\mathbb{Q}(t)$ at 167, 263, 349 (receipt `11_qm_brandt_arithmetic/sage/163`).
- **The roots $n^*$ reproduce at 400 bits** from the chapter's own $b$, $c$, digits (receipt `07_mass_spectrum/sage/89`), and the Krein sign of each mode is the sign of its occupation $N_a$ at both roots (receipt 162).
- **Wording:** $s$ is not a temperature in this framework (the cell is extremal); it is the depth in bits, $-\log u = n\log\varphi$ the cost per flip.

