J="rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH)"
P="rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH)"
L="riemannHypothesis_of_li_subexp_lower (a subexponential lower bound on the Li coefficients implies RH)"
Z="riemann_hypothesis_of_zeta_ne_zero (no zero of ζ with real part above 1/2 implies RH)"
N="rh_of_natural (a natural Hodge realisation implies RH)"
D="rh_iff_e8Lines (RH is equivalent to E8Lines)"
d2=" — "
def j(s): return J+d2+s
def p(s): return P+d2+s
def l(s): return L+d2+s
def z(s): return Z+d2+s
def n(s): return N+d2+s
def dl(s): return D+d2+s
LC="in the degree-2 log-concavity argument"
rows=[
j("the implication from hyperbolic Jensen polynomials of shift 0 to RH"),
j("the moment inequality from log-concavity of f(√s), by integration by parts and symmetrisation, for the degree-2 Jensen polynomials"),
j("the derivative of Φ and Φ' < 0 for u ≥ 1/100, supplying the Turán hypotheses for the degree-2 Jensen polynomials"),
j("degree-2 Jensen hyperbolicity from log-concavity of Φ(√s)"),
j("Horner-list polynomial calculus for the certified log-concavity of Φ, "+LC),
j("a simplification lemma of the Horner-list polynomial calculus, "+LC),
j("termwise differentiation of π n² e^{5u/2} p(π n² e^{2u}) e^{-π n² e^{2u}}, "+LC),
j("Φ^(k) as a series, and vanishing of Φ'(0), Φ'''(0), Φ^(5)(0) by parity, "+LC),
j("an explicit geometric tail bound for the Φ^(k) series, "+LC),
j("monotonicity of q = -Φ'/(tΦ) once D = tΦΦ''-tΦ'²-ΦΦ' ≤ 0, "+LC),
j("domination by the n=1 term, reducing to a polynomial inequality in y = πe^{2t} with all positive coefficients, "+LC),
j("a nonnegative derivative on a convex set gives monotonicity (generic calculus step), "+LC),
j("a nonpositive derivative on a convex set gives antitonicity (generic calculus step), "+LC),
j("D ≤ 0 from evenness and a monotone chain with α increasing and β decreasing, "+LC),
j("interval enclosures of Φ^(k) at grid points by exact arithmetic, "+LC),
j("numeric bounds for Φ^(k) at grid points, giving Φ^(6) ≤ 0 on [0,4/25], "+LC),
j("Φ > 0 and Φ' < 0 for t ≥ 1/100 give monotonicity of -Φ'/(tΦ), i.e. log-concavity of Φ(√s), for the degree-2 Jensen polynomials"),
j("log Φ(√s) is concave, for the degree-2 Jensen polynomials"),
j("the Turán inequalities (2n+1) b_n b_{n+2} ≤ (2n+3) b_{n+1}² for the Jensen coefficients"),
j("hyperbolicity of every degree-2 Jensen polynomial of Ξ, equivalent to the Turán inequalities; the degree-2 case of the door's hypothesis"),
j("a real cubic with nonnegative discriminant has only real roots, the algebra for the degree-3 Jensen polynomials"),
j("the degree-3 Jensen polynomial and its cubic-discriminant criterion for hyperbolicity"),
j("hyperbolicity of the degree-3 Jensen polynomials from the discriminant inequality on γ"),
j("Φ' < 0 on (0, 1/100), one range of the degree-2 Jensen argument"),
j("Φ' < 0 on (0, ∞), gluing the two ranges, for the degree-2 Jensen polynomials"),
dl("the Jensen route restated at the E8 lines: hyperbolicity of every Jensen polynomial of shift 0 implies E8Lines"),
dl("hyperbolicity of every Jensen polynomial of shift 0 implies D4Lines, which is equivalent to RH by rh_iff_d4Lines"),
dl("Hardy's theorem: zeros 1/2+it of ζ with t > T and t > 0 for every T"),
dl("an elementary fact (a number with nonzero imaginary part is not 2) used in wiring Jensen hyperbolicity and Hardy's theorem into the dimension-collapse line statements"),
dl("Hardy's theorem on the E8 Mellin lines: the Mellin transform of P8reg vanishes at 1+2it and 7+2it for arbitrarily large t"),
dl("Hardy's theorem on the D4 Mellin lines"),
dl("Hardy's theorem on the D2 Mellin lines"),
p("the normalisation identity Φ_thesis(2v) = Φ_classical(v) between the thesis kernel and the classical de Bruijn–Newman kernel"),
p("the normalisation identity H t z = 2·H_classical(4t, 2z) between the thesis flow and the classical de Bruijn–Newman flow"),
p("RealRooted t is equivalent to the classical HasOnlyRealZeros (4t)"),
p("real-rootedness of H t forces t ≥ 0, from the nonnegativity of the de Bruijn–Newman constant Λ"),
p("the relation Λ_T = Λ_classical/4 between the thesis and classical de Bruijn–Newman constants"),
p("Λ_T ≥ 0, from the nonnegativity of the de Bruijn–Newman constant Λ"),
p("the bridge from the thesis normalisation of H to the classical de Bruijn–Newman H"),
p("the strip condition StripAt, the named statements DeBruijnStrip and DeBruijnContraction, and monotonicity of real-rootedness along the flow"),
p("Newman monotonicity: RealRooted t₀ implies RealRooted t for t ≥ t₀, given DeBruijnStrip"),
p("RealRooted on the ray (Λ_T, ∞), given DeBruijnStrip"),
p("the zeros of H 0 are the nontrivial zeros 1/2+iz of ζ"),
p("a zero-free region Re s > θ puts the nontrivial zeros within θ-½ of the critical line"),
p("a zero-free region Re s > θ gives StripAt 0 (θ-½)"),
p("a zero-free region Re s > θ gives RealRooted t for t ≥ (θ-½)²/2"),
p("gluing a zero-free half-plane to the strip condition and then to real-rootedness, given DeBruijnStrip"),
p("Λ_T ≤ 1/8, given DeBruijnStrip"),
p("strip contraction along the flow from a zero-free half-plane"),
p("bootstrap of the strip radius along the flow"),
p("the equivalence of RealRooted 0 with RH, the case t = 0 of the flow"),
p("RH from real-rootedness at some time together with Λ_T ≤ 0"),
p("RH implies Λ_T = 0, using the nonnegativity of Λ"),
p("a zero-free region Re s > θ gives 0 ≤ Λ_T ≤ (θ-½)²/2, the bound is 0 exactly when θ = ½, and Λ_T ≤ 0 implies RH"),
p("the endpoint of the flow chain: RealRooted 0 is equivalent to RH, and Λ_T ≤ 0 implies RH"),
p("polynomial case of the strip argument: a cosine step shrinks the imaginary strip"),
p("one cosine step moves the imaginary strip: no zeros with Im² > b²-a²"),
p("polynomial case of de Bruijn: a real polynomial with roots in |Im| ≤ b has, after N cosine steps, roots with Im² ≤ max(b²-N a², 0)"),
p("the cosine operator on the Fourier side"),
p("cosh(a_k u)^(k+1) tends to e^{s u²}, giving the limit H t ↦ H (t+s)"),
p("(cos(a_k D))^{k+1} H t tends to H (t+s) locally uniformly (Trotter step)"),
p("Hadamard approximation: Ξ as a locally uniform limit of κ_n R_n, with R_n real polynomials whose zeros are zeros of Ξ"),
p("the Hadamard factor exponent B is real for ξ"),
p("assembly: the polynomial case passes to H at t₀ = 0 by Hurwitz's theorem"),
p("general t₀ reduced to the Hadamard strip approximation"),
p("general contraction for a StripAt or strip-approximation hypothesis at t₀"),
p("the statements DeBruijnStrip and DeBruijnContraction, in the case t₀ = 0"),
p("DeBruijnContraction for general t₀ from the Hadamard strip approximation"),
p("DeBruijnStrip for general t₀ from the Hadamard strip approximation"),
p("strip contraction at t₀ = 0: δ ↦ √(δ²-2t)"),
p("de Bruijn at t₀ = 0: StripAt 0 δ implies RealRooted t for t ≥ δ²/2"),
p("H t is real-rooted for all t ≥ 1/8, i.e. Λ_T ≤ 1/8"),
p("ζ ≠ 0 on Re s > 7/8 gives RealRooted t for t ≥ 9/128"),
p("real-rootedness from t₀ ≥ 1/8 propagates (strip form)"),
p("the DeBruijnStrip hypothesis at t₀ = 0: StripAt 0 δ implies RealRooted t for t ≥ δ²/2"),
p("Λ_T ≤ (θ-½)²/2 from a zero-free region Re s > θ"),
p("Λ_T ≤ 1/8"),
p("Λ_T ≤ 9/128, given ζ ≠ 0 on Re s > 7/8"),
p("0 ≤ Λ_T ≤ (θ-½)²/2, given ζ ≠ 0 on Re s > θ"),
l("the identity ‖w‖² = 1-(2Re ρ-1)/‖ρ‖² for the Li variable w of a zero ρ"),
l("|w| > 1 exactly when Re ρ < ½, so w detects off-line zeros"),
l("the bound ‖w^k-1‖ ≤ k‖w-1‖W^k"),
l("the termwise bound |Re(1-w^n)| ≤ (n+n²W^n)/‖ρ‖²"),
l("simultaneous Dirichlet approximation by pigeonhole: unit-modulus numbers u_i have a common n with u_i^n close to 1"),
l("a ball contains finitely many zeros"),
l("finitely many zeros have |w| ≥ s > 1"),
l("an off-line zero gives a dominant |w| = r > q on a finite set S"),
l("summability and a tail bound for the Li sum away from S"),
l("B(n+1)^K q^n < r^n/2 for all large n"),
l("a polynomial lower bound on λ_n implies Re ρ ≥ ½ for all zeros ρ"),
l("the upper bound λ_n ≤ M - r^n/2 + O(n²q^n) along good n"),
l("a lower bound λ_n ≥ -C_b b^n for every b > 1 implies Re ρ ≥ ½ for all zeros ρ"),
l("if all Re ρ = ½ then λ_n ≥ 0 (the easy direction)"),
l("the polynomial-lower-bound form: ∃ C K, ∀ n, -C(n+1)^K ≤ λ_n implies RH.Thesis.RiemannHypothesis"),
l("the polynomial-lower-bound form: ∃ C K, ∀ n, -C(n+1)^K ≤ λ_n implies RH"),
l("RH implies λ_n ≥ 0 for every n (the easy direction)"),
l("the equivalence of RH.Thesis.RiemannHypothesis with ∃ C K, ∀ n, -C(n+1)^K ≤ λ_n"),
l("the form ∀ b > 1, ∃ C, ∀ n, -C b^n ≤ λ_n implies RH.Thesis.RiemannHypothesis"),
l("the statement of the door itself: ∀ b > 1, ∃ C, ∀ n, -C b^n ≤ λ_n implies RH"),
l("the equivalence of RH.Thesis.RiemannHypothesis with ∀ b > 1, ∃ C, ∀ n, -C b^n ≤ λ_n"),
"","","","","","",
z("Re ξ'/ξ ≥ 0 on Re s > 1/2 (where ξ s ≠ 0) implies RH"),
z("the equivalence of RH with: for all s with 1/2 < Re s and ξ s ≠ 0, 0 ≤ Re logDeriv ξ s"),
z("if every rung D in (2,4] is definite (ζ(w)ζ(w-D/2+1) ≠ 0 on Re w = D/4) then RH, via the criterion on Re ξ'/ξ"),
z("CollapseRung 2 (all zeros have Re ≤ 1/2) implies RH, via the criterion on Re ξ'/ξ"),
z("the equivalence of RH with N0(T) = N(T) for all T, counted with multiplicity"),
z("the equivalence of RH with: for all T > 0 avoiding on-line zero heights, the limit as σ → 1/2⁺ of ∫_{-T}^{T} Re ξ'/ξ equals π N(T)"),
n("the cosine transform of the Hecke window equals 2√p cos(τ log p) times the cosine transform of g (the Ramanujan gap on the natural Hodge structure)"),
n("the cosine transform is linear in windows, needed for polarisation"),
n("the cosine transform satisfies cosTransform (c·f) = c · cosTransform f"),
n("IsWindow x g implies IsWindow y g for 0 < x ≤ y (the levels nest)"),
n("a NaturalHodgeRealisation from one positive density ρ at every level"),
n("RH from a single positive density with W_x(g) = (1/π) ∫ g² ρ on photon-free windows"),
n("a NaturalHodgeRealisation from a measure μ with W_x(g) = (1/π) ∫ cosTransform² dμ on photon-free windows"),
n("RH from such a measure, given integrability of cosTransform² for each window and W_x(g) = (1/π) ∫ cosTransform² dμ"),
n("the weights of the boundary measure are nonnegative"),
n("the coefficient identity ofReal(π m) = ofReal(wt) for the boundary measure"),
n("cosTransform² is integrable against the boundary measure μ0 = π Σ_{on-line} m δ_γ"),
n("∫ cosTransform² dμ0 = Σ wt u · cosTransform(γ_u)²"),
n("RH from W_x(g) = Σ over on-line zeros of m · cosTransform(γ)² on photon-free windows"),
]
import sys
base="/Users/tomblackburn/Developer/rh-lean/work_scan/"
src=open(base+"pp_batch4.tsv",encoding="utf-8").read().split("\n")
hdr,data=src[0],[x for x in src[1:] if x!=""]
assert len(data)==125 and len(rows)==125,(len(data),len(rows))
bad=["sorry","axiom","native_decide","-/","\t","\n"," open"," proved","proven","sealed","filed","none","witness","IN_DAG","COPY","receipt","todo","sibling","LIVE","NEW","DOOR","same file","not in ROUTES","Tom","OpenAI","OAI","CvS","Seth","Mathlib only"]
out=["raw\tclean"]
for d,c in zip(data,rows):
    raw=d.split("\t")[0]
    for b in bad:
        if b in c: print("BAD",b,"::",c)
    out.append(raw+"\t"+c)
open(base+"pp_clean4.tsv","w",encoding="utf-8").write("\n".join(out)+"\n")
print(sum(1 for c in rows if c==""),"empty")
