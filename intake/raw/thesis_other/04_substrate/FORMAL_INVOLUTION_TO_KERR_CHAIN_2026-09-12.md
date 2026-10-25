# Formal derivation chain: involution, interaction, and a Kerr exterior

12 September 2026. Framework and physical proposal: Tom Blackburn.
The proofs and calculations added here were developed with AI assistance;
this is not an independent scientific validation of the framework.

**Result.** The involution mechanism now has a kernel-checked nonlinear
theorem: an invariant action has zero derivative in every odd direction at
an invariant state. For an orthogonal involution, its gradient lies in the
invariant sector. An explicit symmetry completion of the finite Brandt action
satisfies these hypotheses, preserves its constant minima, and removes the
previously detected classical interaction leakage.

This does not complete the 8D-to-4D physical derivation. The symmetry completion
changes the interacting action. Its compatibility with the existing local
continuum construction must be established before those two results can be
composed. A second new result shows that the required spectral involution
cannot act merely by relabelling the 15 Brandt vertices.

## 1. Precisely what is formalized

[InvolutionInteraction.lean](../lean/Framework/Substrate/InvolutionInteraction.lean)
contains general theorems about real functions, linear maps, derivatives and
inner products. The [serialized axiom audit](sage/_out/involution_interaction_lean_2026_09_12.json)
records the source hash, command and dependencies of all 13 declarations.
They use only `propext`, `Classical.choice` and `Quot.sound`; none depends on
`sorryAx` or `Lean.ofReduceBool`. There are no added physical axioms.

The file was checked with Lean 4.29.1 using the existing matching dependency
environment in `archive/formalization`. The canonical `thesis_final/lean`
project has no dependency cache; no toolchain or manifest was changed. This
is a direct check of the new source, not a build of the entire thesis library.

The kernel-checked claims are:

- averaging over an involution produces an invariant action and is idempotent;
- already invariant actions are unchanged;
- nonnegativity and invariant zero sets are preserved;
- the action along an odd direction through a fixed state is even;
- its derivative at the fixed state vanishes;
- an orthogonal involution fixes the resulting gradient;
- a reindexing cannot have the specified opposite actions on two modes with
  the distinguished-coordinate property proved below.

The ODE solution theorem, continuum limit, Einstein equation and Kerr uniqueness
theorem are not formalized in this file. The finite eigenvector instantiation
is an exact Sage calculation, separate from the general Lean theorem.

Reusable sources inspected before this construction include Mathlib's
`Analysis/Calculus/Deriv/Comp.lean` (chain rule),
`Analysis/InnerProductSpace/LinearMap.lean` (isometries preserve inner products),
`Combinatorics/SimpleGraph/LapMatrix.lean` (Dirichlet energy), and the sibling
`ClassicalRH/Confluence/GramWitness.lean` (norm-square positivity). The new
analytic theorem uses the first two directly. Existing Bedrock, Brandt,
Born-rule, contraction and Physlib reference modules were also read as required
by the repository's Lean instructions.

## 2. The nonlinear theorem and its proof

Let V be a real inner-product space, K an orthogonal linear involution,
and S a differentiable real action. Suppose

\[
K^2=I,\qquad S(Kx)=S(x).
\]

Write V₊={x:Kx=x} and V₋={v:Kv=−v}. At x∈V₊ and v∈V₋,

\[
S(x+tv)=S(K(x+tv))=S(x-tv).
\]

Differentiating at t=0 gives

\[
DS_x(v)=-DS_x(v),\qquad \boxed{DS_x(v)=0.}
\]

This uses the full action, including its nonlinear interactions. If g is
its gradient, DSₓ(v)=⟨g,v⟩. Set w=g−Kg. Then Kw=−w, hence ⟨g,w⟩=0.
Orthogonality gives

\[
\langle Kg,Kw\rangle=\langle g,w\rangle=0,
\quad\langle Kg,w\rangle=0,
\quad\|w\|^2=\langle g-Kg,w\rangle=0.
\]

Therefore

\[
\boxed{K\nabla S(x)=\nabla S(x)\quad\text{when }Kx=x.}
\]

This is the content of `odd_direction_derivative_zero` and `gradient_fixed`.
For a smooth finite-dimensional action, the gradient force is tangent to V₊.
Local existence and uniqueness then make V₊ invariant under gradient evolution
on the interval where the solution exists. Compatible second-order mechanics
also requires its initial velocity to lie in V₊. These dynamical consequences
use the usual ODE hypotheses; the Lean file proves the tangency statement.

## 3. Applying the theorem to the actual finite interaction

Use the existing Brandt data

\[
H=3I-B_2(167),\quad G=\operatorname{diag}(w_i^{-1}),\qquad
\Gamma_i(s,s)=\frac12\sum_j B_{ij}(s_i-s_j)^2,
\]
\[
S_B(s)=\frac12\|Hs-\lambda\Gamma(s,s)\|_G^2.
\]

The existing linear spectral involution K=sign(B), defined using the positive
G inner product, commutes with H and fixes the constant mode. It does not
make the full Sᴮ invariant. On the exact golden modes s=εp+ξm, Kp=p and
Km=−m, the previously checked action contains

\[
\frac{25\sqrt5-53}{2}\lambda^2\epsilon^3\xi.
\]

The [interaction receipt](sage/_out/involution_interaction_completion_2026_09_12.json)
establishes this coefficient exactly. It is generically nonzero.

Define the explicit modified candidate

\[
\boxed{S_+(s)=\frac{S_B(s)+S_B(Ks)}2.}
\]

The formal theorem now applies: S₊(Ks)=S₊(s), and its G-gradient at Ks=s
has no negative-parity component. This is an exact classical repair for the
specified force. It is a model construction, not a deduction that the original
action already obeyed the symmetry.

The completion preserves two useful parts of the existing model.

**Constant minima.** Write ℓ=1ᵀG. Weighted self-adjointness and regularity give
ℓH=0 and

\[
\ell\Gamma(s,s)=s^TGHs
 =\frac12\sum_{ij}G_{ii}B_{ij}(s_i-s_j)^2\geq0.
\]

If Sᴮ(s)=0, then Hs−λΓ=0. For λ≠0, multiplication by ℓ forces the
displayed Dirichlet energy to vanish. For λ=0, Hs=0 forces the same result.
Connectivity makes s constant. Conversely constants give zero action.
Because K fixes constants and Sᴮ≥0, S₊ has exactly the same zero set; the
general preservation step is `symmetrize_same_zero_set` in Lean. The specific
Brandt identities and connectivity remain the existing exact finite result.

**Quadratic dynamics.** Around a constant, Γ is quadratic in the displacement,
so the quadratic Hessian is HᵀGH=GH². Since KH=HK and KᵀGK=G, averaging
preserves this Hessian. The modification first changes higher interactions.

An even mixed term 64λ²ε²ξ² remains. Thus the construction gives a classical
consistent zero-odd-amplitude sector. It does not establish quantum ghost
absence: parity allows pairs of odd excitations, and the kinetic constraints
of the continuum theory still require a separate analysis.

## 4. A new restriction on the geometric interpretation

The physical mirror in receipt 203 reverses planar angular momentum while
preserving the clock coordinate. To use that mirror as K, its action on the
Brandt field must be specified. Equality of the abstract identities M²=K²=I
does not supply this representation.

The exact golden vectors, with zero-based indices, are

\[
p=e_4-e_6-\varphi^{-1}e_7+\varphi^{-1}e_8,
\quad m=e_4-e_6+\varphi e_7-\varphi e_8.
\]

They satisfy Bp=φ⁻¹p and Bm=−φm. Coordinate 4 is the unique coordinate
where pᵢ=1, and m₄=1. Any reindexing π with pπ(i)=pᵢ must therefore fix
coordinate 4. It follows that mπ(4)=m₄, which contradicts mπ(4)=−m₄.

Consequently no permutation of the 15 vertices can both fix p and negate m.
This is a general Lean theorem instantiated by the six exact checks in
[the new Sage script](sage/involution_geometric_dictionary_2026_09_12.sage)
and [its receipt](sage/_out/involution_geometric_dictionary_2026_09_12.json).
It requires no numerical approximation to the full spectral sign matrix.

The existing Atkin–Lehner vertex permutation sends both p and m to their
negatives. It does not provide the required opposite parities. This restriction
does not exclude a geometric action on additional internal degrees of freedom,
or a representation mixing amplitudes. It specifies why a simple relabelling
cannot complete the proposed identification.

## 5. Where the continuum and Kerr arguments can join

The [E8 continuum receipt 195](sage/195_e8_exponential_generator_continuum_bridge.sage)
starts with a translation-invariant 240-direction E8 lattice stencil. For
smooth fields and lattice spacing a→0 it derives

\[
\frac{e^{-\lambda\sigma}H_a e^{\lambda\sigma}}{\lambda}
\longrightarrow -\bigl(\Delta\sigma+\lambda|\nabla\sigma|^2\bigr).
\]

This is a controlled local Euclidean statement. That stencil is explicitly
different from the 15-vertex Brandt matrix. It also does not determine a
physical Lorentzian time or the Einstein coupling.

To connect the newly completed finite action to that construction, one needs
a family of field maps and involutions compatible with refinement. In
particular, the two terms Sₐ(σₐ) and Sₐ(Kₐσₐ) must have controlled limits,
and the induced continuum transformation must be identified. Their average
then tends to the average of those limits. It tends to the *original*
continuum action only if that action is invariant under the induced
transformation. A limit for Sₐ alone does not establish this.

Once a four-dimensional covariant action with the required source-free sector
has been obtained, the existing [Kerr exterior proof](PERFECT_SQUARE_KERR_EXTERIOR_2026-09-12.md)
can be used without inserting a Kerr angular ansatz. Its scalar equations are

\[
f+\Box\sigma+\lambda(\nabla\sigma)^2=0,\qquad
\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)=0.
\]

For λ≠0 set Ω=e^{λσ}>0 and v=f/Ω². The second equation becomes
∇μ(Ω²∇μv)=0. On a connected stationary circular exterior, with both scalars
inheriting stationarity and axial symmetry, the orbit-space coefficient
Aᴬᴮ=√−g gᴬᴮ is positive definite in its interior. The proof requires the
boundary fluxes below to vanish, including at the horizon, axes and infinity:

\[
\int \Omega^2 A^{AB}\partial_Av\partial_Bv=0,
\qquad
\int A^{AB}\partial_A\Omega\partial_B\Omega=0.
\]

The first follows by multiplying the divergence equation by v. With v→0
at infinity it gives f=0. The remaining equation is □Ω=0; multiplication
by Ω−Ω∞ gives the second identity and forces σ constant. For λ=0 the
successive fields are f and σ directly. The detailed regularity, boundedness
and decay assumptions are in the linked proof, including the extremal horizon
case. This is a stationary boundary-value theorem, not a relaxation theorem.

If the remaining fields are constant at a stationary point of their potential,
their other stresses vanish, and the effective cosmological constant is zero,
the assumed Einstein equation then reduces to Rμν=0.

Finally impose the global regularity and black-hole hypotheses of vacuum
uniqueness. The stationary, rotating, asymptotically flat analytic class with
a single degenerate horizon gives extremal Kerr by
[Amsel–Horowitz–Marolf–Roberts, Theorem 1](https://arxiv.org/html/0906.2367v3).
Those global conditions, including existence of the horizon, are hypotheses;
the finite graph calculation has not constructed them.

## 6. The combined proof obligation

The currently justified chain has two conditional joins:

\[
\begin{array}{c}
\text{internal cell involution}\\
\downarrow\quad\text{derive its field representation and invariant action}\\
\text{nonlinear invariant classical sector}\quad[\text{Lean theorem}]\\
\downarrow\quad\text{derive a compatible Lorentzian continuum and gravity action}\\
\text{source-free stationary sector with regular boundary data}\\
\Downarrow\quad\text{two positive orbit-space integral identities}\\
\sigma=\text{constant},\ f=0\\
\Downarrow\quad\text{remaining vacuum conditions and Einstein equation}\\
R_{\mu\nu}=0\\
\Downarrow\quad\text{global uniqueness hypotheses}\\
\text{Kerr exterior.}
\end{array}
\]

The mathematical arrows in the bottom half do not require the first half
to establish a conditional stationary theorem. The first half is needed to
show that Tom's microscopic construction actually supplies its hypotheses.
Quantum stability is a further requirement for a viable dynamical theory.

E8, ES and Fano results constrain the microscopic geometry and field labels.
The prime and Brandt results constrain the arithmetic operator. They do not
by themselves supply a metric, a covariant action, or its stress tensor.
The earlier [ES reduction tests](ES_KERR_REDUCTION_MECHANISMS_2026-09-12.md)
already rule out the tested naive slice and affine quotient as a direct
derivation of massive vacuum Kerr; they do not exclude every possible
nonlinear reduction.

After Kerr is obtained, the Queen's curvature constructions and Kerr geodesic
equations can be evaluated in that metric. The physical map of the parent
mass and its three rotation parameters into four-dimensional M and J remains
an additional charge-matching calculation. A Kerr uniqueness theorem neither
sets those scales nor derives their relation to the chosen prime.

**The next precise target is an equivariant field map:** construct the action
of the actual cell mirror on the microscopic fields, show which full action
it preserves, and prove that the same symmetry survives the chosen continuum
reduction. That would connect the new formal nonlinear theorem to the
existing conditional Kerr theorem without changing mathematical objects
between the two steps.
