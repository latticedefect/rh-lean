# Budget route to RH: scope and obstruction audit

Date: 2026-09-06. RH is not proved.

## Evidence tiers

**Lean-checked:** all eight public theorems in `PhiAsymptoticObstruction.lean`,
including `no_positive_product_representation_at_four_pi`, passed the selected
module build and declaration-level axiom audit. Only `propext`, `Classical.choice`,
and `Quot.sound` occur. MCP `lean_verify` separately checked the final obstruction
with the same axioms and no warnings. Receipts are in
`verification/September06BudgetProgress.{lean,out,build.out}`; the driver reviewed
the actual axiom output. This verifies the exact lambda=4*pi representation
obstruction, not the wider closure argument below.

**Unverified mathematical derivation:** the parameter forcing and closure arguments
below have been reasoned through on paper. They are not Lean theorems, and no
numerical evidence is substituted for their proof obligations.

## What completing de Bruijn 26/27 would give

`DeBruijnBudget.deBruijn_budget_poly` and `deBruijn_budget_prod` concern

    exp(-lambda*cosh(u)^2) * product_j(1+c_j*cosh(u)),

with positive coefficients and logarithmic derivative budget at cosh(u)=1.
They currently have unresolved proofs. They do not assert a representation of the
actual Pólya kernel defined in `RiemannHypothesis/PolyaKernel.lean`.
That missing representation, or an adequate convergent family, is essential for
using these theorems to reach Xi/RH.

Primary source: N. G. de Bruijn, *The roots of trigonometric integrals*, Duke Math.
J. 17 (1950), 197–226, [DOI](https://doi.org/10.1215/S0012-7094-50-01720-0).
The local reading record is `../../../Refs/papers/debruijn1950.md` (relative to this
directory). Its description of Theorems 26/27 is not itself a formal proof.

## The actual kernel envelope

For u>=0, put E(u)=exp(9u/2-pi*exp(2u)). Retaining the n=1 summand gives

    (2*pi^2-3*pi)*E(u) <= Phi(u) <= B*E(u),

where B>0 and 2*pi^2-3*pi>0. All other summands are nonnegative.
The exact identity

    4*pi*cosh(u)^2-pi*exp(2u) = 2*pi+pi*exp(-2u)

then bounds exp(4*pi*cosh(u)^2)*Phi(u) above and below by positive
constant multiples of exp(9u/2). Equivalently, with x=cosh(u)>=1,
the residual is between positive constant multiples of x^(9/2).
This is a two-sided envelope, not an asserted asymptotic equivalence or limit.

At lambda=4*pi, five positive cosh factors already grow at least as exp(5u).
They cannot be dominated by this residual. Four or fewer polynomial factors
grow at most as exp(4u), so they cannot equal it either. The second statement
is still a paper argument; the new Lean source formalizes the first obstruction.

For any fixed positive summable c, its product P(x) satisfies
1<=P(x)<=exp(x*sum c). Comparing these bounds with the envelope first forces
lambda=4*pi in any direct scalar representation Phi=constant*exp(-lambda*x^2)*P(x):
lambda<4*pi makes the residual tend to zero; lambda>4*pi makes it grow faster
than exp(C*x). This parameter-forcing step remains unformalized.

## Closure under varying lambda: unverified mathematical derivation

The following addresses a stronger, precisely scoped question. Let each kernel
have finitely many positive factors (the same reasoning permits a convergent
positive summable product). Normalize its value at u=0 to one. Write x=cosh(u),
a_n,j=c_n,j/(1+c_n,j), and

    K_n(x)=exp(-lambda_n*(x^2-1))*product_j(1+a_n,j*(x-1)),
    0<a_n,j<1, sum_j a_n,j<=2*lambda_n, lambda_n>0.

Zero padding is permitted for finite products. The budget implies for x>=1

    exp(-lambda_n*(x^2-1)) <= K_n(x)
       <= exp(-lambda_n*(x-1)^2) <= 1.                 (1)

### Local kernel convergence

If K_n converges locally to a positive kernel, its positive value at any x>1
and (1) bound lambda_n above. If a subsequence has lambda_n->0, (1) forces
its limit to be the constant one. That cannot be the normalized actual kernel.
Thus a subsequence relevant to Phi has 0<epsilon<=lambda_n<=M and lambda_n->lambda.

Sort coefficients decreasingly. Then a_n,j<=2M/j (j>=1). Pass to a diagonal
subsequence a_n,j->a_j and a subsequence of total coefficient sums S_n->S.
Fatou gives sum a_j<=S. Set b=S-sum a_j>=0. For each fixed compact x-interval,
the tail error in replacing log(1+a_n,j*(x-1)) by a_n,j*(x-1) is O(1/N), since
sum_{j>N} a_n,j^2<=(2M/(N+1))*2M. This supplies the limit representation

    K(x)=exp(-lambda*(x^2-1)+b*(x-1))*product_j(1+a_j*(x-1)),
    0<=a_j<=1, b+sum a_j<=2*lambda.                  (2)

In particular, a_j=1 is allowed; roots can reach x=0. Coefficient sorting,
subsequence extraction, uniform tail errors, and the product identity are
proof obligations, not merely consequences of weak convergence of an
arbitrary measure of roots. The discrete coefficient argument preserves the
integer multiplicity of every surviving positive coefficient.

If (2) equals Phi(arcosh x)/Phi(0), its logarithmic product bound O(x) forces
lambda=4*pi by the envelope. The residual envelope excludes b>0 and excludes
five positive surviving coefficients. With b=0 and at most four surviving
coefficients, it is a polynomial of degree at most four, contradicting the
lower x^(9/2) envelope. This excludes the stated local-kernel approximation.

### Why transform convergence can also be considered

Local kernel convergence does not follow automatically from Fourier transform
convergence. An additional argument is needed here; it uses positivity and
the budget bounds. Set k_n(u)=K_n(cosh u), Z_n=integral k_n, and let mu_n have
probability density k_n/Z_n. Their characteristic functions are the normalized
cosine transforms. Suppose these converge pointwise for all real frequencies
to the normalized transform of Phi. This is implied by locally uniform
complex transform convergence with a nonzero limiting value at zero, even if
arbitrary nonzero scalar multipliers accompanied the original transforms.

Lévy's continuity theorem gives weak convergence to the probability density
Phi/integral Phi, hence tightness. A primary proof is C. Döbler,
[*A short proof of Lévy's continuity theorem without using tightness*](https://arxiv.org/abs/2111.01603).
Its title concerns the proof method; its conclusion supplies weak convergence.

Two boundary parameter regimes are impossible:

* If lambda_n->0, (1) implies k_n->1 on bounded intervals, while Fatou gives
  Z_n->infinity. Since k_n<=1, every fixed bounded interval has mu_n-mass
  tending to zero. This contradicts tightness.
* If lambda_n->infinity, the lower bound in (1), restricted to
  |u|<=1/sqrt(lambda_n), gives Z_n>=c/sqrt(lambda_n). For fixed eta>0,
  let g(u)=(cosh u-1)^2. Its convexity gives
  g(u)>=g(eta)+g'(eta)*(u-eta) for u>=eta, so the unnormalized two-sided tail
  is at most 2*exp(-lambda_n*g(eta))/(lambda_n*g'(eta)). Thus mu_n concentrates
  at zero and its characteristic function tends to one. The actual positive
  Phi density is not a point mass, so this contradicts the specified limit.

We may therefore extract 0<epsilon<=lambda_n<=M. Apply the coefficient
compactness argument above. The common integrable majorant
exp(-epsilon*(cosh u-1)^2) gives L1 convergence k_n->k and convergence of Z_n.
Fourier uniqueness identifies k/integral k with Phi/integral Phi. Both kernels
are continuous, so an almost-everywhere identity extends everywhere; their
values at zero fix the scalar. This returns to (2) and its contradiction.

This is a full proposed proof chain, but the compactness, boundary estimates,
Lévy application, dominated convergence, and uniqueness assembly are all
unformalized here. They must be independently checked before promoting the
conclusion to a theorem.

## Explicit exclusions and research consequence

The argument fixes x=cosh(u) throughout. It does not address variable spatial
or frequency rescalings, mixtures or sums of kernels, signed coefficients,
other factor classes, fractional powers, or other zero-preserving constructions.
It also does not prove that every real-rooted transform has this budget form.

Completing de Bruijn 26/27 remains legitimate classical formalization work.
Treating its direct positive-factor class as an RH approximation strategy needs
the obstruction audit above resolved first. The next concrete verification work
is the exact residual obstruction and parameter-compactness proof, not an
unsupported search for an actual-Phi product that these constraints exclude.
