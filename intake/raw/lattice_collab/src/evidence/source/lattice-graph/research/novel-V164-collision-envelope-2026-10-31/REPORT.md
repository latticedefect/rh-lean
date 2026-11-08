# V164: a fixed collision envelope across every shell

For each real outer b, this bundle defines one compact set Y_b of normalized
ordered factor pairs (u,v) in the original sixteen coordinates. The set is
independent of the return shell. Every actual positive-shell collision belongs
to Y_b after normalization, and its stored integer pair belongs to

    (12 sqrt(n)) Y_b, for every n >= 1.

The exact membership, compactness, finite polynomial description and fixed-outer
Gram bound are proved in Lean. Release status and independent verification are
recorded separately in VALIDATION.json and review/REVIEW.md.

Let Q denote the actual PB field-norm polynomial and A_b the actual normalized
outer operator. Each of the eight Galois-label branches imposes q(u)=q(v)=1,
the full real FieldUnit condition, the literal ordered operator equality

    L_v L_u A_b = M_a tau,

and Q(L_v L_u A_b x)=Q(x) for every real x. The multiplier a is uniquely
determined by (L_v L_u A_b)e0. Operator equality is equivalent to equality on
the eight original basis columns. No factorability of arbitrary admitted units
is assumed. V162 supplies the same rational multiplier and labels before and
after real normalization for every actual shell collision.

Each branch is exactly the zero set of a finite family of polynomials in
Fin8 + Fin8, the original pair coordinates. These encode two physical norms,
eight full FieldUnit equations, 64 scalar operator-column equations, and
coefficients of a nested polynomial expressing Q preservation. Its support is
fixed by b before choosing a pair. Thus the finite presentation does not replace
universal Q preservation by sampled inputs or pair-dependent equations.

The weighted unit spheres are compact in the original coordinates. All branch
conditions are closed; their finite union Y_b is compact for every real b,
including zero. For each fixed b whose A_b does not preserve Q, V163's strict
Gram theorem and compactness give

    exists delta_b > 0, forall (u,v) in Y_b,
      delta_b <= gram2(v, octConj(u)).

The statement includes an empty envelope. For each fixed actual nonpreserving
outer, the same delta_b works before quantifying over every positive return
shell and every matched pair. It is not uniform over varying outers. Literal
factor order, physical k/12 scale, original coordinates and all outer/label
strata are retained. No numerical calculation or statistics is a proof premise.

This closes the fixed-envelope and dilation-containment gap selected in V163.
It does not prove dimension at most four, a finite cover with injective original-
coordinate projections, an integer-pair estimate, a shell lower bound or residual
decay. The next task is the missing ambient-coordinate projection certificate;
see NEXT_TARGET.md. V159's exact baseline/residual and actual-height ascent stay
proved. Uniform H-G transfer, independent signed every-height control and the
exact moving-height implication to RH remain distinct open obligations.
