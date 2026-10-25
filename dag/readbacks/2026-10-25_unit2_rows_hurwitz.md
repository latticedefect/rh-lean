# Blind read-back — unit 2, endpoint, rows, Hurwitz, joint basis (2026-10-25)

Auditor: Claude Opus (fresh context; saw only `references/mission_auditor.md`, nine Def bundles and the four `Theorems/` files of
this cluster; docstrings and comments excluded by instruction). Verbatim.

---

## `RH.exists_joint_basis`

**Data.**
- $V$ is a complex inner product space (a normed additive group with a $\mathbb C$-inner product) of finite dimension $n=\dim_{\mathbb C}V$. The case $n=0$ is allowed.
- $I$ is an arbitrary index type. It may be empty, infinite or uncountable, and it may live in a different universe from $V$.
- $T=(T_i)_{i\in I}$ is a family of $\mathbb C$-linear maps $T_i:V\to V$.

**Hypotheses.**
1. *(symmetry)* Every $T_i$ is symmetric: $\langle T_i x,y\rangle=\langle x,T_i y\rangle$ for all $x,y\in V$.
2. *(pairwise commuting)* For all $i\neq j$ in $I$, $T_i\circ T_j=T_j\circ T_i$. The condition is only imposed for distinct indices; $T_i$ commutes with itself trivially.

**Conclusion.** There is an orthonormal basis $(b_a)_{a\in\{0,\dots,n-1\}}$ of $V$, indexed by $\{0,\dots,n-1\}$, with the following property. For every index $a$ and every $i\in I$ there is a complex number $c$ (depending on both $a$ and $i$) such that
$$T_i(b_a)=c\,b_a .$$
So every basis vector is a simultaneous eigenvector of all the $T_i$.

**What is not asserted.** The statement does not say that $c$ is real. It does not say that $b_a\neq 0$ beyond what orthonormality already gives (each $b_a$ has norm 1). It gives no formula for the eigenvalues.

**Degenerate cases.**
- If $n=0$, the basis is empty and the eigenvector condition holds vacuously.
- If $I$ is empty, any orthonormal basis satisfies the conclusion.

---

## `RH.Hurwitz.hurwitz_ne_zero_local`

**Data.** A set $U\subseteq\mathbb C$; a sequence of functions $F_k:\mathbb C\to\mathbb C$, $k\in\mathbb N$; a function $f:\mathbb C\to\mathbb C$; a point $z_1\in\mathbb C$.

**Hypotheses.**
1. $U$ is open.
2. $U$ is preconnected. This includes the empty set, but here $U$ is nonempty by hypothesis 6.
3. Every $F_k$ is complex-differentiable at each point of $U$ (differentiable within $U$; since $U$ is open, this means holomorphic on $U$). Nothing is assumed about $F_k$ off $U$.
4. *(eventual zero-freeness on compacts)* For every compact $K\subseteq U$ there is $k_0$ (which may depend on $K$) such that for all $k\ge k_0$ and all $z\in K$, $F_k(z)\neq 0$. Zeros of $F_k$ outside every fixed compact subset of $U$ are not excluded.
5. *(local uniform convergence on $U$)* For every $\varepsilon>0$ and every $x\in U$ there are a set $t$ containing $U\cap B(x,\delta)$ for some $\delta>0$, and an index $k_0$, such that $|f(y)-F_k(y)|<\varepsilon$ for all $k\ge k_0$ and all $y\in t$.
6. $z_1\in U$ and $f(z_1)\neq 0$.

**Conclusion.** For every $z\in U$, $f(z)\neq 0$.

**What is not assumed.** $f$ is not assumed differentiable; the only link between $f$ and the $F_k$ is the convergence in hypothesis 5. Values of $f$ and $F_k$ outside $U$ play no role.

---

## `RH.BrandtProbe.exists_stripLevel_principal`

**Implicit data.** A natural number $p$; a Brandt tower $B$ at level $p$; a strip target $T$.

**Explicit data.** A row family $F$ for $B$ and the plain target underlying $T$; a dual-row datum $\mathrm{Dl}$ for $F$; five hypotheses $hH$, $hP$, $hmass$, $hc$, $hN$. All the custom notions are unfolded below.

**Brandt tower $B$ at level $p$.** A size $H\in\mathbb N$; complex $H\times H$ matrices $\mathcal T_n$, one for each $n\in\mathbb N$ (including $n=0$); real weights $w_1,\dots,w_H$. Axioms: (i) $\mathcal T_1=I$; (ii) every entry of every $\mathcal T_n$ is real; (iii) $\mathcal T_{mn}=\mathcal T_m\mathcal T_n$ whenever $\gcd(m,n)=1$; (iv) for every prime $\ell$ with $\gcd(\ell,p)=1$ and every $k\ge 0$: $\mathcal T_{\ell^{k+2}}=\mathcal T_\ell\mathcal T_{\ell^{k+1}}-\ell\,\mathcal T_{\ell^k}$; (v) $w_i>0$; (vi) *(Eichler)* $(\mathcal T_n)_{ij}\,w_j=(\mathcal T_n)_{ji}\,w_i$ for all $n,i,j$; (vii) *(photon law)* for every $n$ with $\gcd(n,p)=1$: $\mathcal T_n\mathbf 1=\sigma_1(n)\mathbf 1$; (viii) *(Ramanujan)* for every prime $\ell$ with $\gcd(\ell,p)=1$ and every $v$ with $\langle\mathbf 1,v\rangle_B=0$: $|\langle v,\mathcal T_\ell v\rangle_B|\le 2\sqrt\ell\;\mathrm{Re}\langle v,v\rangle_B$; (ix) $p$ is prime; (x) $\mathcal T_p^2=I$; (xi) $\mathcal T_p\mathcal T_n=\mathcal T_n\mathcal T_p$ for every $n$; (xii) $\mathcal T_{pm}=\mathcal T_p\mathcal T_m$ for every $m$ (at $m=0$: $\mathcal T_0=\mathcal T_p\mathcal T_0$); (xiii) $\mathcal T_p\mathbf 1=\mathbf 1$. The matrix $\mathcal T_0$ is constrained only by (ii), (vi), (xi) and (xii); the photon law does not reach $n=0$, because $\gcd(0,p)=p\neq1$.

**Inner product and derived notions.** $\langle u,v\rangle_B=\sum_{i=1}^H\overline{u_i}\,v_i\,w_i^{-1}$; photon mass $m_B=\sum_i w_i^{-1}$; photon coefficient of $v$: $\langle\mathbf 1,v\rangle_B/m_B$ with $x/0=0$; cusp part $\mathrm{cusp}(v)=v-\dfrac{\langle\mathbf 1,v\rangle_B}{m_B}\mathbf 1$.

**Target.** A triple $(a,\ \mathrm{signal},\ \beta)$ with $a:\mathbb N\to\mathbb C$, $\mathrm{signal}:\mathbb R\times\mathbb R\to\mathbb C$, $\beta\in\mathbb R$; no condition relates the three.

**Strip target $T$.** A target $(a_T,\mathrm{signal},\beta)$ together with: a Mathlib weak functional-equation pair ($f,g$ locally integrable on $(0,\infty)$, $k>0$, $\varepsilon\ne0$, $f_0,g_0$, with $f(1/x)=\varepsilon x^k g(x)$ for $x>0$ and $f-f_0$, $g-g_0$ of rapid decay); *(strong)* $f_0=0$ and $g_0=0$; *(theta identity)* for every $\tau>0$, $\sum_{n\ge0}a_T(n)e^{-\pi n\tau}$ is unconditionally summable with sum $\tfrac16 f(\tau)$, the $n=0$ term included; a function $L$ with $L(s)=\pi^s\,\Gamma(s)^{-1}\,\Lambda(s)/6$ for $\mathrm{Re}\,s>0$, $\Lambda$ Mathlib's completed function (the Mellin transform of $f$ when $f_0=g_0=0$), $L$ unconstrained on $\mathrm{Re}\,s\le0$. $\mathrm{signal}$ and $\beta$ are unconstrained.

**Row family $F$ for $(B,T)$.** A finite type $R$ of rows; for each row $r$, a target $\chi_r$ and a vector $P_r\in\mathbb C^H$; a principal row $r_0\in R$ (so $R$ is nonempty); a complex $c\neq0$; a natural number $N$. Axioms: $\chi_{r_0}$ equals the target underlying $T$ (so $a_{\chi_{r_0}}=a_T$); *(window)* $\langle P_r,\mathcal T_nP_r\rangle_B=c\,a_{\chi_r}(n)$ for all $r$ and $n<N$; *(orthogonality)* $\langle P_r,P_{r'}\rangle_B=0$ for $r\neq r'$; *(photon-free)* $\langle\mathbf 1,P_r\rangle_B=0$ for every $r\neq r_0$. Derived: $\mathrm{coeff}_F(r,n)=\langle P_r,\mathcal T_nP_r\rangle_B$; cusp row $\mathrm{cusp}(P_r)$; cusp mass $\mathrm{Re}\langle\mathrm{cusp}(P_r),\mathrm{cusp}(P_r)\rangle_B$.

**Theta function.** $\theta_a(q;t)=\sum_{n\ge0}a(n)\,e^{-2\pi nt/\sqrt q}$, Mathlib's unconditional sum, $0$ when not summable.

**Dual row $\mathrm{Dl}$ for $F$.** Sequences $D_r:\mathbb N\to\mathbb C$, one per row, and a real $q>0$, with $D_r(n)=0$ for $n<N$; $|D_r(n)|\le 6\,n^{3/2}$ (so $D_r(0)=0$); *(Fricke)* $\theta_{\mathrm{coeff}_F(r,\cdot)}(q;1/y)=-y^2\,\theta_{D_r}(q;y)$ for every row $r$ and $y>0$. The row coefficients carry no growth bound, so the left side may be the junk value $0$.

**Level / Level of $T$ / Strip level of $T$.** A level: a finite type $\iota$, weights $w_f\ge0$ with $\sum_f w_f=6$ (so $\iota\ne\varnothing$), reals $\lambda_f(n)$ with $\lambda_f(1)=1$ and $|\lambda_f(n)|\le d(n)\sqrt n$ ($d(0)=0$, so $\lambda_f(0)=0$); coefficients $S(n)=\sum_f w_f\lambda_f(n)$. A level of $T$: a level with $c\neq0$, $N$, and $S(n)=c\,a_T(n)$ for $n<N$. A strip level of $T$: a level of $T$ with $D$, $q>0$, $D(n)=0$ for $n<N$, $|D(n)|\le 6n^{3/2}$, and $\theta_S(q;1/y)=-y^2\theta_D(q;y)$ for $y>0$. Its function is
$$F(s)=\frac{\displaystyle\int_1^\infty\theta_S(q;t)\,t^{s-1}\,dt-\int_1^\infty\theta_D(q;t)\,t^{1-s}\,dt}{\bigl(\sqrt q/(2\pi)\bigr)^s\,\Gamma(s)}\Big/ c ,$$
Lebesgue integrals over $(1,\infty)$ ($0$ if not integrable), principal complex powers.

**Hypotheses of the theorem.** $hH$: $H>0$. $hP$: $\langle\mathbf 1,P_{r_0}\rangle_B=0$ (so $\mathrm{cusp}(P_{r_0})=P_{r_0}$ and $\mathrm{cuspMass}(r_0)=\sum_i|P_{r_0,i}|^2/w_i$). $hmass$: $\mathrm{cuspMass}(r_0)=6$. $hc$: $c=6$. $hN$: $N>0$.

**Conclusion.** There exists a strip level $\mathcal L$ of $T$ such that: (a) its constant is $6$; (b) its $N$ equals $F$'s $N$; (c) its $q$ equals $\mathrm{Dl}$'s $q$; (d) its $D$ equals $D_{r_0}$; (e) its coefficients satisfy $S(n)=\langle P_{r_0},\mathcal T_nP_{r_0}\rangle_B$ for every $n\in\mathbb N$.

**What is left open.** $\iota$, the $w_f$ and the $\lambda_f(n)$ of $\mathcal L$ are specified only through $S$. Existence of such an $\mathcal L$ entails $\langle P_{r_0},\mathcal T_0P_{r_0}\rangle_B=0$, $\langle P_{r_0},P_{r_0}\rangle_B=6$, $|\langle P_{r_0},\mathcal T_nP_{r_0}\rangle_B|\le 6\,d(n)\sqrt n$ for all $n$, and (with $hN$) $a_T(0)=0$. The fields $\mathrm{signal}$, $\beta$, the pair and $L$ of $T$ are not referred to by the conclusion beyond appearing in the type.

---

## `RH.BrandtProbe.brandt_rows_zeroFree_iff`

**Data.** A strip target $T$ (implicit); a sequence of natural numbers $p_k$; for each $k\in\mathbb N$: a Brandt tower $B_k$ at level $p_k$, a row family $F_k$ for $(B_k,T)$, and a dual-row datum $\mathcal D_k$ for $F_k$; a real $\theta$. The section variables $p$ and $B$ do not occur in this statement and are not binders of it. (All custom notions as in the previous read-back, indexed by $k$: $\langle u,v\rangle_k=\sum_i\overline{u_i}v_iw^{(k)-1}_i$, $\mathrm{cusp}_k$, $\mathrm{coeff}_k$, $\mathrm{cuspMass}_k$, $D^{(k)}_r$, $q_k$.)

**Hypotheses.**
- $T$'s $L$ satisfies $L(2)\ne0$.
- For every $k$: $H_k>0$; $\langle\mathbf 1,P^{(k)}_{r_0^{(k)}}\rangle_k=0$; $\mathrm{cuspMass}_k(r^{(k)}_0)=6$; $c_k=6$; $N_k>0$.
- $q_k\to+\infty$ as $k\to\infty$.
- $N_k/(\sqrt{q_k}\,\log q_k)\to+\infty$. Only eventual behaviour matters; for $q_k\le1$ the logarithm is $\le0$, and at $q_k=1$ the quotient is the junk value $0$.
- $\theta\ge\tfrac12$. There is no upper bound on $\theta$.

There is no relation imposed between different $k$ (towers, levels $p_k$, row families) beyond the two limits.

**Conclusion.** The levels may depend on $\theta$ and on all the data. There exists a sequence $(\mathcal L_k)_{k\in\mathbb N}$ of strip levels of $T$ such that both (A) and (B) hold.

**(A)** For every $k$: $\mathcal L_k$ has constant $6$; its $N$ is $N_k$; its $q$ is $q_k$; for every $n\in\mathbb N$, its coefficients satisfy $S_k(n)=\langle P^{(k)}_{r_0^{(k)}},\mathcal T^{(k)}_nP^{(k)}_{r_0^{(k)}}\rangle_k$.

**(B)** With $F_{\mathcal L_k}$ the function of $\mathcal L_k$:
$$\bigl(\forall s\in\mathbb C,\ \mathrm{Re}\,s>\theta\Rightarrow L(s)\ne0\bigr)\iff\bigl(\forall K\subseteq\{\mathrm{Re}\,s>\theta\}\text{ compact},\ \exists k_0\ \forall k\ge k_0\ \forall z\in K:\ F_{\mathcal L_k}(z)\ne0\bigr).$$
Here $k_0$ may depend on $K$, and $K=\varnothing$ is included.

**What is not asserted about the levels.** Unlike the single-level statement, it is not asserted that $\mathcal L_k$'s $D$ equals $D^{(k)}_{r_0^{(k)}}$. Each $\mathcal L_k$'s $D$ is constrained only by its own vanishing below $N_k$, its bound $6n^{3/2}$, and its Fricke identity with $S_k$ and $q_k$. $\iota$, $w_f$ and $\lambda_f$ are left unconstrained except through $S_k$.

Note that the Fricke field gives $\theta_{D}(q_k;t)=-t^{-2}\theta_{S_k}(q_k;1/t)$ for $t>0$, and $F_{\mathcal L_k}$ uses $D$ only through these values. So $F_{\mathcal L_k}$ is determined by $S_k$, $q_k$ and the constant $6$:
$$F_{\mathcal L_k}(s)=\frac{\int_1^\infty\theta_{S_k}(q_k;t)t^{s-1}dt+\int_1^\infty\theta_{S_k}(q_k;1/t)\,t^{-1-s}dt}{6\,(\sqrt{q_k}/(2\pi))^s\,\Gamma(s)} .$$

**What (A) entails.** For every $k$: $\langle P^{(k)}_{r_0},\mathcal T^{(k)}_0P^{(k)}_{r_0}\rangle_k=0$; $\langle P^{(k)}_{r_0},P^{(k)}_{r_0}\rangle_k=6$; $|\langle P^{(k)}_{r_0},\mathcal T^{(k)}_nP^{(k)}_{r_0}\rangle_k|\le6\,d(n)\sqrt n$ for all $n$; $a_T(0)=0$, because $N_k>0$.

**Strength of the conclusion.** The equivalence (B) is asserted for the produced sequence only, not for every sequence of strip levels satisfying (A). It is a two-sided equivalence. On its left side, $L$ is evaluated only where $\mathrm{Re}\,s>\theta\ge\tfrac12$, where $L$ is tied to the pair by the formula above.
