# Blind read-back — unit 2, Brandt tower cluster (2026-10-25)

Auditor: Claude Opus (fresh context; saw only `references/mission_auditor.md`, the four Def bundles Tower/Metric/Euclid/Level and
the eight `Theorems/` files of this cluster; docstrings and comments excluded by instruction). Verbatim below.

---

# Read-backs: BrandtTower statements (blind)

Each read-back below begins with the same **Setting** paragraph, because each one has to stand alone. The setting accounts for the binders $\{p\}$ and $(B)$ that every theorem gets from its `variable` line. All docstrings and comments were ignored.

---

## `RH.BrandtTower.ip_mulVec_left`

**Setting.** $p\in\mathbb N$ is an implicit natural number. $B$ is a *Brandt tower at level $p$*, meaning all of the following.

- **Size.** A number $H\in\mathbb N$, which may be $0$. Vectors are elements of $\mathbb C^H$, written $u=(u_0,\dots,u_{H-1})$.
- **Operators.** A family of complex $H\times H$ matrices $T_n$, one for **every** $n\in\mathbb N$, including $n=0$.
- **Weights.** Real weights $\omega_0,\dots,\omega_{H-1}$.
- **Pairing.** The *pairing* used throughout is
$$\langle u,v\rangle \;=\; \sum_{i<H}\overline{u_i}\,v_i\,\omega_i^{-1}\in\mathbb C.$$
It is conjugate-linear in $u$ and linear in $v$. In the code it is `ip` (equal to `eip B.weight`).
- **Photon and matrix action.** $\mathbf 1=(1,\dots,1)$ is the all-ones vector, called the "photon". $T_nu$ is the matrix–vector product $(T_nu)_i=\sum_j T_n[i,j]\,u_j$.

The axioms are:

1. $T_1=I$.
2. Every entry of every $T_n$ is real: $\overline{T_n[i,j]}=T_n[i,j]$ for all $n,i,j$.
3. $T_{mn}=T_mT_n$ whenever $\gcd(m,n)=1$. In $\mathbb N$ we have $\gcd(0,n)=n$, so the only pairs involving $0$ are $(0,1)$ and $(1,0)$, and both are trivial.
4. For every prime $\ell$ with $\gcd(\ell,p)=1$ and every $k\ge 0$:
$$T_{\ell^{k+2}}=T_\ell T_{\ell^{k+1}}-\ell\,T_{\ell^k}.$$
5. $\omega_i>0$ for all $i$.
6. $T_n[i,j]\,\omega_j=T_n[j,i]\,\omega_i$ for all $n$ (including $0$) and all $i,j$.
7. For every $n$ with $\gcd(n,p)=1$: $T_n\mathbf 1=\sigma_1(n)\,\mathbf 1$, where $\sigma_1(n)$ is the sum of the positive divisors of $n$. Here $n=0$ would require $p=1$, which axiom 9 rules out.
8. For every prime $\ell$ with $\gcd(\ell,p)=1$ and every $w\in\mathbb C^H$ with $\langle\mathbf 1,w\rangle=0$:
$$|\langle w,T_\ell w\rangle|\le 2\sqrt\ell\;\operatorname{Re}\langle w,w\rangle.$$
9. $p$ is prime. So "$\gcd(\ell,p)=1$" for a prime $\ell$ means $\ell\ne p$, and for general $n$ it means $p\nmid n$.
10. $T_pT_p=I$.
11. $T_pT_n=T_nT_p$ for all $n$, including $n=0$.
12. $T_{pm}=T_pT_m$ for all $m$. With $m=0$ this gives $T_0=T_pT_0$. Together with axioms 1 and 10 it gives $T_{p^k}=I$ for even $k$ and $T_{p^k}=T_p$ for odd $k$.
13. $T_p\mathbf 1=\mathbf 1$.

If $H=0$, every vector and matrix is empty, every sum is $0$, and every axiom about vectors or matrices holds trivially.

**Statement.** For every $n\in\mathbb N$ and all $u,v\in\mathbb C^H$:
$$\langle T_nu,\;v\rangle=\langle u,\;T_nv\rangle,$$
that is,
$$\sum_i\overline{(T_nu)_i}\,v_i\,\omega_i^{-1}=\sum_i\overline{u_i}\,(T_nv)_i\,\omega_i^{-1}.$$

There is no restriction on $n$. It includes $n=0$, $n=p$, and every $n$ that is not coprime to $p$. If $H=0$, both sides are $0$.

---

## `RH.BrandtTower.ip_eq_inner`

**Setting.** As above (the thirteen axioms of a Brandt tower at level $p$; if $H=0$, everything is trivial).

**Auxiliary definitions.**

- $s_i=\sqrt{\omega_i}$. This is a genuine positive square root because $\omega_i>0$.
- $E(v)$ (code: `toE v`) is the vector $(v_i/s_i)_{i<H}$, viewed in the Euclidean space $\mathbb C^H$ with the standard inner product
$$(x,y)=\sum_i\overline{x_i}\,y_i,$$
which is conjugate-linear in the first slot.

**Statement.** For all $u,v\in\mathbb C^H$:
$$\langle u,v\rangle=\big(E(u),E(v)\big),$$
that is,
$$\sum_i\overline{u_i}\,v_i\,\omega_i^{-1}=\sum_i\overline{\left(\frac{u_i}{\sqrt{\omega_i}}\right)}\,\frac{v_i}{\sqrt{\omega_i}}.$$

The operators $T_n$ do not appear. The only axiom that bears on the statement is the positivity of the weights. If $H=0$, both sides are $0$.

---

## `RH.BrandtTower.eigen_all`

**Setting.** As above.

**Auxiliary definitions.** Let $S=\operatorname{diag}(\sqrt{\omega_0},\dots,\sqrt{\omega_{H-1}})$.

- $E(v)=S^{-1}v=(v_i/\sqrt{\omega_i})_i$.
- $F(x)=Sx=(\sqrt{\omega_i}\,x_i)_i$.
- For each $n$,
$$\mathrm{Op}_n=E\circ T_n\circ F=S^{-1}T_nS,$$
a $\mathbb C$-linear map of the Euclidean space $\mathbb C^H$ into itself. Explicitly,
$$(\mathrm{Op}_nx)_i=\frac{1}{\sqrt{\omega_i}}\sum_jT_n[i,j]\sqrt{\omega_j}\,x_j.$$

**Statement.** Let $x\in\mathbb C^H$ be any vector, possibly $x=0$.

*Hypothesis.* For every prime $\ell$ with $\gcd(\ell,p)=1$ (that is, $\ell\neq p$), there exists $c\in\mathbb C$, which may depend on $\ell$, such that $\mathrm{Op}_\ell\,x=c\,x$.

*Conclusion.* For every $n\in\mathbb N$ with $n>0$ and $\gcd(n,p)=1$ (that is, $p\nmid n$), there exists $c\in\mathbb C$, which may depend on $n$, such that
$$\mathrm{Op}_n\,x=c\,x.$$

Remarks on scope:

- Neither hypothesis nor conclusion says anything about $\mathrm{Op}_p$, or about any $n$ divisible by $p$.
- $n=0$ is excluded.
- For $x=0$ both sides hold trivially with any $c$.
- $n=1$ is included; there $\mathrm{Op}_1$ is the identity.
- Because $S$ is invertible, $\mathrm{Op}_nx=cx$ is the same as $T_n(Sx)=c\,(Sx)$.
- If $H=0$, everything is trivial.

---

## `RH.BrandtTower.prime_pow_norm_bound`

**Setting.** As above.

**Auxiliary definitions.** $E(v)=(v_i/\sqrt{\omega_i})_i$ lies in the Euclidean space $\mathbb C^H$, whose norm is $\|x\|=\big(\sum_i|x_i|^2\big)^{1/2}$. Hence
$$\|E(v)\|=\Big(\sum_i|v_i|^2/\omega_i\Big)^{1/2}.$$

**Statement.** Let:

- $\ell\in\mathbb N$ (implicit) be prime with $\gcd(\ell,p)=1$, that is, $\ell\ne p$;
- $w\in\mathbb C^H$ satisfy $\langle\mathbf 1,w\rangle=0$, that is, $\sum_iw_i/\omega_i=0$;
- $k\in\mathbb N$, with $k=0$ allowed.

Then
$$\big\|E(T_{\ell^k}w)\big\|\;\le\;(k+1)\,\big(\sqrt\ell\big)^k\,\big\|E(w)\big\|,$$
that is,
$$\Big(\sum_i\frac{|(T_{\ell^k}w)_i|^2}{\omega_i}\Big)^{1/2}\le(k+1)\,\ell^{k/2}\Big(\sum_i\frac{|w_i|^2}{\omega_i}\Big)^{1/2}.$$

Degenerate cases:

- $k=0$ reads $\|E(w)\|\le\|E(w)\|$, because $T_1=I$.
- $w=0$ satisfies the hypothesis and gives $0\le0$.
- If $H=0$, both sides are $0$.

---

## `RH.BrandtTower.cusp_norm_bound`

**Setting.** As above.

**Auxiliary definitions.**

- $E(v)=(v_i/\sqrt{\omega_i})_i$, with Euclidean norm $\|E(v)\|=\big(\sum_i|v_i|^2/\omega_i\big)^{1/2}$.
- $d(n)$ is the number of positive divisors of $n$.

**Statement.** Let:

- $n\in\mathbb N$ satisfy $n>0$ and $\gcd(n,p)=1$, that is, $p\nmid n$;
- $w\in\mathbb C^H$ satisfy $\langle\mathbf 1,w\rangle=0$, that is, $\sum_iw_i/\omega_i=0$.

Then
$$\big\|E(T_nw)\big\|\;\le\;d(n)\,\sqrt n\;\big\|E(w)\big\|.$$

Degenerate cases:

- $n=0$ is excluded by hypothesis. Note that $d(0)=0$ in this convention, because the divisor set of $0$ is taken to be empty.
- $n=1$ reads $\|E(w)\|\le\|E(w)\|$.
- $n$ divisible by $p$ is not covered.
- $w=0$ and $H=0$ are trivial.

---

## `RH.BrandtTower.cusp_bound_full`

**Setting.** As above. $d(n)$ is the number of positive divisors of $n$.

**Statement.** Let:

- $n\in\mathbb N$ satisfy $n>0$. **No** coprimality with $p$ is assumed, so multiples of $p$, including $n=p$ and $n=p^2$, are covered;
- $w\in\mathbb C^H$ satisfy $\langle\mathbf 1,w\rangle=0$, that is, $\sum_iw_i/\omega_i=0$.

Then
$$\big|\langle w,\;T_nw\rangle\big|\;\le\;d(n)\,\sqrt n\;\operatorname{Re}\langle w,w\rangle,$$
where:

- the left side is the complex modulus of $\sum_i\overline{w_i}(T_nw)_i/\omega_i$;
- $\operatorname{Re}\langle w,w\rangle=\sum_i|w_i|^2/\omega_i$.

Degenerate cases:

- $n=0$ is excluded.
- $w=0$ and $H=0$ give $0\le0$.

---

## `RH.BrandtTower.exists_cusp_spectral_data_full`

**Setting.** As above. $d(n)$ is the number of positive divisors of $n$.

**Statement.** Assume:

- $H>0$;
- $P\in\mathbb C^H$ satisfies $\langle\mathbf 1,P\rangle=0$, that is, $\sum_iP_i/\omega_i=0$.

Then there exist:

- a natural number $m$, with $m=0$ allowed;
- reals $w_0,\dots,w_{m-1}$;
- for each $f<m$, a real sequence $\lambda_f(n)$, $n\in\mathbb N$,

such that all five of the following hold.

- (a) $w_f\ge0$ for every $f$.
- (b) $\displaystyle\sum_{f<m}w_f=\operatorname{Re}\langle P,P\rangle=\sum_i|P_i|^2/\omega_i$.
- (c) $\lambda_f(1)=1$ for every $f$.
- (d) For every $f$ and every $n>0$: $|\lambda_f(n)|\le d(n)\sqrt n$.
- (e) For every $n>0$, with **no** coprimality to $p$ required:
$$\langle P,\;T_nP\rangle=\sum_{f<m}w_f\,\lambda_f(n),$$
an equality of complex numbers in which the right side is real.

Scope and degenerate cases:

- $\lambda_f(0)$ is unconstrained.
- No relation between $\lambda_f$ and any eigenvector or operator is asserted beyond (e).
- At $n=1$, (c) and (e) give $\langle P,P\rangle=\sum_fw_f$, which is consistent with (b).
- $P=0$ satisfies the hypotheses, and then $m=0$ (empty sums) is admissible.

---

## `RH.BrandtTower.exists_level_full`

**Setting.** As above. $d(n)$ is the number of positive divisors of $n$, with $d(0)=0$ because the divisor set of $0$ is empty.

**Level.** A *Level* $L$ consists of:

- a finite index type $\iota$ (any finite type, possibly empty a priori);
- reals $w_f\ge0$ for $f\in\iota$, with $\sum_{f\in\iota}w_f=6$. This forces $\iota$ to be nonempty;
- real sequences $\lambda_f(n)$, $n\in\mathbb N$, with $\lambda_f(1)=1$;
- for **all** $n\in\mathbb N$, including $n=0$: $|\lambda_f(n)|\le d(n)\sqrt n$. At $n=0$ the right side is $0\cdot0=0$, so every Level has $\lambda_f(0)=0$.

The coefficients of $L$ are the complex numbers
$$S_L(n)=\sum_{f\in\iota}w_f\,\lambda_f(n).$$

**Statement.** Assume:

- $H>0$;
- $P\in\mathbb C^H$ satisfies $\langle\mathbf 1,P\rangle=0$, that is, $\sum_iP_i/\omega_i=0$;
- $\operatorname{Re}\langle P,P\rangle=\sum_i|P_i|^2/\omega_i=6$.

Then there exists a Level $L$ such that both of the following hold.

- $S_L(0)=0$. This conjunct already follows from the Level axioms, since every Level has $\lambda_f(0)=0$.
- For every $n>0$, with **no** coprimality to $p$ required:
$$S_L(n)=\langle P,\;T_nP\rangle=\sum_i\overline{P_i}\,(T_nP)_i\,\omega_i^{-1}.$$

Nothing else ties $L$ to $B$: the index set, weights and $\lambda_f$ are not required to have any further relation to $B$, $P$ or the $T_n$.
