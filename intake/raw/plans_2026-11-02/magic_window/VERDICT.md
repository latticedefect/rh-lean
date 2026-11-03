# VERDICT: magic window, Viazovska's Lean mechanism against `HodgeRealisation.weil_eq` (2026-11-02)

Tom: "lets go for it", "why not read the lean", "and the proof is looking for", "go". Numerics only (`/usr/bin/python3 -I
kernel_test.py`, output `kernel_test_out.txt`; uses `../magic_weil/magic_core.py` for phi0, psiI). Nothing outside this folder.

**What the Lean does** (ported SpherePacking Dim8, `2a2ac184`): `gRadial_eq_integral_A`: for u > 2,
g(u) = (pi/2160) sin^2(pi u/2) Int_0^inf A(t) e^{-pi u t} dt; `A_neg`: A(t) < 0 for t > 0, from `Delta_imag_axis_pos` and
`FG_inequality_1`. **What the proof needs** (`Def_RH_HodgeRealisation.lean:46`): on photon-free windows,
weilForm x g = -B(Ug, Ug), with B <= 0 off the photon.

**Candidate in the Lean's shape:** U h(t) = Int h(x) e^{-pi t e^x} e^{x/4} dx (the window's Laplace data on the imaginary axis),
B = -Int K(t)(.)^2 dt with K > 0 (then `symm` and `HodgeHyp` are free). Exact: Q_K(h) = Int Int h(x)h(y) e^{(x+y)/4}
Ktilde(pi(e^x+e^y)) dx dy, Ktilde = Laplace(K). The Weil form is a convolution form, so Q_K can equal it only if Q_K is
translation invariant, which forces K(t) ~ t^{-1/2} and gives w(x) = Gamma(1/2) pi^{-1/2} (2 cosh(x/2))^{-1/2}.

**Numbers:**
* power kernel t^{-1/2}: translation ratios 1.0000 at shifts -1, -0.5, 0.5, 1; two-point values match the closed form to 4 digits
  (0.70698 vs 0.70711, 0.68609 vs 0.68620, 0.62139 vs 0.62145). This is the throat kernel 1/sqrt(cosh): the template's
  "throat lift" is exact, and it is the Gamma factor.
* generic positive kernel e^{-t} t^{-1/2}: ratios 0.90 .. 1.05, not a convolution form.
* Viazovska's -A(t) (A < 0 confirmed at 9 points, A ~ e^{2 pi t}; windows at x > log 2 so the Laplace data converge, as in the
  Lean's u > 2): ratios 0.12, 3.4e-3, 6.0e-5, 1.1e-7 under shifts 0.2 .. 1.2. Not a convolution form by 7 orders.

**Verdict:** a positive kernel diagonal on the imaginary axis, with Laplace data as U, reproduces exactly the Gamma-factor
(throat) kernel and nothing else; Viazovska's A gives a non-convolution form, so it cannot be `weil_eq`. The Weil form's
archimedean multiplier is Re psi (Gamma'/Gamma), not |Gamma|^2, and its prime part sits at x - y = log n, i.e. off the
diagonal of the axis at t' = n t (Hecke). Same Lam vs Lam'/Lam split as `fold_test_v2`, now in the Lean's own shape.
**Not tested:** two-variable kernels K(t, t') on the axis (Hecke correspondences t' = n t), which is where the prime part would
have to live; positivity of such a kernel is not the one-variable Delta(it) > 0 argument.
