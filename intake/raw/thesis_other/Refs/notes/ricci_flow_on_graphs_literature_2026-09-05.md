# Ricci flow on graphs — literature check, 2026-09-05 (abstracts read via arXiv; full papers NOT read)

Read for Swing D (a monotone quantity along the framework's normalised Ollivier–Ricci flow). Abstract-level only; nothing below is
cited as a full read.

- **Münch & Wojciechowski**, "Ollivier Ricci curvature for general graph Laplacians: heat equation, Laplacian comparison, non-explosion
  and diameter bounds", arXiv:1712.00875, Adv. Math. 356 (2019). Abstract: extends Ollivier curvature to general weighted graphs, gives a
  Laplacian representation, proves "a lower bound on the Ollivier curvature is equivalent to a certain Lipschitz decay of solutions to the
  heat equation" (discrete Renesse–Sturm), Laplacian comparison, non-explosion, diameter bounds. **No Ricci flow of edge weights; no
  W-entropy / Perelman-type functional.** The thesis's citation "Münch 2017 Theorem 1.3: W-entropy monotone along the discrete
  Ollivier–Ricci flow" (`ContinuumLimit.lean`, Ch4 §4.6.6, Ch15) is not supported by this paper's abstract.
- **Bauer, Horn, Lin, Lippner, Mangoubi, Yau**, "Li-Yau inequality on graphs", arXiv:1306.2561 (JDG 2015). Li–Yau gradient estimate for
  the heat kernel under a curvature-dimension condition CDE (non-negative curvature); Harnack; heat-kernel bounds. **No W-functional; heat
  equation on a fixed graph; hypothesis is a curvature bound, not a spectral gap.**
- **Münch**, "Li-Yau inequality on finite graphs via non-linear curvature dimension conditions", arXiv:1412.3340. Logarithmic Li–Yau
  under CDE'(n,0); Ricci-flat graphs have non-negative curvature in this sense. **No flow, no W-entropy.**
- **Bai, Lin, Lu, Wang, Yau**, "Ollivier Ricci-flow on weighted graphs", arXiv:2010.01802 (Amer. J. Math.). Existence and uniqueness for a
  continuous-time normalised Ricci flow with Ollivier–Lin–Lu–Yau curvature; convergence proved for finite star graphs with ≥ 3 leaves (to
  the constant-weighted star); path graphs displayed. **General convergence and any Lyapunov functional: not in the abstract (open).**
- **Bai, Hua, Lin, Liu**, "On the Ricci flow on trees", arXiv:2509.22140. Continuous-time LLY Ricci flow on finite trees; convergence to
  zero curvature with positive normalised weights only for caterpillar trees; pendant edges have distinguished dynamics.
- **Lin, Lu, Yau**, "Ricci-flat graphs with girth at least five", arXiv:1301.0102. Ricci-flat (LLY curvature, unweighted) connected graphs
  of girth ≥ 5: the infinite path, C_n (n ≥ 6), the dodecahedral graph, the Petersen graph, the half-dodecahedral graph. (Petersen has
  b₁ = 6 and is Ricci-flat — so the framework's "flat iff b₁ ≤ 3" criterion is specific to the isogeny graphs / the framework's flow, not
  a general graph theorem.)

Status of the framework's flow against this literature: our exact map is the discrete-time normalised flow with 0-idleness Ollivier
curvature and the *ambient* graph distance held fixed; Lemma A (fixed points ⟺ constant curvature), Lemma B (relative death), Lemma L
(leaf bridges), the local contraction ρ = 0.9936, the 70/70 cycle-rank criterion and the 51/51 leaf law are ours (Ch4 §4.6.7); a monotone
functional along the weight flow is not known to us or, from the abstracts, to the literature.
