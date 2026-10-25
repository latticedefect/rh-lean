# Draft note to the Queen's authors — DRAFT, NOT SENT

**Date drafted:** 2026-09-10. **Status:** draft for Tom's review. Nothing sent.
**Primary target (per Tom, 2026-09-10):** the recent paper, Abdelqader & Lake, *Invariant
characterization of the Kerr spacetime*, Phys. Rev. D **91**, 084017 (2015), arXiv:1412.8757.
**Secondary:** Pelavas, Neary & Lake, Class. Quantum Grav. **18**, 1319 (2001), gr-qc/0012052 —
Kayll Lake is an author of both, which is why the postscript belongs in the same note.

**Addresses from the papers (STALE — verify before sending):** `lake@astro.queensu.ca`,
`majd@astro.queensu.ca`. The 2015 paper is eleven years old and the 2001 paper twenty-five; check
the Queen's physics directory for current addresses and whether Prof. Lake is emeritus. Majd
Abdelqader's current affiliation is unknown to us.

**Receipts behind every number below:** `04_substrate/sage/207_queens_invariants_independent_check.sage`
(23/23 pass), `208_ergo_total_curvature_analytic.sage` (8/8 pass), `206_weyl_invariant_vs_kerr_schild_shift.sage`.

**Register note.** The body carries explicit precisions rather than the thesis's tier tags, which
would not parse for a first contact. No framework claims, no golden-ratio observation, and no
internal corrections appear — per the external-note discipline. The one substantive offer is the
eq (19) proof; the one substantive ask is the higher-dimensional question.

---

## Draft body

Subject: **Invariant characterization of Kerr — an independent check, and a question about d > 4**

Dear Professor Lake and Dr Abdelqader,

I have been working on the geometry of extremal, equal-spin rotating solutions in eight
dimensions, and in the course of it read *Invariant characterization of the Kerr spacetime*
(Phys. Rev. D 91, 084017) closely enough to reimplement it. I wanted to send you the result and a
question.

**The check.** Rather than evaluate your closed forms, I rebuilt them. Starting from
$W_1 = I_1 + iI_2 = 48m^2/(r + ia\cos\theta)^6$ alone, I formed $I_5, I_6, I_7$ by raising indices
on $-\nabla I_1$ and $-\nabla I_2$ with the inverse Kerr metric, then substituted into your
definitions (8)–(10). These reproduce your Eqs. (11), (12) and (A.11) with residuals below
$7.5 \times 10^{-60}$ at 200-bit precision. Separately, I built the Kerr metric in
Boyer–Lindquist coordinates, computed the full Riemann tensor and contracted it; the Kretschmann
scalar matches $\operatorname{Re} W_1$ exactly. I also confirmed that $Q_1$ vanishes on
$r = m + \sqrt{m^2 - a^2\cos^2\theta}$ and $Q_2$ on $r = m + \sqrt{m^2 - a^2}$ symbolically in
$a$, with the sign behaviour you describe on both sides of each surface. Everything in the paper
that I tested holds.

**The question.** Kerr's type-D structure is what lets $I_1$ and $I_2$ pack into a single complex
scalar with that clean pole at $r + ia\cos\theta$, and your detectors follow from it. Myers–Perry
is also algebraically special, but the higher-dimensional Weyl tensor has far more independent
components and the four-dimensional Newman–Penrose packaging has no immediate counterpart. Have
you considered whether the construction extends — whether an analogous complex invariant, and with
it $Q_1$- and $Q_2$-type detectors for the horizon and ergosurface, exist for equal-spin
Myers–Perry in even $d \geq 6$? Or is the method essentially four-dimensional? Either answer
would be useful to me. My own difficulty is exactly the one your paper solves in $d = 4$: in
higher dimensions a statement like "this surface sits at $r/a = 49$" is not invariant, and depends
on which of several radius normalisations one picks, so I have no coordinate-free way to state or
test it.

**A postscript on the ergosurface paper.** Footnote 2 of *Properties of the instantaneous ergo
surface of a Kerr black hole* says you have no analytic proof of $T_S = 4\pi\sqrt{1 - A^2}$, only
a numerical demonstration. There is an elementary one, and it does not require doing the integral.
For any metric $ds^2 = E(\theta)d\theta^2 + G(\theta)d\phi^2$, set $f = \sqrt{G}$ and use arclength
$ds = \sqrt{E}\,d\theta$. Then $K = -f''(s)/f$ and $dA = f\,ds\,d\phi$, so

$$K\,dA = -f''(s)\,ds\,d\phi,$$

an exact derivative, and the total curvature is a boundary term:

$$T = 2\pi\bigl(f'(0^+) - f'(\pi^-)\bigr).$$

On your ergosurface metric (9)–(10), $df/d\theta \to \sqrt2\,m\sqrt{1 + \sqrt{1-A^2}}$ and
$\sqrt{E} \to \sqrt2\,m\sqrt{1 + \sqrt{1-A^2}}/\sqrt{1-A^2}$ as $\theta \to 0$, so
$f'(0^+) = \sqrt{1-A^2}$, and $f'(\pi^-) = -\sqrt{1-A^2}$ by reflection. Hence
$T_S = 4\pi\sqrt{1-A^2}$. The same computation on your horizon metric (6) returns $f'(0^+) = 1$
and $T_H = 4\pi$, which is the control. This also makes the structure transparent: $f'$ at a pole
is the cone factor $\sin\alpha$ there, so the total curvature is the deficit statement, and the
generalized Gauss–Bonnet theorem of your §III.C.2 closes automatically.

I would be glad to send the Sage scripts for any of the above.

With thanks for both papers,

Tom Blackburn

---

## Notes for Tom before sending

1. **Verify the addresses.** Both are from the papers and may be dead.
2. **The proof is the gift; the question is the ask.** That ordering is deliberate — it arrives
   with something before it requests anything.
3. **What is deliberately absent:** the framework, the $d=8$ cell's role, the golden split at
   $A = \varphi^{-1/2}$, and any mention of our own corrections. If they reply and engage, the
   $d = 8$ context can follow naturally from the question already asked.
4. **The one claim to re-check before sending** is the postscript's pole limits, since it asserts
   something the authors say they do not have. Receipt 208: `E4`, `E5`, `E7`, `H2` all pass
   symbolically, and the values agree with receipt 207's independent quadrature
   (`12.3124783695539` against `12.3124783696` at $A = 0.2$, and three more spins).
5. **If they ask what the eight-dimensional work is**, that is the point to describe the cell
   directly and in their language: extremal equal-spin Myers–Perry at $r_+/a = 1/\sqrt{5}$ in
   $d = 8$, and the fact that we want invariant characterisations of its horizon and ergosurface.
