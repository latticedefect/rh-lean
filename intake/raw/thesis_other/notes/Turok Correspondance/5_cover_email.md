# Cover email — draft v0.2 (2026-09-03; to be sent from tblackburn7@gmail.com, in the existing thread)

**To:** Neil Turok; cc Franz Herzog, Latham Boyle (and the 2608.12210 authors as on the thread)
**Subject:** Re: [the thread] — the write-up, framed inside your work, with forty-six notebooks

Neil, Franz, Latham —

As promised, the write-up. It is framed inside your programme: §0 is your chain as I read it from the fifteen papers,
and everything after it is one finite object on which five of your structures — the four-derivative φ⁴ field, the
Ward identity, the Born rule, the Krein space, and the gravitational entropy — are five readings of one identity,
with the CPT mirror and the dimension-zero count riding on it, and with the arithmetic keeping them apart where
you keep them apart. Every claim carries a tier: theorem (a composition of published
theorems), computation (Sage, receipt attached), or identification (a reading of ours). The readings are marked as
readings; the honest-status section (§9) is in the words of our own source.

What is new since August, in one line each:

- Your two-sheeted scale factor is an elliptic curve with `j = 256(x − 3)³/(x − 4)` in your own parameter
  `x = (3κ)²/(λr)`; the flat universe is the lemniscatic curve (your `C` and `D` are its periods) and it reduces
  mod 167 to one of the two special cells of the operator; `x = 3` is the other (§4; notebooks 02, 03, 06).
- Latham: the `E₈ → H₄` fold is unique among the 35 commuting pairings of the simple reflections, and it is your
  Fig. 4; its Coxeter element is an `E₈` Coxeter element; your Lehmer number and your App. B polynomial come out
  of the `T_{2,3,7}` Cartan matrix exactly (§6; notebook 04).
- The involution that swaps the sheets and the parity that keeps probabilities positive are independent on the
  operator, by a two-way table; the golden pair is the only place both act (§2; notebook 05).
- Your `(12, 48, 36, 0)` recomputed from your printed coefficients, and the two computation-grade faces of 36 on
  our side (§3; notebook 01).
- A candidate for your gravitational-Ward-identity ask — Perelman/Münch monotonicity via Deligne — offered as the
  thing to shoot at, with its honest boundary stated (§7).
- The double copy, which appears in none of your fifteen papers and sits exactly on your §5 sentence and your
  Galileon question, with the (DF)² and Yang–Mills-origin-of-symmetries literature attached (§7b).
- The cascade — the cell at 8, 16, 24 against your II₉,₁, II₁₇,₁ and Conway's II₂₅,₁, whose fundamental roots are the
  Leech lattice (§5b).
- What the operator computes — the gauge group, α in three layers with every input printed, the Lagrangian at the
  level of structure, the spectrum with its inputs — beside the honest count of discrete choices (§8b).
- Your UV fixed point against our IR one, the two rates on one graph (Ricci freezing vs heat thermalising) as the
  Boltzmann side of the entropy — a race the geometry wins at every level of the tower, at a rate that is a
  theorem with a limit — and Bekenstein as a Boltzmann count rather than a Shannon entropy (§7c).
- The bang: your mirror through `a = 0` against our floor before it — the seven negative-Krein modes that never
  condense, the Deligne curvature cap, and the Galois swap of the golden pair as the arithmetic face of the sheet
  exchange (§4b).
- Two of your cosmological predictions against ours — the neutrino sum, where we agree, and the tensor-to-scalar
  ratio, where we disagree at the current bound (§8b) — and Latham's fold as the splitting of primes in `ℚ(√5)` (§6b).
- The singularity as a boundary: your free boundary beside Blacker–Hartnoll's banner, which puts data on the future
  and past singularities with Hamilton–Jacobi in each — the same kind of object as yours — and the graph as the third
  answer (§4c).
- Three generations by a second route: your anomaly conditions force 48 Weyl fermions; our class-number gaps
  `2, 8, 14` exhaust `G₂ ⊂ Spin(7) ⊂ Spin(8)`, and a fourth would need the whole rotation algebra (§3).
- One bridge that runs from Hartnoll through our object to yours: his interior/exterior phase matrix has our golden
  pair as its eigenvalue at exactly the pentagonal angles, and that pair is the sector your sheet swap acts on (§4c).
- Christoph: the flow gives our object a boundary, and the dimension-zero sector does not feel it while the massless
  mode does — a statement your boundary-CFT machinery could check or refute (§3).
- Twenty-six questions back to you (§10); the first four are the ones I would most like answered, and question 11
  (the double copy) is the one I think could matter to you.

Attachments: `4_writeup_for_turok.md` (the note), `notebooks/` (forty-six Sage scripts, `01`–`46`, with their saved
outputs in `_out/`; `sage NN_name.sage` reproduces each; `7_verification_ledger.md` maps every claim to its notebook). The repository is open to you if you want anything
behind the receipts.

Two things to say plainly. The coupling constants and the spectrum are in §8b with every input printed, including the
one that is least derived — a base-240 digit scheme whose eight defining integers are chosen by rules we have not
closed — and the note says which digits CODATA actually tests. And the continuum limit of the gravitational sector is
open on our side, which §9 says in our own words.

Thank you again for the reply and for the room to share "a little craziness". Shoot at §7 first.

Tom

---

*Send-day checklist (from the plan): re-run all six notebooks and diff `_out/` against the attached; eye-check every
quoted equation of theirs against the paper page; tier pass on §§2–8; cold read against the README "never" list and
`scratch/_global/retractions.md`; log the send in `00_thread_*.md`.*
