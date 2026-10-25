# Email to M. Ram Murty — DRAFT v1 (Claude, 2026-07-02; Tom edits and sends)

**BEFORE SENDING: verify Murty's current Queen's address (mathstat.queensu.ca directory).
Verify the 70-prime range (23–397) and the three branch conditions against
`sage/_out/72_level_tower/` one more time. Tom's read-through of the full paper first.**

**To:** M. Ram Murty (Queen's University, Department of Mathematics and Statistics)
**Subject:** Your effective equidistribution, running on Brandt matrices — and a class-number identity that fell out

Dear Professor Murty,

Your effective version of Serre's equidistribution (with Sinha, JNT 2009) has been the
workhorse of a computation I've been running for months, and it produced something I'd
value your eyes on.

I've been computing with the Brandt matrices B_q(p) — the full tower, 70 primes,
23 ≤ p ≤ 397 — as concrete Hecke operators, tracking not just the eigenvalue
distributions your theorem governs but the integral lattice structure underneath
(the rank-4 Hom-lattices between ideal classes). Two things came out exactly, at
every level, no exceptions:

**1. The Atkin–Lehner trace is the class number, in three residue branches:**
trace W_p = h(−p) for p ≡ 7 (mod 8); 2h(−p) for p ≡ 3 (mod 8); h(−4p)/2 for
p ≡ 1 (mod 4). Verified 70/70. I recognize the shape as Eichler–Deuring, but I have
not found this three-branch Atkin–Lehner form stated in the literature — is it known?

**2. The Brandt entries are theta shell counts:** B_n(p)_{ij} = r_{ij}(n)/(2w_j)
exactly (225/225 entries at p = 167 for n ∈ {2,3,5,7,11,13}), where r_{ij} counts
lattice vectors of normalized norm n in the Hom-lattice — and Poisson duality on
those same lattices acts as the Fricke involution (dual(L_ij) ≅ L_{π(i),j}, verified
as global isometries). The functional equation as lattice duality, on the operator's
own lattices.

These sit inside a larger architecture: a spectral formulation in which the per-level
structure (self-adjointness in the Eichler pairing, the Ramanujan circle as the PSD
boundary of the Frobenius degree form) is carried toward ζ via a dilation-invariant
theta sector, with exactly one statement left open — a deficiency-index condition on
a weighted half-line operator. I've machine-verified the deductive chain in Lean 4:
`#print axioms` on the final theorem returns the standard axioms plus that ONE named
statement, everything else kernel-checked. The full paper states honest tiers
throughout, including its own refuted predictions.

Two questions:

1. Is the three-branch Atkin–Lehner/class-number law above a known corollary of
   Eichler's trace formula in this exact form, or worth writing up on its own?
2. Your equidistribution controls the cuspidal spectrum ensemble-wise; have you or
   your students considered the *lattice-level* rigidity along the tower — the
   constancy of det(Gram) = p²/16 across all Hom-lattices at every level — as a
   structural companion to the spectral statement?

Everything is reproducible: SageMath scripts with JSON receipts for every claim
(one self-contained certificate runs 29 checks on the central object in one pass),
and the Lean tree builds from source. Happy to send any or all of it if this is
of interest.

I should be upfront: I'm not in academia — I live in Toronto and run an analytics
firm. I trained at Queen's (chemistry — Snieckus, Crudden, and Axel Becke's quantum
courses), which is part of why I'm writing to you first.

Best regards,
Tom Blackburn

---

## Notes for Tom (not part of the email)

- **Structure mirrors your Turok/Hartnoll playbook**: their work first, a concrete
  gem (the class-number law — checkable by him in an afternoon), the architecture in
  one paragraph without cosmology, TWO genuine questions he can answer from expertise,
  scripts offered not attached, honest self-intro WITHOUT self-deprecation, Queen's
  connection as the closer (his own campus).
- **What's deliberately NOT in it**: RH claimed (it is not claimed — "one statement
  left open" is the exact truth), the physics framework, φ, the crystal, the constants.
  He pulls the thread; the paper is the reveal.
- **Question 1 is real bait**: if the three-branch form IS known, he'll cite it in one
  line (useful!); if it's NOT, he may want it written up — a co-authorable note and
  the door opens.
- **The Lean paragraph is the credibility anchor** — formalization is unimpeachable
  and signals seriousness without any claim inflation.
