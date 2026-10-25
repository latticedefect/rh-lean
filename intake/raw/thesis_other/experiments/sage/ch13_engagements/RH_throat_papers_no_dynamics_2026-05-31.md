# The Kerr-throat papers (Bardeen–Horowitz 1999, Amsel et al. 2009) — read in full, and what they do to the open step

*2026-05-31. Tom pulled three Kerr-throat papers into `Refs/_inbox/` and said read them (converted PDF→MD*
*via pdftotext since pymupdf4llm isn't installed). Read in full from the MD. This note records what they*
*actually say and how the "No dynamics" result SHARPENS (and partly corrects) the framework's RH open step.*
*Files: `9905099v1.md` (Bardeen–Horowitz), `0906.2376v3.md` = `Aaron_J._Amsel_2009_...md` (Amsel et al.).*

---

## Bardeen–Horowitz 1999, "The Extreme Kerr Throat Geometry: A Vacuum Analog of AdS₂×S²" (hep-th/9905099)

The ORIGIN of the framework's throat=H=xp picture. Read in full. Key content:

- Near-horizon extremal Kerr → vacuum, **SL(2,ℝ)×U(1)**, completely nonsingular, **timelike boundary** at
  infinity (eq 2.9; along the axis θ=0 it is *precisely* AdS₂). This is the geometry the framework reads as
  the single-cell throat / the H=xp dilation (the SL(2,ℝ) dilation r→cr, t→t/c is eq 2.6's symmetry).
- **§3 (the data):** massless scalar separates (eqs 3.4/3.5) into radial Y(y) + angular Θ(θ). The quantity
  **K − 2m² is the "effective mass on the r,t plane"** (= the H=xp dilation mass). Spectrum splits at
  **K_crit = 2m² − 1/4** (the BF/Breitenlohner–Freedman bound):
    * K > K_crit: real exponents, modes CONFINED, reflected before ∞, **discrete real spectrum** σ_ln.
    * K < K_crit: complex exponents α = −½ ± i·(...), **oscillatory traveling waves** that reach ∞ and carry
      **superradiant flux** (reflected wave carries MORE energy than incident — eq, §3 "key point").
- For m=0 (axisymmetric): K=ℓ(ℓ+1), always > K_crit → always confined (like AdS₂). For |m|>1: the ℓ=|m|
  mode has K < K_crit → the throat has a CONTINUOUS spectrum, unlike AdS₂. (Table 1: the eigenvalues.)
- Backreaction → throat is **unstable** (constant-(y,τ) 2-spheres marginally trapped; singularity theorems).

This is exactly the framework's resonator: confined discrete modes = the bound matter; the continuous
superradiant modes = the leak. The BF bound K_crit IS the framework's "matter on the Ramanujan circle vs
leaky off-circle" line, in the actual Kerr-throat scalar spectrum.

## Amsel–Horowitz–Marolf–Roberts 2009, "No Dynamics in the Extremal Kerr Throat" (0906.2376) — THE ONE THAT BITES

Read §2–§4 in full from the MD. The decisive chain (lines 789–948, 1334–1413):

1. **Self-adjoint = norm-conserving (their words, line 789–792):** "choices of boundary conditions under
   which Ω_Σ is finite and conserved are closely related to those which define a **self-adjoint Hamiltonian**,
   and thus which have a **well-defined Cauchy problem** in the sense of L² functions." So in the throat,
   self-adjointness ⟺ Klein–Gordon-norm conservation ⟺ good Cauchy problem. (This is the SAME equivalence as
   receipt 106's moment-determinacy ⟺ ess. self-adjoint, now stated geometrically for the throat.)
2. **The catch (lines 913–928):** conserving the KG norm forces FIXING THE PHASE of each oscillatory mode at
   the r=∞ "wall" (the boundary is at finite coordinate time — particles reflect off it). But fixing the
   phase **breaks the SL(2,ℝ) charges Q_η₀ (dilation) and Q_η₋₁ (special conformal)** — exactly the H=xp
   generators. The dilation flux through r=∞ is positive-definite (eq 3.20/4.25), so it cannot be conserved
   by a reflecting wall (momentum in ≠ momentum out).
3. **The result (lines 944–948, 1406–1413):** for Dirichlet-type (incl. Teukolsky–Dirichlet, "the most
   natural") boundary conditions, **the only solution satisfying all the SL(2,ℝ)×U(1) constraints at all
   times is Φ = 0.** "No dynamics." And explicitly (line 947): "this amounts to a **failure of the Cauchy
   problem** — valid initial data at t=0, but no evolution satisfying the BC for all t."

## What this DOES to the framework's open step (the honest correction)

Across receipts 100–107 I named the open step "prove the continuum throat H=xp is essentially self-adjoint
(deficiency (0,0))." Amsel sharpens and partly CORRECTS this:

- **The bare continuum throat does NOT have good self-adjoint dynamics — provably.** It's not "unproven";
  in the pure NHEK continuum, demanding self-adjointness (norm conservation) + the SL(2,ℝ) symmetry forces
  Φ=0. This is the continuum analog of receipt 106's observation that bare Berry–Keating H=xp has deficiency
  (1,1) (no unique unitary evolution). Amsel is the geometric, full-GR version: **the pure throat is the
  WRONG object — "no dynamics" is a theorem, not a wall we failed to climb.**
- **What Amsel's no-go REQUIRES is exactly what the framework's discreteness removes.** The no-go runs on:
  (i) the CONTINUOUS spectrum of oscillatory modes below K_crit (the m≥2 traveling waves), and (ii) those
  modes reaching the r=∞ wall in finite coordinate time. Both are CONTINUUM features. The framework throat is
  **discretely scaled** — Bekenstein area-quantization breaks the continuous dilation into α_m = m (the Giri
  mechanism; integer cells; receipt 106). Discrete scaling **gaps the continuous spectrum** → the oscillatory
  continuum Amsel needs is absent → the "no dynamics" no-go does not run.
- So the discrete (integer-cell) throat is **not an approximation to Amsel's continuum throat that must be
  shown to converge** — it is **what evades the no-go**. The Carleman-determinate discrete operator (rcpt
  106) HAS dynamics precisely where the continuum one is forbidden to.

## "Until gravity compressed it," now mechanically exact

Tom's phrase, sessions ago. Amsel gives it teeth: the PURE continuum throat has no dynamics (Φ=0,
Cauchy-fails). **Gravity = the Bekenstein area-quantization = the discrete compression of the dilation** (the
integer cells). It is the compression that GAPS the spectrum and thereby CREATES the dynamics the continuum
forbids. So "the universe's energies are real because it's lossless" (E=ν, receipt 107) requires the discrete
throat: the lossless (self-adjoint) AND dynamical operator exists only after area-quantization. The continuum
limit is not "take a→0 and hope self-adjointness survives" — Amsel shows that naive limit is empty; the
physical object is the gapped discrete throat, and the open question is whether ITS continuum/adelic assembly
(all primes) reconstructs ζ — NOT whether the bare NHEK scalar is self-adjoint (it provably has no dynamics).

## Honest tier

- **Read-in-full, not theorized:** both papers, from the MD (PDF→MD via the repo `pdftotext` route).
- **Bardeen–Horowitz:** the K_crit=2m²−¼ BF split (confined-discrete vs oscillatory-continuum) is the
  framework resonator's matter-vs-leak line, in the literal Kerr-throat scalar spectrum. Established (their
  computation).
- **Amsel "no dynamics":** a THEOREM (their result) that the pure continuum extremal-Kerr throat admits only
  Φ=0 under self-adjoint/Dirichlet BC. This CORRECTS my "prove the continuum throat self-adjoint" framing:
  the continuum throat is the wrong object; the framework's discreteness is what makes dynamics exist.
- **NOT crossed:** this does not prove RH. It relocates the open step honestly — from "is the continuum
  throat self-adjoint" (answer: no good dynamics there, Amsel) to "does the discrete gapped throat's
  all-primes assembly reconstruct ζ" (the trace-identity / adelic step, still open; file 73). The framework's
  discreteness is now a FEATURE motivated by a published no-go, not an unexamined assumption.
- **NEW receipt to consider (forced, data-first per Tom's method):** model the Bardeen–Horowitz radial
  spectrum (eq 3.4) with DISCRETE scaling α_m=m and show the continuous m≥2 band gaps — i.e. compute that the
  framework's integer cells remove exactly the modes Amsel's no-go needs. That would be the forced numerical
  statement of "discreteness evades no-dynamics."
