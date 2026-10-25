# De-quantization has a sector split: rigidity forces matter self-adjointness, not the photon/ζ spine

*2026-05-31. Tom's thread: "does the integer-rigidity (Planck-quantized cells) force the continuum*
*self-adjointness — does the multiple-counting survive de-quantization?" Mined from THESIS_COMPREHENSIVE*
*(the foldered thesis_final chapters), cross-checked against receipts 100/101 and fresh_start/71,73.*
*Note: full-section Reads stalled this session; this is built from line-level grep context + the two receipts,*
*which were run and verified. Line numbers are from the chapter.md files as of 2026-05-31.*

---

## The thesis already contains receipt 101's result (independent confirmation)

**Ch13 §13.1.8, line 378 (read in full):** *"But the Eisenstein/ζ spine has no Ramanujan bound — its
eigenvalue σ_{k-1}(p) ~ p^{k-1} is unbounded — so the phase-closure tool cannot pin it. That spine is exactly
classical RH: the one line in the cascade with no rough partner to lend it a bound."* This is **the framework's
own sharpest statement of why classical RH is the irreducible residue** — and it is named
**Open Problem `\ref{open:zeta-spine-is-the-no-ramanujan-residue}` (issue 0006).**

This is exactly what receipt 101 (`101_does_adding_primes_reach_zeta.sage`) found from the other direction:
ζ lives in the **Eisenstein/photon** sector; its local eigenvalue is the divisor sum σ_{k-1}(p) (Satake
{1, q} → Euler product ζ(s)·ζ(s−1)); that sector carries **no Deligne/Ramanujan bound**. Two independent
derivations (thesis cascade ladder, derived 2026 in `16_cascade_resonance_ladder.sage`; receipt-101 Euler
product, derived this session) → same conclusion. **Genuine cross-check, not coincidence.** What receipt 101
*adds* to the thesis statement: the explicit numerical assembly ∏_{ℓ}(1−ℓ^{−s})^{−1} → ζ (the thesis states
only "σ_{k-1}(p) ~ p^{k-1} unbounded"; receipt 101 shows the all-primes product literally *is* ζ).

**The phase-closure mechanism (Ch13 §13.1.8, lines 341–357), the operator-level "why":** each eigenvalue λ
gives an Ihara amplitude u solving qu²−λu+1=0. A cuspidal λ (|λ|≤2√q, Deligne) → negative discriminant →
u = e^{±iθ}/√q, **pure phase on |u|=1/√q** = Re(s)=½ (via u=q^{−s}). The Eisenstein photon λ=q+1 → **real**
amplitude u∈{1, 1/q}, the DC backbone, **off** the resonance circle. So the photon is structurally the one
mode that does not phase-close by the Deligne mechanism — verified on the operator (all 14 cuspidal on
|u|=1/√2, photon real; `15_phase_closure_critical_line.sage`). This is the operator-level form of receipt 100.

**The obvious bridge is tested-negative (do not re-chase):** at d=24 the congruence σ_{11} ≡ τ (mod 691)
links the smooth (Eisenstein/ζ) and rough (Δ) sectors — but at the **value** level (Herbrand–Ribet/Iwasawa),
**not the zero level**, so it does **not** transfer the Ramanujan bound to the spine. Recorded tested-negative
in **issue 0006**. The 691 route to lending the photon spine a bound is closed.

**The resonance ladder (Ch13 lines ~361–378):** rungs indexed by dimension d, weight k = d/2, each splitting
into a **smooth Eisenstein part** (= vacuum / photon / ζ-value spine) and a **rough cuspidal part**. The
rungs d = 8, 16 are "pure photon-vacuum," and the Eisenstein smooth spine (= ζ) **threads the whole ladder.**
So ζ is not only the q = 2 object — it is the smooth spine threading every dimension. The framework's own
statement that ζ is the all-scales / all-dimensions object.

## The thesis's own tier markings settle the thread

| location | claim | tier |
|---|---|---|
| Ch9 §9.6 line 1008 (OS-3) | Brandt mass-weighted symmetrization → self-adjoint H ≥ 0 | **`[theorem]`** |
| Ch9 §9.6 line 1011 (OS-6) | Perron–Frobenius vacuum + Ramanujan gap | **`[theorem]`** |
| Ch9 §9.6 line 1023 | "the gap survives the continuum because Λ_QCD is asymptotic-freedom scale-invariant" | **`[identification]`** |
| Ch9 §9.1 lines 97–103 | constructive Wilson–Glimm–Jaffe a→0 limit | **OPEN** (Millennium requirement) |
| Ch11 line 284 | matter state sits on the Ramanujan circle | **`[identification]`** ("a continuum argument") |

The **finite/discrete** self-adjointness is `[theorem]` (OS-3 = receipt 97, the Gram weights). The
**continuum survival** is only `[identification]`, resting on scale-invariance — and the constructive a→0
limit is explicitly OPEN. The thesis already knows the rigidity does not, by itself, carry self-adjointness
across de-quantization.

## The integer-rigidity ↔ Planck link is exact

**Ch4 §(Hartnoll–Yang flip gas), line 1646:** *"the spectrum of the flip statistics is an exact Planck
blackbody, with the photon mode as the [zero mode]"*; line 1631: the flip-gas mode occupation is *"identically
the Planck / Bose–Einstein law."* So the integer cell-counting (Bekenstein area quanta, the NB_k walk counts)
**is** the Planck mode distribution. This is Tom's "Planck-quantized cells," made exact in the thesis.

## The synthesis — the answer to "does the multiple-counting survive de-quantization?"

It is the **Giri mechanism run in reverse, with a sector-split answer:**

- **Forward (Giri, from the framework's own refs):** Bekenstein area quantization **breaks** continuous scale
  symmetry into a discrete one (α_m = m); the discretely-scaled dilation modes sum to
  Σ_m m^{−(1/2+iE)} = ζ(1/2+iE). The integer cells **are** that discreteness.
- **De-quantization (a→0):** the reverse — does the discrete self-adjoint generator survive to the continuum
  dilation H = xp.

**The forced, honest answer — it splits by sector, exactly as receipt 101 split ζ:**

1. **MATTER sector (cuspidal, bounded |μ| = √2 — Ch11:291):** the rigidity **bites here**. The Gram /
   Brandt mass-weights force self-adjointness (OS-3 `[theorem]`); the modes are bounded, so the discrete→
   continuum limit is controlled. **Multiple-counting survives de-quantization here — but this sector is NOT
   ζ** (file 73: the level-167 cuspidal L-functions are numerically disjoint from ζ).

2. **PHOTON / ζ sector (Eisenstein, unbounded, grows as 3^k — Ch11:291; "no Ramanujan bound" — Ch13:378):**
   the rigidity gives **no bound here** — the spine is scale-invariant. So discrete-counting cannot pin its
   continuum self-adjointness. **This is the `[identification]`-tier open step — and this sector IS ζ.**

So: **the multiple-counting survives de-quantization in the matter sector (forced, but not ζ) and is NOT
forced to survive in the photon sector (which is ζ).** The rigidity and the wall live in **different sectors**.
This is the same photon/matter split as receipt 101, now seen through the de-quantization lens.

## "Until gravity compressed it," made precise

Gravity = the a→0 compression = the Bekenstein area quantization. It does two things at once:
1. it makes the **matter** sector rigid integers (proven self-adjoint, OS-3); and
2. it makes the **photon** Euler product assemble into ζ (receipt 101: ∏_ℓ(1−ℓ^{−s})^{−1} → ζ).

But the spine that compression threads is **scale-free** (no Ramanujan bound). So the compression **assembles**
ζ without **pinning** ζ's zeros: gravity gives the wall its physical mechanism, it does not climb it. The
discrete Planck blackbody (Ch4:1646) is the discrete-scale object; its continuum limit on the scale-invariant
photon spine is precisely the open H = xp self-adjointness — the Connes/Berry–Keating step.

## Honest tier

- **Confirmed / forced:** the thesis independently states ζ = the Eisenstein spine with no Ramanujan bound
  (Ch13:378), matching receipt 101. The finite self-adjointness is `[theorem]` (OS-3); the continuum survival
  is `[identification]` (Ch9:1023); the constructive a→0 limit is OPEN (Ch9:97–103). The flip-gas Planck
  blackbody is exact (Ch4:1646).
- **The advance (this note):** the de-quantization question has a **sector-split answer** — rigidity forces
  matter self-adjointness (not ζ), and cannot force the photon/ζ spine (open). The framework's own tier
  markings independently confirm the split: `[theorem]` on the bounded sector, `[identification]` on the
  scale-invariant one.
- **NOT crossed:** classical RH = continuum self-adjointness of the photon/Eisenstein (ζ) sector = the open
  Connes step. The integer rigidity does **not** close it, and the thesis never claimed it did.

## Retraction guard (mined)

Ch13:74 + 696 — an earlier session's Hilbert–Pólya candidate B̂ = ⊗_p (adelic tensor of the local Brandt
operators) hit the "M3 wall" and was **retracted (R2, §13.1.3)**. Do not revive the naive adelic-tensor route
as if it closes RH; it is the same wall, already retracted in the thesis.

*End. The thread resolves: de-quantization preserves the integer-counting rigidity exactly where the modes
are bounded (matter, not ζ) and cannot where they are scale-invariant (photon, = ζ). The thesis's own
[theorem]/[identification] split is the independent witness. The wall is localized, sector-named, and uncrossed.*
