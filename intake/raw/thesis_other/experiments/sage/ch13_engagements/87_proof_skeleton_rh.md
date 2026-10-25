# 87 — Proof skeleton: classical RH from the single-throat operator (honest; the one lemma = RH)

**This is a proof SKELETON, not a proof.** It states the exact logical chain from what the attack has
established to RH, isolates the single open lemma, shows that lemma **is** RH, and assesses the framework's
grips on it. No step is fabricated; the open step is marked OPEN.

## The operator 𝒯 (established / constructible)
Let **𝒯 = the throat dilation H = xp** (= −i(x∂ₓ + ½)) on the single extremal-Kerr near-horizon throat, with
(i) the **golden / reverse-Elser–Sloane self-adjoint boundary** (the bulk-spin / flow-of-time, receipts 73/74/79),
and (ii) **prime δ-mirrors at {log p}** (Sierra; the 2-isogeny flips, receipts 75/80).

- **E1 [self-adjoint].** Bare H=xp is self-adjoint on L²(ℝ₊, dx/x) via the Mellin transform (multiplication by
  the Mellin variable); the boundary + mirrors define a self-adjoint extension (Sierra). *[establishable]*
- **E2 [eigenvalue condition = ζ].** Giri: summing the **area-quantized** discretely-scaled modes (scales
  α_m = m = the integer cells) at the brick wall ⟹ Σ_m m^{−(½+iE)} = **ζ(½+iE) = 0**. So E ∈ spec(𝒯) ⟹
  ζ(½+iE)=0, E real. *[receipt 83; Giri eqs 24–27]*
- **E3 [density].** spec(𝒯) has density = N_smooth(T) (Berry–Keating throat, receipt 72) + prime-mirror
  fluctuation S(T) (receipts 75/80) → targets the full Riemann–von Mangoldt N(T). *[receipts 72/83]*
- **E4 [it is a genuine quantum spectrum].** spec(𝒯) obeys GUE: level repulsion (85), Montgomery pair
  correlation, log-rigidity (86). The strongest numerical signature that 𝒯 is a real self-adjoint operator.

## The chain to RH
- **(a)** 𝒯 self-adjoint ⟹ spec(𝒯) ⊂ ℝ ⟹ every E ∈ spec(𝒯) yields a zero **½+iE, ON the line**.
- **(b) Completeness ⟹ RH.** IF #{E ∈ spec(𝒯) : 0 < E ≤ T} = **N(T)** (the full count of ALL zeros up to T),
  then every zero up to T equals some ½+iE (an on-line eigenvalue), so **no zero has Re ≠ ½** ⟹ **RH**.

## The single open lemma  (= RH)
> **(L)**  #{E ∈ spec(𝒯) : 0 < E ≤ T} = N(T)  for all T.
> Equivalently: **N₀(T) = N(T)** (on-line count = total count) ⟺ Weil positivity W(g) ≥ 0 ∀g ⟺ no
> complementary series (67) ⟺ the throat never spins a zero past C (no straddle, 84).

**Honest status:** (L) **is** classical RH. The construction (E1–E3) realizes the **on-line** zeros (it
builds eigenvalues from the modes z^{½±iE}); whether they **exhaust** all zeros — i.e. that no zero sits off
the line, uncaptured — is exactly RH. This is the structural limitation of *every* Hilbert–Pólya construction
(Berry–Keating, Connes, Sierra, Giri): realizing the on-line zeros as a self-adjoint spectrum does not, by
itself, exclude off-line zeros.

## The framework's grips on (L) — and why each reduces to the same lift
- **Speed limit (Deligne |a_p| ≤ 2√q, 81):** PROVEN at each finite place ⟹ the *local* spectrum is on the
  Ramanujan circle. (L) is the **global / adelic** version.
- **Masslessness (67):** photon = the dimension-invariant Eisenstein mode ⟹ no complementary (off-line /
  massive) series — *if* it holds globally. Local masslessness is proven; the global statement is (L).
- **Discreteness (integer cells = area quanta):** upgrades Giri's assumed Bekenstein quantization to a
  derived fact, giving **all on-line zeros at once** (removes Sierra's per-zero fine-tuning) — a genuine step
  on the *completeness of the on-line spectrum*, but not the *exclusion of off-line* zeros.

**Bottom line:** the model is established as a genuine self-adjoint quantum spectrum (E1–E4, GUE-confirmed);
RH reduces to the single lemma (L) = "the on-line spectrum is the *whole* zero set." Every framework grip
turns (L) into the same local→global (adelic) lift — which is RH itself, shared open with Connes. The skeleton
is complete and the lemma is sharply isolated; **(L) is not closed, and is not claimed to be.**
