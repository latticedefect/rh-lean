# =============================================================================
# 29_supersingular_ramanujan_expander_crypto.sage  --  B₂(167) as a Ramanujan EXPANDER:
#   the framework's graph-RH = the optimal-expander / post-quantum-crypto security, and the
#   lattice (E₈/ideal-lattice/unit-distance) structure = lattice-based encryption math.
#
#   THE CONNECTION (the "lattice-based encryption" lens, Tom):
#   - B₂(167) = the supersingular 2-isogeny graph at p=167 — the SAME object CSIDH/SIKE
#     isogeny-based post-quantum crypto is built on (vertices = supersingular curves,
#     edges = 2-isogenies).
#   - A (q+1)-regular graph is RAMANUJAN (optimal expander) iff |λ_nontrivial| ≤ 2√q. By
#     Deligne (= the framework's graph-RH, Ch13 §13.1.1) the cuspidal Brandt eigenvalues
#     satisfy exactly this. So GRAPH-RH = the RAMANUJAN/EXPANDER property = the crypto
#     security (optimal mixing; isogeny paths / discrete-log-style problems are hard).
#   - The 15 supersingular ideal lattices (the Brandt module) are quaternion LATTICES; the
#     CM / class-field-tower construction (probe 170 over ℚ(√−167); the OpenAI unit-distance
#     arithmetic, fresh_start/01) is the lattice-with-many-short/equal-vectors construction —
#     the SAME math as lattice-based encryption (LWE/NTRU short-vector hardness).
#
#   So the framework's RH program reads cryptographically: LOCAL graph-RH (PROVEN) = the
#   universe's substrate is a maximally-secure pseudorandom expander at level 167; CLASSICAL
#   RH (open) = the GLOBAL/adelic expander = the photon-condensate dominance (receipt 28).
#
#   TIER: [computation] for the spectrum/gap/mixing; [theorem] for Ramanujan (Deligne);
#   [identification] for "graph-RH = crypto security" and the lattice-crypto reading.
# =============================================================================

from sage.all import BrandtModule, CDF, RR, sqrt, log, prime_range

q = 2; p = 167
print("=" * 84)
print(" 29  B₂(167) as a Ramanujan expander  ==  graph-RH = isogeny-crypto security")
print("=" * 84)

B = BrandtModule(p).hecke_matrix(q)
n = B.nrows()
rowsum = set(int(sum(r)) for r in B.rows())
ev = sorted((z.real() for z in B.charpoly().roots(CDF, multiplicities=False)))
perron = ev[-1]
nontrivial = [e for e in ev if abs(e - perron) > 1e-6]
lam2 = max(abs(e) for e in nontrivial)        # largest nontrivial |λ| (the expander 2nd eigenvalue)
ram = 2*float(sqrt(RR(q)))

print(f"\n graph: {n} vertices (supersingular curves at {p}), {q}-isogeny, (q+1)={q+1}-regular (row sums {rowsum})")
print(f" Perron eigenvalue (the trivial/Eisenstein/photon) = {perron:.4f}  (= q+1 = {q+1})")
print(f" largest nontrivial |λ| = {lam2:.4f}   Ramanujan bound 2√q = {ram:.4f}")
print(f" RAMANUJAN (|λ_nontrivial| ≤ 2√q) ?  {lam2 <= ram + 1e-9}   <-- = graph-RH (Deligne) = optimal expander")

# expander / crypto quantities
gap = perron - lam2                            # spectral gap = the YM mass gap = the mixing rate
print(f"\n spectral gap (q+1 − |λ₂|) = {gap:.4f}  (= the YM mass gap; the larger, the faster the mixing)")
print(f" expander mixing: a random isogeny walk equidistributes in ~ log(N)/log((q+1)/|λ₂|) steps")
mix = float(log(RR(n)) / log(RR(q+1)/RR(lam2)))
print(f"   mixing-time estimate ≈ log({n})/log({q+1}/{lam2:.3f}) ≈ {mix:.2f} steps  (small => strong expander => secure)")
# Cheeger-type: edge expansion h >= (q+1 - |λ₂|)/2
print(f" Cheeger lower bound on edge expansion h ≥ (q+1−|λ₂|)/2 = {gap/2:.4f}  (>0 => connected expander)")

# Ramanujan-ness across the framework prime tower (the crypto graphs at each level)
print("\n the framework's level tower as a family of Ramanujan crypto-graphs:")
print("   p     N(verts)   |λ₂|     2√2      Ramanujan?")
print("   " + "-"*48)
for P in [167, 197, 263, 349]:
    BB = BrandtModule(P).hecke_matrix(2); m = BB.nrows()
    e2 = sorted((z.real() for z in BB.charpoly().roots(CDF, multiplicities=False)))
    pr = e2[-1]; l2 = max(abs(x) for x in e2 if abs(x-pr) > 1e-6)
    print(f"   {P:>4}    {m:>5}     {l2:.4f}   {ram:.4f}    {l2 <= ram+1e-9}")

print("\n" + "=" * 84)
print(" READ")
print("=" * 84)
print(" * B₂(167) is a 3-regular RAMANUJAN graph (|λ₂|=%.3f < 2√2=%.3f): the supersingular" % (lam2, ram))
print("   2-isogeny graph = the CSIDH/SIKE crypto graph; Ramanujan = optimal expander = security.")
print(" * graph-RH (Deligne, PROVEN) IS this Ramanujan/expander property — the framework's RH is the")
print("   statement that the universe's substrate is a maximally-secure pseudorandom expander.")
print(" * the 15 ideal lattices + the ℚ(√−167) CM/class-field tower (probe 170) + the OpenAI unit-distance")
print("   construction (fresh_start/01) are LATTICE-with-short-vectors math = lattice-based encryption.")
print(" * CLASSICAL RH (open) = the GLOBAL/adelic expander across all primes = the photon-condensate")
print("   dominance (receipt 28). Crypto lens on the frontier: 'global pseudorandomness of the primes.'")
print("=" * 84)
