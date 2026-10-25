# =============================================================================
# Chapter 5 §5.4 — the (12,2) = G_2 split: a second discriminator that picks
# p = 167 from the genus-14 shortlist {167, 173, 181}.
# =============================================================================
#
# The genus-14 condition g(X_0(p)) = dim G_2 = 14 (Theorem 1.6.L Lemma A.3) has
# a COMPLETE, finite prime solution set {167, 173, 181} (the genus leaves 14
# permanently by p=191). Two independent discriminators then pick 167 within it:
#   (i)  the cavity lock NB_6 = 144 = Z_A^2 (only 167; see script 05);
#   (ii) the (orbit-a, orbit-b) Galois-orbit dimension split of S_2(Γ_0(p)),
#        which equals (rank G_2, |Φ(G_2)|) = (2, 12) ONLY at 167.
# orbit-a = the W_p = +1 Atkin-Lehner eigenspace (= the cotangent space of the
# quotient X_0^+(p), genus g(X_0^+(p))); orbit-b = the W_p = -1 eigenspace.
# This ties the choice of vacuum prime directly to the E_8 → F_4 × G_2 branching:
# the (1,14) G_2-adjoint soft sector of Lemma A.1 has Cartan(2)+roots(12)=(2,12),
# and only 167's cuspidal space carries that split.
#
# TIER: computation-grade (exact newform / Atkin-Lehner decompositions).
# =============================================================================

print("(orbit-a, orbit-b) splits of S_2(Γ_0(p)) at the genus-14 primes:")
g2_match = None
for p in [167, 173, 181]:
    M = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
    g = M.dimension()
    W = M.atkin_lehner_operator(p).matrix()
    I = identity_matrix(g)
    a = ((W + I) / 2).rank()        # W=+1 dim = g(X_0^+(p)) = orbit-a
    b = g - a                       # W=-1 dim = orbit-b
    tag = "  <- (rank G_2, |Φ(G_2)|) = (2,12) MATCH" if (a, b) == (2, 12) else ""
    print(f"  p={p}: dim S_2={g}, (orbit-a, orbit-b) = ({a}, {b}){tag}")
    if (a, b) == (2, 12):
        g2_match = p

assert g2_match == 167, "only 167 should carry the (2,12) G_2 split"
print(f"\n-> Only p={g2_match} has the (2,12) = G_2 split; 173->(4,10), 181->(5,9).")
print("   Genus-14 selects {167,173,181}; the G_2 split selects 167 within it.")
