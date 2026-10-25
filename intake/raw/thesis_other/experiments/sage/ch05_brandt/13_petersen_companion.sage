# ============================================================================
# Ch 5 §5.2.5 — The Petersen graph as a combinatorial companion to B_2(167)
#
# WHAT THIS CHECKS, AND WHY
# -------------------------
# The legacy thesis (old appendix_b "Combinatorial Invariants", §B.1) recorded the
# Petersen graph as having all 8 of its standard invariants equal to framework
# constants. The Petersen graph is the Kneser graph K(5,2) — its 10 vertices are the
# 2-subsets of {1,...,5}, adjacent when disjoint. This script RE-CHECKS every entry of
# that table against Sage rather than trusting the source, because porting old-thesis
# tables verbatim has already imported transcription errors elsewhere (e.g. the
# appendix_a mod-13 / mod-29 factorization patterns).
#
# THE CORRECTION THIS CHECK FOUND
# -------------------------------
# The source claimed independence number = 7 = b (frustration). That is WRONG: the
# independence number of K(5,2) is C(4,1) = 4 (Erdos-Ko-Rado), which is sigma_1 (the
# Brandt trace), not b. The "every invariant is a framework constant" pattern survives
# (4 is still framework-named), but the b-identification was a source error. We record
# the corrected value 4 = sigma_1.
#
# HONEST TIER (do not over-read this)
# -----------------------------------
# identification / coincidence-leaning. The Petersen graph is NOT a subgraph of the
# supersingular isogeny graph (the connection is algebraic/numerical, not graph-
# theoretic). Two hooks are genuinely structural: (i) the LINE GRAPH of Petersen has
# 15 = H(167) vertices, and (ii) Petersen shares the Eisenstein top eigenvalue lambda=3
# with the 3-regular Brandt graph. The table as a whole is exactly the kind of "all n
# invariants are framework constants" pattern that the Ch 13 Erdos-Kac / vocabulary-
# density audit treats skeptically: with a rich vocabulary, small-integer invariants of
# any distinguished small graph tend to be expressible in it. This is recorded as a
# companion aside, NOT as a why-167 discriminator (that is the composite forcing of
# §5.4).
#
# Framework constants referenced: S=5 (coplanar), n_c=3 (colour), b=7 (frustration),
# sigma_1=4 (Brandt trace tr B_2(167)), H(167)=15 (supersingular count),
# sum m_i = 120 (E8 Coxeter exponent sum), mod_deg(E_197)=10.
# ============================================================================

P = graphs.PetersenGraph()

# --- the 8 invariants, each checked against its framework reading ---
checks = []

# 1. vertices = 10 = C(5,2) = mod_deg(E_197)
n_vertices = P.order()
checks.append(("vertices", n_vertices, 10, "C(5,2) = mod_deg(E_197)"))

# 2. edges = 15 = H(167)
n_edges = P.size()
checks.append(("edges", n_edges, 15, "H(167)"))

# 3. girth = 5 = S (coplanar count)
girth = P.girth()
checks.append(("girth", girth, 5, "S"))

# 4. chromatic number = 3 = n_c (colour)
chi = P.chromatic_number()
checks.append(("chromatic_number", chi, 3, "n_c"))

# 5. independence number = 4 = sigma_1  [CORRECTED from source's wrong 7=b]
alpha = P.independent_set(value_only=True)
checks.append(("independence_number", alpha, 4, "sigma_1 (CORRECTED; source said 7=b)"))

# 6. |Aut| = 120 = sum m_i = S!  (Aut(P) = S_5)
aut_order = P.automorphism_group().order()
checks.append(("|Aut|", aut_order, 120, "sum m_i = S! (Aut = S_5)"))

# 7. spectrum = {3, 1^5, (-2)^4}: Eisenstein 3, S-fold +1, sigma_1-fold -2
spec = P.spectrum()
spec_ok = (spec == [3, 1, 1, 1, 1, 1, -2, -2, -2, -2])
checks.append(("spectrum==[3,1^5,(-2)^4]", spec_ok, True,
               "Eisenstein 3; +1 mult S=5; -2 mult sigma_1=4"))

# 8. line graph has 15 = H(167) vertices  [a genuinely structural hook]
lg_vertices = P.line_graph().order()
checks.append(("line_graph_|V|", lg_vertices, 15, "H(167)"))

# --- structural confirmations (the two hooks that are NOT mere coincidence) ---
is_kneser = P.is_isomorphic(graphs.KneserGraph(5, 2))
shares_eisenvalue = (max(P.spectrum()) == 3)  # = lambda(B_2(167)) Eisenstein top

print("Petersen graph = Kneser K(5,2):", is_kneser)
print("shares Eisenstein top eigenvalue lambda=3 with B_2(167):", shares_eisenvalue)
print()
print(f"{'invariant':<28}{'value':>8}{'expected':>10}   framework reading")
print("-" * 88)
all_ok = True
for name, val, expected, reading in checks:
    ok = (val == expected)
    all_ok = all_ok and ok
    flag = "OK " if ok else "!! "
    print(f"{flag}{name:<25}{str(val):>8}{str(expected):>10}   {reading}")

assert is_kneser, "Petersen should be Kneser K(5,2)"
assert all_ok, "some Petersen invariant did not match its (corrected) expected value"
print()
print("All 8 invariants match their framework constants (independence corrected 7->4).")
print("TIER: identification/coincidence-leaning; Petersen is NOT a subgraph of the")
print("isogeny graph. Recorded as a companion aside, not a why-167 discriminator.")
