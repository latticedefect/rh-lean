"""
300_proof_substrate_test.sage

CLEAN SELF-CONTAINED TEST of the framework's RH proof substrate.

Tests the substrate-level claims of proof.md §8.9-§8.12 (current state),
FRESHLY computed from Sage's BrandtModule(167). Does NOT depend on any
prior receipt script (198, 200, 201, 205, 209, 210, ...).

What this tests (substrate prerequisites of the §8.12 forcing chain):
  T1. dim B(167) = 15.
  T2. Eichler positivity: T_l matrix entries ≥ 0 for l ∈ {2, 3, 5, 7, 11, 13}.
  T3. Brandt graph is connected (irreducibility ⟹ Perron-Frobenius applies).
  T4. Photon eigenvalue: T_l · (all-ones) = (l+1) · (all-ones).
  T5. Ramanujan/Deligne: cuspidal eigenvalues |λ_l^cusp| ≤ 2√l.
  T6. Charpoly T_2 factors as (T - 3) · Q(T) with deg Q = 14.

What this does NOT test (chain links, not substrate):
  - Universal divergence of α_N (receipt 200; the §8.12 forcing mechanism).
  - DH discriminator (receipt 201).
  - Full 205 chain composition (18/18 PASS, 0 FAIL).
  - §8.10 parity-localized Schur closure (receipts 209, 210).
  - §8.11 Γ-factor identification (receipt 071b).
  Those live in their own receipts.

Tier: substrate tests here are theorem-grade (Eichler 1955 mass formula
+ Deligne 1974 Ramanujan + Perron-Frobenius). Running them confirms
Sage's BrandtModule(167) gives the object proof.md claims.

Self-contained: no `load(...)` of prior scripts. One file. PASS/FAIL.
"""

import time

print("=" * 72)
print("CLEAN SUBSTRATE TEST  —  fresh build, no prior dependencies")
print("=" * 72)

t_start = time.time()

# --- Test bookkeeping ----------------------------------------------------

tests = []

def record(name, condition, detail=""):
    status = "PASS" if condition else "FAIL"
    line = f"  [{status}] {name}"
    if detail:
        line += f"  -- {detail}"
    print(line)
    tests.append((name, bool(condition)))

# --- Build B(167) --------------------------------------------------------

print()
print("Building B(167) via Sage's BrandtModule (level 167, weight 2)...")
B = BrandtModule(167)
d = B.dimension()
print(f"  dim = {d}    (elapsed {time.time() - t_start:.2f}s)")

# --- T1. Dimension -------------------------------------------------------

print()
print("T1.  Dimension")
record("dim B(167) = 15", d == 15, f"got {d}")

# --- T2. Eichler positivity ----------------------------------------------

print()
print("T2.  Eichler positivity (Hecke entries non-negative)")
HECKE_PRIMES = [2, 3, 5, 7, 11, 13]
T = {}
for l in HECKE_PRIMES:
    M = B.hecke_matrix(l)
    T[l] = M
    entries_nonneg = all(M[i, j] >= 0 for i in range(d) for j in range(d))
    lo = min(M[i, j] for i in range(d) for j in range(d))
    hi = max(M[i, j] for i in range(d) for j in range(d))
    record(f"T_{l} entries >= 0", entries_nonneg, f"min={lo}, max={hi}")

# --- T3. Brandt graph connectivity (irreducibility) ----------------------

print()
print("T3.  Brandt graph connectivity (Perron-Frobenius applicability)")
M2 = T[2]
edges = []
for i in range(d):
    for j in range(i + 1, d):
        if M2[i, j] > 0 or M2[j, i] > 0:
            edges.append((i, j))
G = Graph(edges)
G.add_vertices(range(d))
n_components = G.connected_components_number()
record("B(167) Brandt graph (via T_2) is connected",
       n_components == 1, f"components = {n_components}")

# --- T4. Photon eigenvalue: T_l . 1 = (l+1) . 1 --------------------------

print()
print("T4.  Photon eigenvalue (all-ones is T_l-eigenform of eigenvalue l+1)")
ones = vector([1] * d)
for l in HECKE_PRIMES:
    image = T[l] * ones
    uniform = all(image[i] == (l + 1) for i in range(d))
    record(f"T_{l} . 1 = ({l + 1}) . 1", uniform,
           f"image[0] = {image[0]}")

# --- T5. Ramanujan / Deligne bound on cuspidal eigenvalues ---------------

print()
print("T5.  Ramanujan / Deligne bound: |lambda_cusp| <= 2 sqrt(l)")
for l in HECKE_PRIMES:
    cp = T[l].charpoly()
    roots_cc = cp.roots(CC, multiplicities=False)
    photon = l + 1
    cuspidal = []
    seen_photon = False
    for r in roots_cc:
        if (not seen_photon) and abs(r - photon) < 1e-9:
            seen_photon = True
            continue
        cuspidal.append(r)
    bound = 2.0 * float(l) ** 0.5
    if cuspidal:
        max_abs = max(float(abs(r)) for r in cuspidal)
    else:
        max_abs = 0.0
    ok = max_abs <= bound + 1e-9
    record(f"T_{l} cuspidal |lambda| <= 2 sqrt({l}) = {bound:.4f}", ok,
           f"max |lambda_cusp| = {max_abs:.4f}, count = {len(cuspidal)}")

# --- T6. Charpoly T_2 factorization --------------------------------------

print()
print("T6.  Charpoly T_2 factorization  (T - 3) * Q(T),  deg Q = 14")
cp2 = T[2].charpoly()
T_var = cp2.parent().gen()
record("charpoly T_2 evaluated at 3 is zero (photon root)",
       cp2(3) == 0)
quotient, remainder = cp2.quo_rem(T_var - 3)
record("(T - 3) divides charpoly T_2 exactly", remainder == 0)
record("deg Q(T) = 14", quotient.degree() == 14,
       f"got {quotient.degree()}")
print(f"      Q(T) =  {quotient}")

# --- Summary -------------------------------------------------------------

print()
print("=" * 72)
n_pass = sum(1 for _, ok in tests if ok)
n_fail = sum(1 for _, ok in tests if not ok)
print(f"SUMMARY:  {n_pass} PASS,  {n_fail} FAIL,  {len(tests)} total")
print(f"elapsed:  {time.time() - t_start:.2f}s")
print("=" * 72)

if n_fail:
    print()
    print("FAILED:")
    for name, ok in tests:
        if not ok:
            print(f"  - {name}")
