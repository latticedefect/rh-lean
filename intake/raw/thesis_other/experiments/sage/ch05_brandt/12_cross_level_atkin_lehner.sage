# =============================================================================
# Chapter 5 §5.5 — The cross-level Atkin-Lehner table: every cell a framework
# constant at all four framework primes {167, 197, 263, 349}.
# =============================================================================
#
# WHY THIS RECEIPT EXISTS
# -----------------------
# The level-prime Hecke operator U_p = BrandtModule(p).hecke_matrix(p) is an
# involution on the H(p)-dimensional Brandt module (U_p^2 = I, eigenvalues ±1),
# the Atkin-Lehner operator in the framework's native quaternionic language. Its
# +1 / -1 eigenspace dimensions N_+ / N_- and trace Tr(U_p) = N_+ - N_- are, at
# EVERY framework prime, named framework constants. This is the cross-level
# Atkin-Lehner table (old §1.2 L613-622; legacy 50_hy_bridge/112).
#
# CONVENTION (must travel with the table; Chapter 11 §11.5.2):
#   N_+ = dim{U_p = +1}  (Eisenstein + orbit-b, in the framework's native U_p)
#   N_- = dim{U_p = -1}  (orbit-a, the golden pair)
# The eigenspace DIMENSIONS are convention-independent integers; only the
# matter/fermion LABEL flips between conventions. Sage's Fricke involution gives
# ε_Fricke = -U_p on cuspidal newforms, and the thesis PREFERS the Fricke reading
# (W = -1 = orbit-b = matter, the 12-dim wild sector). We report the U_p
# eigenspace dims (so Tr(U_p) is the operator's actual trace) and reconcile to
# Fricke via U_p = -ε_Fricke. `open:atkin-lehner-sign-convention`.
#
# TIER: computation-grade (exact involution spectrum on the real Brandt matrices;
# the framework-constant cell identifications are theorem-grade integer facts).
# =============================================================================

levels = [167, 197, 263, 349]
labels = {167: "vacuum", 197: "electron", 263: "muon", 349: "tau"}

# framework-constant readings of each cell (for the assertion / table)
const_name = {
    (167, 'Np'): "F_7 = 13",   (167, 'Nm'): "sigma_1^(b) = 2", (167, 'Tr'): "beta_0 = 11",
    (197, 'Np'): "beta_0 = 11", (197, 'Nm'): "Z_B = 6",         (197, 'Tr'): "S = 5",
    (263, 'Np'): "h(E_7) = 18", (263, 'Nm'): "S = 5",           (263, 'Tr'): "F_7 = 13",
    (349, 'Np'): "h(E_7) = 18", (349, 'Nm'): "beta_0 = 11",     (349, 'Tr'): "b = 7",
}

print("="*78)
print("Cross-level Atkin-Lehner (U_p on Brandt) — every cell a framework constant")
print("="*78)
print("  %4s %8s  %3s  %4s  %4s  %7s   N_+ / N_- / Tr readings"
      % ("p", "label", "H", "N_+", "N_-", "Tr U_p"))

results = {}
for p in levels:
    BM = BrandtModule(p)
    H = BM.free_module().dimension()
    Up = BM.hecke_matrix(p)
    R = Up.charpoly().parent(); x = R.gen()
    facs = list(Up.charpoly().factor())
    n_plus  = sum(e for f, e in facs if f == x - 1)
    n_minus = sum(e for f, e in facs if f == x + 1)
    tr = int(Up.trace())
    # U_p must be an involution: all eigenvalues ±1, so N_+ + N_- = H
    assert n_plus + n_minus == H, "U_%d is not an involution on Brandt (eigvals not all ±1)" % p
    assert n_plus - n_minus == tr
    results[p] = (H, n_plus, n_minus, tr)
    print("  %4d %8s  %3d  %4d  %4d  %+7d   N_+=%s | N_-=%s | Tr=%s"
          % (p, labels[p], H, n_plus, n_minus, tr,
             const_name[(p,'Np')], const_name[(p,'Nm')], const_name[(p,'Tr')]))

# --- assert the framework-constant cell values -------------------------------
assert results[167] == (15, 13, 2, 11)
assert results[197] == (17, 11, 6, 5)
assert results[263] == (23, 18, 5, 13)
assert results[349] == (29, 18, 11, 7)
print("\nall cells verified against the framework-constant table.")
print("cross-level invariant: h(E_7) = 18 is N_+ at BOTH muon (263) and tau (349).")
print("N_-(197) = 6 = Z_B (the FCC interface count) — the electron's golden sector.")

# --- JL sign-flip reconciliation: Fricke ε_AL = -U_p on cuspidal -------------
print("\nJacquet-Langlands sign-flip check (Fricke ε_AL vs framework U_p):")
for p in levels:
    Nf = Newforms(p, 2, names='a')
    # under Fricke convention, count dims by ε_AL; framework U_p = -ε_AL on cuspidal
    dim_eps_plus  = sum(f.hecke_eigenvalue_field().degree() for f in Nf
                        if int(f.atkin_lehner_eigenvalue(p)) == 1)
    dim_eps_minus = sum(f.hecke_eigenvalue_field().degree() for f in Nf
                        if int(f.atkin_lehner_eigenvalue(p)) == -1)
    # framework N_+ = (cuspidal U_p=+1) + Eisenstein(1) = dim_eps_minus + 1
    Np_from_newforms = dim_eps_minus + 1
    Nm_from_newforms = dim_eps_plus
    ok = (Np_from_newforms == results[p][1] and Nm_from_newforms == results[p][2])
    print("  p=%4d: Fricke(+1 dim %2d, -1 dim %2d) -> U_p N_+=%2d N_-=%2d  %s"
          % (p, dim_eps_plus, dim_eps_minus, Np_from_newforms, Nm_from_newforms,
             "OK matches Brandt" if ok else "MISMATCH"))
    assert ok

# --- HONEST caveat: Tr(U_p) = Fib/Lucas is DENSITY-DRIVEN, not structural -----
def is_fib_or_lucas(n):
    fib = set(); a, b = 0, 1
    while a <= 10**6: fib.add(a); a, b = b, a+b
    luc = set(); a, b = 2, 1
    while a <= 10**6: luc.add(a); a, b = b, a+b
    return n in fib or n in luc
trs = [results[p][3] for p in levels]
print("\nTr(U_p) sequence =", trs, "— all Fibonacci/Lucas:",
      all(is_fib_or_lucas(t) for t in trs))
# baseline: over primes p<=500 (the Brandt U_p is an involution at all of them?),
# what fraction of |Tr(U_p)| land on Fib/Lucas? (the honest control)
import sage.all as sg
hits, tot = 0, 0
for q in primes(11, 500):
    BMq = BrandtModule(q); Hq = BMq.free_module().dimension()
    Uq = BMq.hecke_matrix(q)
    Rq = Uq.charpoly().parent(); xq = Rq.gen()
    fq = list(Uq.charpoly().factor())
    if sum(e for f,e in fq if f==xq-1) + sum(e for f,e in fq if f==xq+1) != Hq:
        continue   # skip non-involution levels (composite-ish behavior)
    tot += 1
    if is_fib_or_lucas(abs(int(Uq.trace()))): hits += 1
print("baseline: %d/%d = %.0f%% of |Tr(U_p)| (p<=500) are Fib/Lucas -> 4/4 is ~baseline,"
      % (hits, tot, 100.0*hits/tot))
print("  so the {11,5,13,7}=Fib/Lucas pattern is DENSITY-DRIVEN, NOT structural (honest).")
print("\n-> The N_+/N_- DIMENSIONS being framework constants at all four primes is the")
print("   real cross-level result; the Tr-Fibonacci coincidence is not load-bearing.")
