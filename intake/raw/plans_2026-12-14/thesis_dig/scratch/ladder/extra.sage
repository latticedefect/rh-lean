load("niemeier_mass.sage")
print("\n==== extra ====")
half_mixed = (1 - sum(v**2 for v in pi.values()))/2
print("half (1 - sum pi^2) exact =", half_mixed)
print("  numerator factored:", factor(half_mixed.numerator()))
ER = sum(pi[L]*24*cox[L] for L in pi); ER2 = sum(pi[L]*(24*cox[L])**2 for L in pi)
var = ER2 - ER**2
print("E_pi[|R|] =", ER, " E_pi[|R|^2] =", ER2, "=", factor(ER2))
print("Var_pi(|R|) =", var, "~", RR(var), " factored:", factor(var))
g, N = 4197825, 8390655
print("Dirichlet flux of |R| at p=2: (gap/N) Var =", RR(QQ(g)/N*var))
print("Leech one-step exchange at p=2 = 8292375/8390655 =", QQ(8292375)/8390655, "~", RR(QQ(8292375)/8390655))
