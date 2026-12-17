import sympy as sp
n = sp.symbols('n', positive=True)
T, t = sp.symbols('T t', positive=True)   # T = e^{n eta}, t = e^{eta}
S = (T - 1/T)/2; C = (T + 1/T)/2; s = (t - 1/t)/2; c = (t + 1/t)/2
Sp1 = S*c + C*s; Sm1 = S*c - C*s; Cp1 = C*c + S*s
h  = (n+1)/n * S/Sp1
hp = (n+1)/n * (n*s - S*Cp1)/Sp1**2
gap = (S/n)*((n-1)/Sm1 - (n+1)/Sp1)
alpha = -hp*s - 1 + h**2
beta = (2*n+1)*h + 3*hp*c/s
E = alpha + beta*gap/(2*n)
# positive denominator: n^3 * s * Sm1 * Sp1^3 (all > 0 for eta > 0, n >= 2)
P = sp.simplify(E * n**3 * s * Sm1 * Sp1**3)
P = sp.expand(sp.simplify(P * T**4 * t**5))   # clear negative powers
print("P(T,t) as polynomial:")
poly = sp.Poly(P, T, t)
for (a, b), coef in sorted(poly.terms()):
    print(f"  T^{a} t^{b}: {sp.factor(coef)}")
print("factor P:")
print(sp.factor(P))
D1 = sp.expand(n*(t**2-1)*(T**2+1) - (T**2-1)*(t**2+1))          # tanh-step quantity * 4Tt
Q, Rm = sp.div(sp.Poly(P*64, T, t, n), sp.Poly(D1, T, t, n))
print("P mod D1 zero?", Rm.is_zero)
# beta numerator in T,t
bn = sp.expand(sp.simplify((2*(n-1)*S*s*Sp1 + 3*(n*s*c - S*C)) * 16*T**2*t**2))
print("beta-num poly:", sp.factor(bn))
Q2, R2 = sp.div(sp.Poly(P*64, T, t, n), sp.Poly(bn, T, t, n)); print("P mod beta zero?", R2.is_zero)
