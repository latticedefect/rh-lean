import sympy as sp
R,V,q,K,D,W,B,qq = sp.symbols('R V q K D W B qq')
def marked(R,V,qInv,K,J,a=1): return ((R*(1-qInv)-K*V**a)/(1-V)+J)/(1-R)
def cont(V,W,D,P): return (1-V*W+(1-V)*(1-W)*P)/(1-D)
def comp(V,W,D,P,B,qq): return ((B-qq)*(1-V)*(1-W)*P-qq*(1-V*W))/(1-D)
# principal point: V = W = q = qq = 1/Q, B*D = 1
P = marked(R,q,q,K,-D+q*R)
slot = comp(q,q,D,P,1/D,q)/cont(q,q,D,P)
num, den = sp.fraction(sp.together(sp.simplify(slot+1)))
print('slot+1 numerator:', sp.factor(sp.expand(num)))
print('slot+1 denominator:', sp.factor(sp.expand(den)))
# leading behaviour: B*R = R/D
ex = sp.expand(sp.simplify((slot+1)*D))
print('series in R at R=0 of (slot+1):', sp.series(sp.simplify(slot+1), R, 0, 2))
