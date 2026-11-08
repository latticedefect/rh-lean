from fractions import Fraction as F
p = 23
def mul(x, y):
    x0,x1,x2,x3 = x; y0,y1,y2,y3 = y; a, c = -1, -p
    return (x0*y0 + a*x1*y1 + c*x2*y2 - a*c*x3*y3,
            x0*y1 + x1*y0 - c*x2*y3 + c*x3*y2,
            x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1,
            x0*y3 + x3*y0 + x1*y2 - x2*y1)
g = [(F(1),F(0),F(0),F(0)), (F(1,2),F(0),F(1,2),F(0)), (F(0),F(1,4),F(0),F(5,4)), (F(0),F(0),F(0),F(2))]
def coords(x):
    q0,q1,q2,q3 = x
    b = 2*q2; c = 4*q1; d = (q3 - 5*q1)/2; a = q0 - q2
    return (a, b, c, d)
ok = True
for s in range(4):
    for t in range(4):
        co = coords(mul(g[s], g[t]))
        if any(v.denominator != 1 for v in co): ok = False
        print(s, t, [int(v) if v.denominator == 1 else str(v) for v in co])
print("closed:", ok)
# Symbolic general product coefficients: (sum a_s g_s)(sum A_t g_t) = sum_{s,t} a_s A_t coords(g_s g_t)
names = ["a","b","c","d"]; Names = ["A","B","C","D"]
for k in range(4):
    terms = []
    for s in range(4):
        for t in range(4):
            v = coords(mul(g[s], g[t]))[k]
            if v != 0: terms.append(f"{int(v)}*{names[s]}*{Names[t]}")
    print(f"coord {k}:", " + ".join(terms))
