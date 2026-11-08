from fractions import Fraction as F
# BA m = (a=-3, b=0, c=-p); check det of trace form of Lam0 basis = +-p^2 and that it's closed (spot)
def mul(x, y, a, c):
    x0,x1,x2,x3 = x; y0,y1,y2,y3 = y
    # Hamilton-type with i^2=a, j^2=c, k=ij, ji=-k, k^2=-ac, ik = a j, ki = -a j, jk = -c i, kj = c i
    r0 = x0*y0 + a*x1*y1 + c*x2*y2 - a*c*x3*y3
    r1 = x0*y1 + x1*y0 - c*x2*y3 + c*x3*y2
    r2 = x0*y2 + x2*y0 + a*x1*y3 - a*x3*y1
    r3 = x0*y3 + x3*y0 + x1*y2 - x2*y1
    return (r0, r1, r2, r3)
for p in [5, 11, 17, 23, 29, 41]:
    a, c = -3, -p
    E = [(F(1),F(0),F(0),F(0)), (F(1,2),F(1,2),F(0),F(0)), (F(0),F(0),F(1,2),F(1,2)), (F(0),F(1,3),F(0),F(1,3))]
    G = [[2*mul(x, y, a, c)[0] for y in E] for x in E]
    # determinant 4x4
    import itertools
    def det(M):
        n = len(M)
        if n == 1: return M[0][0]
        return sum(((-1)**j) * M[0][j] * det([row[:j]+row[j+1:] for row in M[1:]]) for j in range(n))
    print(p, "det trace form:", det(G), "p^2 =", p*p)
