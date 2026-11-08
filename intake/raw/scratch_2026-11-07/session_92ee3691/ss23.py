p = 23
def phi2(a, y):
    c2 = -a*a + 1488*a - 162000
    c1 = 1488*a*a + 40773375*a + 8748000000
    c0 = a**3 - 162000*a*a + 8748000000*a - 157464000000000
    return (y**3 + c2*y*y + c1*y + c0) % p
# supersingular j in F_p: those whose Phi2 fibre is all in the candidate set; start from j=1728 and close the 2-isogeny graph over F_p
def roots(a):
    rs = []
    for y in range(p):
        if phi2(a, y) == 0: rs.append(y)
    return rs
def mult(a, y):
    # multiplicity of y as root of Phi2(a, Y) over F_p
    c2 = (-a*a + 1488*a - 162000) % p
    c1 = (1488*a*a + 40773375*a + 8748000000) % p
    c0 = (a**3 - 162000*a*a + 8748000000*a - 157464000000000) % p
    poly = [c0, c1, c2, 1]
    m = 0
    while True:
        # evaluate and divide by (Y - y)
        n = len(poly) - 1
        if n < 0: break
        val = 0
        for c in reversed(poly): val = (val*y + c) % p
        if val != 0: break
        m += 1
        # synthetic division
        q = [0]*n
        acc = 0
        for i in range(n, 0, -1):
            acc = (acc*y + poly[i]) % p
            q[i-1] = acc
        poly = q
    return m
seen = [1728 % p]; frontier = [1728 % p]
while frontier:
    a = frontier.pop()
    for y in roots(a):
        if y not in seen: seen.append(y); frontier.append(y)
print("component of 1728 over F_p:", seen)
for a in seen:
    print(a, [(y, mult(a, y)) for y in roots(a)], "deg sum", sum(mult(a,y) for y in roots(a)))
