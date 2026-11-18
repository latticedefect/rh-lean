# Helper for H4Fold.lean (not a test): integral Z[phi] eigenvectors of the McKay adjacency 2 - e8Aff (record's node order),
# one per value c of 2 Re q on the 600-cell, written in the record's pair encoding (a, b) = a + b*phi.
K.<r5> = QuadraticField(5); P = (1+r5)/2
edges = [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7),(7,8)]
Adj = matrix(K,9,9)
for a,b in edges: Adj[a,b]=Adj[b,a]=1
vals = [2, P, 1, P-1, 0, 1-P, -1, -P, -2]
def pair(x):
    # x = a + b P with a, b integers
    x = K(x); u, w = x.vector()      # x = u + w*r5,  r5 = 2P - 1  =>  x = (u - w) + 2w P
    return (QQ(u - w), QQ(2*w))
for c in vals:
    ker = (Adj - c).right_kernel().basis()[0]
    # make integral: scale by lcm of denominators of pair coords
    pr = [pair(x) for x in ker]
    den = lcm([QQ(t).denominator() for ab in pr for t in ab])
    v = [x*den for x in ker]
    pr = [pair(x) for x in v]
    assert all(a in ZZ and b in ZZ for a,b in pr)
    assert Adj*vector(K,v) == c*vector(K,v)
    print(pair(K(c)), [ (int(a), int(b)) for a,b in pr ])
