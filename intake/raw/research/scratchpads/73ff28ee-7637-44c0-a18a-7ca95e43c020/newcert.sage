R.<de,y> = QQ[]
Dn = (37 + 34*y)/18; Pw = (7 + 18*y + 8*y^2)/9
J = (QQ(5)/6 - de)*Dn + de*Pw
# balancedRowCount = 1/6 + (5/6-de)*(1 + de*Pw/(2J));  1 - R = 5/6 - (5/6-de)(1 + de Pw/(2J)) = de - (5/6-de) de Pw/(2J)
# balancedExponent = -1/48 + 2/3 de + de(1/2-y)/6 - 13/16 (1-R)
# new = balancedExponent + 1/48000 + (1+de)/8000 ; certificate: 2J*(-new - m) > 0
for m in [QQ(1)/40000, QQ(1)/50000, QQ(1)/100000]:
    lin = -QQ(1)/48 + QQ(2)/3*de + de*(QQ(1)/2 - y)/6 + QQ(1)/48000 + (1+de)/8000
    # -new - m = -(lin) + 13/16 (1-R) - m ; times 2J:
    N = 2*J*(-lin - m) + QQ(13)/16*(2*J*de - (QQ(5)/6 - de)*de*Pw)
    A = N.coefficient({de:2}); B = N.coefficient({de:1}); C = N.coefficient({de:0})
    assert N == A*de^2 + B*de + C
    S.<Y> = QQ[]
    Ay = S(A.subs(de=0).polynomial(y)) if False else S(str(A).replace('y','Y'))
    By = S(str(B).replace('y','Y')); Cy = S(str(C).replace('y','Y'))
    disc = 4*Ay*Cy - By^2
    rts = [r for r in disc.real_roots() if 0 <= r <= 1/2] if hasattr(disc,'real_roots') else disc.roots(RR)
    rr = [r for r,_ in disc.roots(RR) if -0.01 <= r <= 0.51]
    print('m =', m, ' A>0 on [0,1/2]:', min(Ay(t/100) for t in range(51)) > 0, ' disc roots in [0,1/2]:', rr, ' disc(0), disc(1/2):', RR(disc(0)), RR(disc(1/2)))
    if m == QQ(1)/40000:
        print('A =', Ay); print('B =', By); print('C =', Cy); print('disc =', disc)
        save((Ay, By, Cy, disc), 'newcert.sobj')
