import mpmath as mp
mp.mp.dps=30
k=(mp.sqrt(10-2*mp.sqrt(5))-2)/(mp.sqrt(5)-1)
a=[0,1,k,-k,-1]  # a(n mod 5)
def f(s):
    return sum(a[r]*mp.zeta(s,mp.mpf(r)/5) for r in range(1,5))*mp.mpf(5)**(-s)
def xi(s): return (mp.mpf(5)/mp.pi)**(s/2)*mp.gamma((s+1)/2)*f(s)
for s in [mp.mpc(0.3,2.0), mp.mpc(0.7,10.5), mp.mpc(1.2,40.0), mp.mpc(2,3)]:
    print(s, xi(s), xi(1-s))
print(f(mp.mpf(3)), sum(a[n%5]*mp.mpf(n)**-3 for n in range(1,20000)))
print(abs(xi(mp.mpc(0.808517,85.699348))), abs(f(mp.mpc(0.8085171,85.69935))))
