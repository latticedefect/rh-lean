exec(open('check.py').read().split('print("Λ check')[0])
for t in [1, 1.5, 3, 10, 30, 100]:
    print(t, mp.nstr(theta(t),12), mp.nstr(36*theta(t)**2-1, 6), mp.nstr(psi(t)*psi(t),6))
