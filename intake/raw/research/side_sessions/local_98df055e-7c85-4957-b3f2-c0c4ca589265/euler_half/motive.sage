# Clause 1 at 1/2: OpenAI's Euler correction H = c * prod (1 - A_P Q^{3-6s})^{-1} * G.
# For eta trivial, A_P = conj(alpha/|alpha|)^6, so R = conj(alpha)^6 Q^{-6s}: motive = L(f, 6s), f = 3.7.b.a.
pari.allocatemem(2*10^9)
mf = pari('mfinit([3,7,Mod(2,3)],0)')
B = pari('mfbasis')(mf)
print("dim S_7(3,chi_-3) new:", len(B))
f = B[0]
coeffs = pari('mfcoefs')(f, 30)
print("f coeffs:", coeffs)
L = pari('lfunmf')(mf, f)
# compare with direct Hecke sum over Z[omega]: a_n = (1/6) sum_{N(alpha)=n} conj(alpha)^6
K.<w> = NumberField(x^2+x+1)
CC = ComplexField(80)
emb = K.complex_embeddings(prec=80)[0]
an = [0]*31
for a in range(-12,13):
    for b in range(-12,13):
        al = a + b*w
        n = al.norm()
        if n == 0 or n > 30: continue
        an[n] += CC(emb(al)).conjugate()^6/6
print("direct a_n:", [ (n, an[n].real().round()) for n in range(1,31) if abs(an[n])>1e-6])
zs = pari('lfunzeros')(L, 40)
print("zeros of L(f, 7/2+it), t<=40:", [z.sage().n(30) for z in zs])
