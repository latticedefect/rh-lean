from mpmath import mp, mpf, besseli, acosh, sinh, nstr
mp.dps = 40
betas = [mpf(10)**(mpf(e)/10) for e in range(-30, 41)]
lc_fail = 0; ratio_mono_fail = 0; lc_examples=[]
for b in betas:
    x = 2*b
    I = [besseli(n, x) for n in range(0, 40)]
    eta = acosh(I[1]/I[2])
    bn = [None] + [I[n]*sinh(n*eta)/n for n in range(1, 39)]
    # (a) log-concavity b_n^2 > b_{n-1} b_{n+1}, n >= 2
    for n in range(2, 37):
        if not (bn[n]**2 > bn[n-1]*bn[n+1]):
            lc_fail += 1
            if len(lc_examples) < 6: lc_examples.append((nstr(b,4), n))
    # (b) r_n / h_n decreasing in n
    q = [None] + [ (I[n+1]/I[n]) / (((n+1)/mpf(n))*sinh(n*eta)/sinh((n+1)*eta)) for n in range(1, 37)]
    for n in range(1, 36):
        if not (q[n+1] < q[n]): ratio_mono_fail += 1
print("log-concavity failures (n>=2):", lc_fail, lc_examples)
print("r_n/h_n not decreasing:", ratio_mono_fail)
