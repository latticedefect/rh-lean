\\ Quick test: Gauss sum of the Legendre symbol and the largest incomplete sum, p = +-1 mod 8, p <= 260.
print("p p%8 |G|^2 G^2-kron(-1,p)*p maxN|sum_{n<=N} chi(n)| sqrt(p) sqrt(p)log(p) ratio_max/sqrt(p)");
forprime(p=3,260, if(p%8==1||p%8==7, G=sum(n=1,p-1,kronecker(n,p)*exp(2*Pi*I*n/p)); s=0;m=0; for(n=1,p-1,s+=kronecker(n,p); m=max(m,abs(s))); printf("%d %d %.6f %.2e %d %.3f %.2f %.3f\n",p,p%8,abs(G)^2,abs(G^2-kronecker(-1,p)*p),m,sqrt(p),sqrt(p)*log(p),m/sqrt(p))));
