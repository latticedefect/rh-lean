\\ Quick test for FirstRung: deficit(2, y, v) / ∫v² on a pole-free even window of half-width a = log(y/4)/2,
\\ v(w) = (a^2 - w^2)^2 (1 - lam w^2), lam chosen so that ∫ v cosh(w/2) = 0; and the bound constants.
\p 30
k(t) = real(psi(1/4 + I*t/2)) - log(Pi);
run(y) = {
  my(a = log(y/4)/2, L = log(2), lam, v, E, vh, arch, d);
  lam = intnum(w=-a,a,(a^2-w^2)^2*cosh(w/2)) / intnum(w=-a,a,(a^2-w^2)^2*w^2*cosh(w/2));
  v = (w -> (a^2-w^2)^2*(1-lam*w^2));
  E = intnum(w=-a,a,v(w)^2);
  vh = (t -> intnum(w=-a,a,v(w)*cos(t*w)));
  arch = sum(j=0,99, intnum(t=10*j,10*j+10, vh(t)^2*k(t)*sin(t*L)^2));
  d = (8/Pi)*arch + 2*L*E;
  printf("y=%.3f a=%.5f  (8/pi)arch/E=%.5f  2log2=%.5f  deficit/E=%.5f\n", y, a, (8/Pi)*arch/E, 2*L, d/E);
}
for(i=1,4, run(4 + 2*i/10 - 1/100));
\\ the proof's constant with a <= 1/8, k > -5.39 on [0,5], k >= -0.249 on [5,13/2], k >= 0 beyond, pi > 3
a = 1/8; C = 8*(5*539/100*2*a*(51/4*a^2)^2 + 3/2*249/1000*2*a*(171/8*a^2)^2);
printf("X = %.5f, X/3 = %.5f, 2log2 - X/3 = %.5f\n", C, C/3, 2*log(2) - C/3);
printf("k(0)=%.5f k(5)=%.5f k(6.5)=%.5f\n", k(0), k(5), k(6.5));
