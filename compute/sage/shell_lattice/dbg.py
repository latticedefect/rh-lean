import json, math, cmath, sys
from fractions import Fraction as Fr
import numpy as np
p=int(sys.argv[1]); J=json.load(open("sl_%d.json"%p))
def M(a): return np.array([[Fr(x) for x in r] for r in a],dtype=object)
z3=cmath.exp(2j*math.pi/3)
for P in J["pairs"]:
    Gp,Gm,r=M(P["Gplus"]),M(P["Gminus"]),M(P["r"])
    print(P["ia"],P["ib"],"G+",P["Gplus"],"G-*108/p",[[str(Fr(x)*108/p) for x in row] for row in P["Gminus"]],"r",P["r"])
def enum(G,bound,R):
    out=[]
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            q=G[0][0]*x*x+2*G[0][1]*x*y+G[1][1]*y*y
            if q<=bound: out.append((x,y,q))
    return out
tot={}
for P in J["pairs"]:
    Gp,Gm,r=M(P["Gplus"]),M(P["Gminus"]),M(P["r"])
    det=Gp[0][0]*Gp[1][1]-Gp[0][1]**2
    Gi=[[27*Gp[1][1]/det,-27*Gp[0][1]/det],[-27*Gp[0][1]/det,27*Gp[0][0]/det]]
    Gj=[[x*108/p for x in row] for row in Gm]
    w=z3**((P["ib"]-P["ia"])%3)
    for (x3,x4,j) in enum(Gj,4,200):
        if (x3,x4)==(0,0): continue
        c=[x3*r[0][0]+x4*r[1][0], x3*r[0][1]+x4*r[1][1]]
        for (y1,y2,m) in enum(Gi,4,200):
            ph=(y1*c[0]+y2*c[1])%1
            tot[(int(j),int(m))]=tot.get((int(j),int(m)),0)+w*cmath.exp(2j*math.pi*float(ph))
            if (j,m)==(1,1): print("pair",P["ia"],P["ib"],"beta",(x3,x4),"xi",(y1,y2),"phase",ph)
for k in sorted(tot): print(k, tot[k])
