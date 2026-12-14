"""Counts the real roots of the factors of the eliminants of pr3l3 in the Krawczyk box (called by pr3l3_cert_ns5k.py roots)."""
import os, sys, pickle; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sympy as sp, mpmath as mp
import pr3l3_cert as C
X,Y,Z,S,RR=C.X,C.Y,C.Z,C.S,C.RR
b=pickle.load(open(os.path.join(HERE, 'pr3l3_box.pkl'),'rb'))
zlo,zhi=[sp.Rational(v) for v in b[2]]; slo,shi=[sp.Rational(v) for v in b[3]]
pad=sp.Rational(1,10**40); zlo-=pad; zhi+=pad; slo-=pad; shi+=pad
G1,G2,G3,G4=C.system(); sub={X:-Y*Z}
Nq=sp.expand((1+X*X+Y*Y+Z*Z).subs(sub)); g2,g3,g4=(sp.expand(G.subs(sub)) for G in (G2,G3,G4))
red=lambda e: sp.expand(sp.rem(sp.Poly(sp.expand(e),RR),sp.Poly(RR**2-3,RR)).as_expr())
A=red(g3-g2); P=sp.expand(g2+S*Nq*RR); c1=g4.coeff(S,1); c0=sp.expand(g4-c1*S)
B=red(sp.expand(c1*P+c0*Nq*RR)*RR)
Rz=C.norm_r(red(sp.resultant(sp.Poly(A,Y),sp.Poly(B,Y)).as_expr()))
print('lcY A,B:', sp.Poly(A,Y).LC(), '|', sp.factor(sp.Poly(B,Y).LC()))
fz=sp.factor_list(sp.Poly(Rz,Z))[1]
for f,e in fz: print('zfac deg',f.degree(),'roots in z-int',f.count_roots(zlo,zhi))
f=[f for f,e in fz if f.count_roots(zlo,zhi)>0]; assert len(f)==1; f=f[0]
Cc=red(S*Nq*RR-P); Gs=red(sp.resultant(sp.Poly(A,Y),sp.Poly(Cc,Y)).as_expr())
H=C.norm_r(red(sp.resultant(sp.Poly(f.as_expr(),Z),sp.Poly(Gs,Z)).as_expr()))
for g,e in sp.factor_list(sp.Poly(H,S))[1]: print('sfac deg',g.degree(),'roots in s-int',g.count_roots(slo,shi))
g=sp.Poly(C.POLY16[::-1] and sum(c*S**(16-i) for i,c in enumerate(C.POLY16)),S)
print('g real roots total',g.count_roots(),' above s-int',g.count_roots(shi,None) if False else g.count_roots(shi,10**6))
print('N>=1 trivially; s-int',float(slo),float(shi))
