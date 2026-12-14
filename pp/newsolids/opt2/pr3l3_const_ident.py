"""B3 (12/02): checks with sympy that the "terms without u" dropped in the local check of pr3l3 are exact combinations of G1 to G4.
This answers a remark of ChatGPT (an AI reading of the argument): the interval assert (the interval contains 0) alone does not show that a term is exactly 0.
The 3 widths are identically G2/r, G3/r and G3/r + G1. For the 2 variants of facet 4 (z from v3 or v5), 2r·P - G4 is a sum of polynomial multiples of G1, G2, G3.
Hence all of them are 0 at the exact root (q*, s*)."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp, numpy as np
import pr3l3_cert_ns5g as C
X,Y,Z,S,RR = C.X,C.Y,C.Z,C.S,C.RR
G1,G2,G3,G4 = C.system()
red = lambda e: sp.expand(sp.rem(sp.Poly(sp.expand(e), RR), sp.Poly(RR**2-3, RR)).as_expr())
M = C.Msym(X,Y,Z); N = 1+X*X+Y*Y+Z*Z
MV = [M*sp.Matrix(v) for v in C.VS]
# constant terms of the widths (× r, reduced with r^2=3)
w = [MV[4][0]-MV[1][0]-S*N, MV[0][2]-MV[3][2]-S*N, MV[0][2]-MV[5][2]-S*N]
assert red(w[0]*RR - G2) == 0
assert red(w[1]*RR - G3) == 0
assert red(w[2]*RR - G3 - G1*RR) == 0
print('3 widths: identically equal to G2/r, G3/r, G3/r + G1')
# constant terms of facet 4: signs at R*
x0,y0,z0 = (float(c) for c in C.X0[:3])
Rf = np.array(C.Msym(x0,y0,z0).tolist(), float)/(1+x0*x0+y0*y0+z0*z0)
af = Rf @ np.array([float(sp.N(sp.sympify(c).subs(RR, sp.sqrt(3)))) for c in C.N4])
print('a4(R*) =', af)
sg = [1 if v>0 else -1 for v in af]
mins = {0:{1:[1],-1:[4]},1:{1:[2],-1:[5]},2:{1:[3,5],-1:[0]}}
a = M*sp.Matrix(C.N4); b = 1/(2*RR)
for vsel in itertools.product(*[mins[i][sg[i]] for i in range(3)]):
    P = sum(a[i]*(N*S*sg[i]/2 + MV[vsel[i]][i]) for i in range(3)) - N*N*b
    D = red(P*2*RR - G4)
    # can D be removed by a combination of G1, G2, G3: substitute x = -yz and eliminate s
    E = red(D + a[0]*G2 + a[2]*G3)
    if vsel[2] == 5:   # for v5 a multiple of G1 remains: find the quotient by division and check that the remainder is 0
        q_, r_ = sp.div(sp.Poly(E, X, Y, Z, S, RR), sp.Poly(G1, X, Y, Z, S, RR))
        assert r_.is_zero, r_
        print('  quotient for G1:', sp.factor(q_.as_expr()))
        E = red(E - G1 * q_.as_expr())
    assert E == 0, (vsel, E)
    print('vsel', vsel, '2r·P - G4 + a_x G2 + a_z G3 [- G1·c] = 0')
print('all exactly 0 (combinations of G1 to G4)')
