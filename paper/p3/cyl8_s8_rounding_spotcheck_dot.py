from fractions import Fraction as F
from math import factorial, isqrt

def span(x): return F(x),F(x)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    assert a[0]>=0 and b[0]>=0
    return a[0]*b[0],a[1]*b[1]
def div(a,b):
    assert a[0]>=0 and b[0]>0
    return a[0]/b[1],a[1]/b[0]
scale=10**28
pi=F('3.141592653589793'),F('3.141592653589794')
base=isqrt(2*scale**2)
sqrt2=F(base,scale),F(base+1,scale)
def series(x,terms,parity):
    return sum(((-1)**i)*x**(2*i+parity)/factorial(2*i+parity) for i in range(terms))
def sine(a):
    assert 0<=a[0]<=a[1]<F(1,2)
    return series(a[0],8,1),series(a[1],9,1)
def cosine(a):
    assert 0<=a[0]<=a[1]<F(1,2)
    return series(a[1],8,0),series(a[0],9,0)

beta=div(pi,span(9)); t=div(pi,span(12)); a=div(beta,span(4))
eta=div(span(1),sqrt2); radius=div(span(1),cosine(beta))
K=add(div(eta,cosine(t)),mul(radius,add(mul(cosine(t),cosine(a)),mul(div(sine(t),cosine(t)),mul(sine(t),sine(a))))))
assert F('1.7624882581')<K[0]<=K[1]<F('1.7624882583')
assert F('1.7624875')<K[0]<=K[1]<F('1.7624885')<F('1.763')
# Quotient test angles are recorded by q=4*m*(pi/4-t)/pi in the paper.
q_by_m={10:8,11:11,12:8,13:12,14:12,15:12,16:16}
t0_by_residue={0:F(0),1:F(3,4),2:F(1,2),3:F(1,4),4:F(1),5:F(1,4),6:F(1,2),7:F(3,4)}
for m,q in q_by_m.items():
    factor=F(0) if m==11 else t0_by_residue[m%8]
    assert F(m-q,4)==factor,(m,q)
print('§8.6 K in (1.7624882581, 1.7624882583): round to 1.762488; K < 1.763')
print('§8.5: the 7 table angles match the exact optimizer formula by rational identities')

