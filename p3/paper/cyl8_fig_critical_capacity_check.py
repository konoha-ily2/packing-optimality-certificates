"""Exact checks for the normalized CYL8 critical-capacity figure (rho=1)."""
from sympy import sqrt, simplify

a = 1/sqrt(2)
H = 1 + a
b = sqrt(2) - 1
poly = [(1,b),(b,1),(-b,1),(-1,b),(-1,-b),(-b,-1),(b,-1),(1,-b)]


def close(x, y):
    assert simplify(x-y) == 0, (x, y)


def check():
    close(H-a, 1)
    close(b+1, sqrt(2))
    for (x,y),(xx,yy) in zip(poly, poly[1:]+poly[:1]):
        close(x*x+y*y, 1+b*b)
        close((x-xx)**2+(y-yy)**2, (2*b)**2)
    for sign in (-1,1):
        for x,y in poly:
            assert bool(-H <= sign*a+x) and bool(sign*a+x <= H)
            assert bool(-H <= sign*a+y) and bool(sign*a+y <= H)
            t = simplify((2*sign*a+x+y)/sqrt(2))
            assert bool(0 <= sign*t) and bool(sign*t <= 2)
        close((sign*a+sign*a)/sqrt(2), sign)
    # Both the disk and octagon have unit support along (+1,+1)/sqrt(2).
    # The diagonal slice consequently has t-extent [-2,0] and [0,2].
    close((1+b)/sqrt(2), 1)
    assert bool(sqrt(2)*H > 2)
    for s in (-1,1):
        for v in (-1,1):
            zz = s*H/2 + v*H/2
            assert bool(-H <= zz) and bool(zz <= H)
    e, w = (1,0), (-a,-a)
    close(sum(q*q for q in w), 1)
    close(sum(x*y for x,y in zip(e,w)), -1/sqrt(2))
    print("CYL8 figure: octagon edges, containment, t-slices, tiers, signed normal dot product OK")


if __name__ == "__main__":
    check()

