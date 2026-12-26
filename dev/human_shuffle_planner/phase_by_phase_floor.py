#!/usr/bin/env python3
"""How few passes could a phase-by-phase proof allow for 100 cards in two piles?  Floating point: a lead, not a bound.

`planTV` (`Shufflemath/HumanTime/Damping.lean`) adds the errors of the phases, each times what the others leave of it.  Here every
single error gets the best treatment that method seems to offer: end phases seen through the neighbouring exchange (`front`, `back`),
inner phases from both sides.  Errors before an exchange keep "first card and last card from different halves": the sum over
neighbours telescopes.  Errors behind one keep the junction of the two halves.  The last lines also drop second-order terms.
"""
from math import factorial,sqrt,comb
from fractions import Fraction as F
from itertools import product
m=50; k=25
eul=[1]
for s in range(2,m+1): eul=[(d+1)*(eul[d] if d<len(eul) else 0)+(s-d)*(eul[d-1] if d>0 else 0) for d in range(s)]
full={};sec={}
for r in range(7,17):
    a=2**r; D=[F(comb(a+m-1-d,m)*factorial(m),a**m)-1 for d in range(m)]
    full[r]=float(sum(F(eul[d],factorial(m))*abs(D[d]) for d in range(m))/2)
    sec[r]=float(sum(F(eul[d],factorial(m))*abs(D[d]-F(m*(m-1-2*d),2*a)) for d in range(m))/2)
v=sqrt((2*k+1)/(3*k*k)); u=2*k*k/(m*(m-1))      # junction behind an exchange; first card against last card before one
back=lambda r: m*v/(4*2**r); front=lambda r: m*u/(4*2**r)
far2,far3=0.0024841776,2.576e-5
def best(eps,phases,second):
    out=None
    for p in product(range(8,17),repeat=phases):          # same passes for both piles
        e=[2*full[r] for r in p]; q=[second*2*sec[r] for r in p]
        if phases==3:
            t=far2+(2*front(p[0])+q[0])+q[1]+(2*back(p[2])+q[2])+2*e[0]*min(e[1],2*back(p[1])+2*sec[p[1]])+2*e[1]*(2*back(p[2])+2*sec[p[2]])
        else:   # end phases damped by two exchanges; inner ones seen from both sides
            t=far3+2*far2*(e[0]+e[3])+q[1]+q[2]+2*e[0]*(2*back(p[1])+2*sec[p[1]])+2*e[1]*(2*back(p[2])+2*sec[p[2]])+2*e[2]*(2*back(p[3])+2*sec[p[3]])
        if t<=eps and (out is None or sum(p)<sum(out[0])): out=(p,t)
    return out
for eps,ph in ((.01,3),(.001,4)):
    for second in (1,0):
        p,t=best(eps,ph,second); R=2*sum(p); C=2*ph-1; T=3*R+4*C+ph
        print(eps,'second-order terms','kept' if second else 'set to 0',p,'TV %.5f'%t,'passes',R,'seconds',T,'X at L=55 %.2f'%(T/55))
