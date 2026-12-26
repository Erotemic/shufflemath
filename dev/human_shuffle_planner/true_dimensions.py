#!/usr/bin/env python3
"""How few full routes would do if Lean knew the true dimensions of high degrees?  A probe, floating point.

Compares the present bounds of `Rates` (Shufflemath/HumanTime/PilePlans.lean) for few and middling degrees with
T_N / (dimension by the hook length formula) for high ones.  The least dimension for a first row of a cards is taken
at the shape that fills its rows greedily; that this is the minimum is assumed, not proved.

    python3 dev/human_shuffle_planner/true_dimensions.py
"""
from pile_numbers import *
from math import lgamma
T=log(10)
lf=lambda n: lgamma(n+1)/T
def logdim(l):
    # f = n! prod_{i<j}(l_i-l_j+j-i) / prod (l_i+p-i)!
    p=len(l); m=[x+p-1-i for i,x in enumerate(l)]
    return lf(sum(l))+sum(log(m[i]-m[j])/T for i in range(p) for j in range(i+1,p))-sum(lf(x) for x in m)
def least(n,p,a):
    """shapes with first row a: heuristic minimum = fill rows greedily, or the flattest"""
    best=1e9
    if a*p<n: return None
    rest=n-a; l=[a]
    while rest: x=min(l[-1],rest); l.append(x); rest-=x
    return logdim(l+[0]*(p-len(l)))
def study(rows,Rs,N,p):
    tr=traces(rows,range(1,N+1)); L=[-1e9]+[lg(tr[J]) for J in range(1,N+1)]
    lc=lambda a,b: lf(a)-lf(b)-lf(a-b)
    D={k:least(N,p,N-k) for k in range(1,N+1)}
    ks=[k for k in D if D[k] is not None]
    print('trN %.1f'%L[N],'dims',[(k,round(D[k],1)) for k in ks[::len(ks)//12]])
    low_of={}
    for k in ks:
        c=[0]
        if k<=60: c+=[L[J]+lg(overlap(N,J,k))-lc(J,k) for J in range(k,min(N,k+350)+1,1 if k<30 else 10)]
        c+=[L[J]+log10(J-k+1)-lc(J,k) for J in range(k,N+1) if k*(J-k)<=(N-k)**2]
        low_of[k]=min(c)
    print('weakest existing bound where dims are not better', max((min(low_of[k],0),k) for k in ks if low_of[k]<L[N]-D[k] and k>40))
    print('weakest overall k>40', max((min(low_of[k],L[N]-D[k]),k) for k in ks if k>40))
    for R in Rs:
        t={}
        for k in ks:
            low=low_of[k]
            share=min(lc(N,k)+L[k],L[N]); e=min(low,L[N]-D[k])
            t[k]=share+(R-1)*e
        m=max(t.values()); w=max(t,key=t.get)
        print('R',R,'TV 10^%.2f'%((m+log10(sum(10**(x-m) for x in t.values() if x>m-30))-log10(4))/2),'worst degree',w,flush=True)
if __name__ == '__main__':
    study([(20,[2]*10+[3]*10)],(2,3,4,5),1000,20)
    study([(10,[5]*10)],(2,3,4),500,10)
    study([(4,[12,12,13,13])],(1,2,3,4),200,4)
