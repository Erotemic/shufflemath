"""Two halves, 7, 11, 7 riffles, with miscounts: a floating-point lead, not a proof.

The split and all packets of both swaps may be off, each on its own, so the piles change size.  The bound is that of
docs/planning/proof-strategies/2026-12-26-ends-in-mean-square.md with one table of counts for each swap.
"""
import itertools
from concurrent.futures import ProcessPoolExecutor
from math import comb,sqrt,factorial
from functools import lru_cache
from fractions import Fraction as F
E=[[1]]
for n in range(2,60):
    p=E[-1]; E.append([(k+1)*(p[k] if k<len(p) else 0)+(n-k)*(p[k-1] if k else 0) for k in range(n)])
@lru_cache(None)
def law(s,r):
    a=2**r; return [float(F(comb(a+s-1-d,s)*factorial(s),a**s)) if a+s-1-d>=s else 0. for d in range(s)]
@lru_cache(None)
def tv(s,r): return sum(e*abs(x-1) for e,x in zip(E[s-1],law(s,r)))/factorial(s)/2
@lru_cache(None)
def second(s,r):
    a=2**r; x=law(s,r); return sqrt(sum(e/factorial(s)*(y-1-(s*(s-1-2*d))/(2*a))**2 for d,(e,y) in enumerate(zip(E[s-1],x))))
def front(s,t,r):
    v=sqrt(2*t*(s-t)/(s*(s-1))); return 1+(s*v/(2*2**r)+second(s,r))**2
def focus(N,m,a,c):  # a of m stay in pile 1, c of the other m' join it
    n=N-m; m1=a+c
    return comb(N,m1)/(comb(m,a)*comb(n,c))
def lev(N,m,a,c):
    n=N-m; m1=a+c; n1=N-m1; p=a/m;q=c/n
    s1=(p-q)**2*(m*n)/(m1*n1)
    lam=a*(a-1)/(m*(m-1))-2*p*q+c*(c-1)/(n*(n-1))
    s2=lam**2*(m*(m-1)*n*(n-1))/(m1*(m1-1)*n1*(n1-1))
    fo=focus(N,m,a,c)
    s3=(fo-1)/min(comb(N,j)-comb(N,j-1) for j in range(3,min(m,n,m1,n1)+1))
    return s1,s2,s3
def bound(N,m,s1,s2,r,nu):
    (a,c),(a2,c2)=s1,s2; m1=a+c; n=N-m
    X=front(m,a,r[0])*front(n,c,r[0])*focus(N,m,a,c)
    l=max(lev(N,m1,a2,c2)); t=tv(m1,r[1])+tv(N-m1,r[1])
    return t+sqrt((X-1)*(l+nu))/2,t,X,l


NU = 8620700 / 10 ** 10  # what 7 riffles of 54 cards keep (`riffle_54`): no pile gets bigger, and smaller ones keep less


def worst(N):
    out = []
    for e in (1, 2):
        R, h, best = range(-e, e + 1), (N + 1) // 2, (0,)
        for d, x, y, x2, y2 in itertools.product(R, repeat=5):
            m = h + d
            a, c = (m + 1) // 2 + x, (N - m) // 2 + y
            m1 = a + c
            z = bound(N, m, (a, c), ((m1 + 1) // 2 + x2, (N - m1) // 2 + y2), (7, 11, 7), NU)[0]
            best = max(best, (z, N, m, a, c, x2, y2))
        out.append(best)
    return out


if __name__ == '__main__':
    with ProcessPoolExecutor() as ex:
        rows = list(ex.map(worst, range(51, 101)))
    for i in (0, 1):
        print('all counts off by up to', i + 1, ': worst (bound, cards, first pile, kept, received, second swap off by)', max(r[i] for r in rows))
