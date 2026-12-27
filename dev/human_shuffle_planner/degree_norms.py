"""Norms of r riffles of a pile on statistics of exactly k cards, for every k.

With a = 2^r and d descents the likelihood ratio is prod_i (1 + (s-1-d-i)/a).  Its term of order a^-j is a polynomial of degree j in d, and d
is a sum of functions of two cards, so the term is a sum of functions of 2j cards: it vanishes in every degree above 2j.  Degree k therefore
sees only the terms with j >= m = ceil(k/2), and with chi(s, r, m) their mean square and dims(s)[k] the least dimension in degree k

    norm on degree k <= sqrt(chi(s, r, ceil(k/2)) / dims(s)[k]).
"""
from fractions import Fraction as F
from math import factorial, sqrt
from functools import lru_cache
def eul(s):  # orders of s cards by number of descents
    a=[1]
    for m in range(2,s+1): a=[(k+1)*(a[k] if k<len(a) else 0)+(m-k)*(a[k-1] if k else 0) for k in range(m)]
    return a
@lru_cache(None)
def coef(s): # coef[d][j] of a^-j in prod_i (1+(s-1-d-i)/a)
    out=[]
    for d in range(s):
        p=[1]
        for i in range(s):
            x=s-1-d-i; p=[(p[j] if j<len(p) else 0)+x*(p[j-1] if j else 0) for j in range(len(p)+1)]
        out.append(p)
    return out
@lru_cache(None)
def chi(s,r,m):
    a=2**r; t=0
    for e,p in zip(eul(s),coef(s)):
        x=sum(p[j]*a**(s-j) for j in range(m,s+1)); t+=e*x*x
    return F(t,a**(2*s)*factorial(s))
@lru_cache(None)
def dims(s): # least dimension of each degree, all partitions of s
    best={}
    def go(rem,mx,parts):
        if rem==0:
            c=[0]*parts[0]
            for x in parts:
                for j in range(x): c[j]+=1
            h=1
            for i,x in enumerate(parts):
                for j in range(x): h*=x-j+c[j]-i-1
            k=s-parts[0]; d=factorial(s)//h
            if d<best.get(k,d+1): best[k]=d
            return
        for x in range(min(rem,mx),0,-1): go(rem-x,x,parts+[x])
    go(s,s,[]); return best


def norm(s,r,k): return sqrt(chi(s,r,(k+1)//2)/dims(s)[k])


def two_row_square(s, r, k):
    """Squared HS norm bound on the shape (s-k,k).

    A product of j descent indicators has subset degree at most j when
    2j <= floor(s/2). Otherwise use the general 2j bound. See the subset
    lemma in docs/planning/proof-strategies/2026-12-26-two-full-piles.md.
    """
    from math import comb
    if not 1 <= k <= s // 2:
        raise ValueError("need a nontrivial two-row shape")
    order = max((k + 1) // 2, min(k, s // 4 + 1))
    return chi(s, r, order) / (comb(s, k) - comb(s, k - 1))
