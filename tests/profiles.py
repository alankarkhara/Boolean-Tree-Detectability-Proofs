from itertools import product
from functools import lru_cache
cache=lru_cache(None)
def bits(m):
    return [i for i in range(8) if m>>i&1]
def gate(g,a,b):
    return a&b if g=='&' else a|b
@cache
def join(g,h,k,a,b):
    z=0
    for x,y in product(bits(a),bits(b)):
        z |= 1<<((gate(g,x,y)&4)|(gate(h,x,y)&2)|(gate(k,x,y)&1))
    return z
def minimal(s):
    return frozenset(a for a in s if all(a&b!=b or a==b for b in s))
def leaf():
    def p(m,v):
        return sum(1<<(4*i+2*m[i]+v[i]) for i in range(2))
    x=(0,1)
    return frozenset((p(m,x),frozenset([p(m,(1,0))]),frozenset([p(m,v) for v in [(0,0),(1,1)]])) for m in product(range(2),repeat=2))
@cache
def combine(g,h,L,R):
    a,s,t=L
    b,u,v=R
    def edits(c,d,ops):
        return minimal({join(g,h,k,i,j) for i,j,k in product(c|{a},d|{b},ops) if (i,j,k)!=(a,b,g)})
    return join(g,h,g,a,b),edits(s,u,'&|'),edits(t,v,g)
def step(g,A,B):
    return frozenset(combine(g,h,L,R) for h,L,R in product('&|',A,B))
def gap(A):
    return any(a&36 and all(r&66 for r in s|t) for a,s,t in A)
