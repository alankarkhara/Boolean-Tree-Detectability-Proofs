"""Independent truth-table check and compressed range check for the fork theorem."""
from separation import shapes
from profiles import leaf,step,gap,cache
from itertools import product

def scan(t):
    if isinstance(t,str): return set(),False,1,1
    g,l,r=t
    a,b,p,q=scan(l)
    c,d,u,v=scan(r)
    return (a|c|{g},b or d or bool((a&c)-{g}),
            max(p,u) if g=='&' else p+u,q+v if g=='&' else max(q,v))

@cache
def profile(t):
    if isinstance(t,str):return leaf()
    g,l,r=t
    return step(g,profile(l),profile(r))

def tables(n):
    full=(1<<(1<<n))-1
    @cache
    def f(t,k):
        out={0,full} if k in 'KM' else set()
        if isinstance(t,str):
            x=sum(1<<i for i in range(1<<n) if i>>(ord(t)-97)&1)
            out.add(x)
            if k in 'SM':out.add(full^x)
        else:
            g,l,r=t
            for a,b in product(f(l,k),f(r,k)):
                if g=='&' or k in 'SM':out.add(a&b)
                if g=='|' or k in 'SM':out.add(a|b)
        return out
    def inspect(t):
        y,=f(t,'T')
        requirements=sorted({y^v for v in f(t,'S')|f(t,'K') if v!=y},key=int.bit_count)
        small=[]
        for a in requirements:
            if not any(a&b==b for b in small):small.append(a)
        return any(not any(d&b==b for b in small) for d in (y^v for v in f(t,'M') if v!=y))
    return inspect

if __name__=='__main__':
    for n in range(1,7):
        test=tables(n) if n<=5 else None
        total=hits=0
        for t in shapes('abcdef'[:n]):
            _,v,p,q=scan(t)
            assert v==(p+q<n+1)==gap(profile(t)),t
            if test:assert test(t)==v,t
            total+=1
            hits+=v
        print(n,total,hits,'tables+profiles' if test else 'profiles',flush=True)
