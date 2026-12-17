"""Build an actual mixed edit at the first fork and check the lifted suite."""
from criterion import scan,shapes,cache
from itertools import product

def edit(t,g,left):
    if isinstance(t,str):return None
    op,a,b=t
    if op!=g:
        if left:return (op,int(g=='|'),b)
        return (g,a,b)
    u=edit(a,g,left)
    if u is not None:return (g,u,b)
    v=edit(b,g,left)
    if v is not None:return (g,a,v)

def run(n):
    cube=(1<<(1<<n))-1
    @cache
    def ev(t):
        if isinstance(t,int):return cube*t
        if isinstance(t,str):return sum(1<<i for i in range(1<<n) if i>>(ord(t)-97)&1)
        g,l,r=t
        return ev(l)&ev(r) if g=='&' else ev(l)|ev(r)
    @cache
    def rivals(t,k):
        s={0,cube} if k=='K' else set()
        if isinstance(t,str):
            s.add(ev(t))
            if k=='S':s.add(cube^ev(t))
        else:
            g,l,r=t
            for a,b in product(rivals(l,k),rivals(r,k)):
                if g=='&' or k=='S':s.add(a&b)
                if g=='|' or k=='S':s.add(a|b)
        return s
    def build(t):
        g,l,r=t
        a,b=edit(l,g,True),edit(r,g,False)
        if a is not None and b is not None:
            v=('|' if g=='&' else '&',a,b)
            return v,cube^(ev(t)^ev(v))
        if scan(l)[1]:
            u,d=build(l)
            return (g,u,r),d
        u,d=build(r)
        return (g,l,u),d
    count=0
    for t in shapes('abcdef'[:n]):
        if not scan(t)[1]:continue
        v,d=build(t)
        y=ev(t)
        assert y!=ev(v) and not ((y^ev(v))&d)
        assert y&d and (cube^y)&d
        for k in 'SK':
            assert all((z^y)&d for z in rivals(t,k) if z!=y),t
        count+=1
        rivals.cache_clear()
    return count

if __name__=='__main__':
    counts=[run(n) for n in range(1,7)]
    assert counts==[0,0,0,2,32,348]
    print('Constructed witnesses verified:',sum(counts),counts)
