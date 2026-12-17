"""Independent exhaustive checker. No imports from the tree optimizer.
Represent each assignment in lexical ABCD order, leftmost variable first."""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
def shapes(s):
    if len(s)==1:
        yield s
    for j in range(1,len(s)):
        for l,r,op in product(shapes(s[:j]),shapes(s[j:]),'&|'):
            yield (op,l,r)
def check(n):
    W=[''.join(bits) for bits in product('01',repeat=n)]
    names='ABCD'[:n]
    U=(1<<len(W))-1
    bit={w:1<<i for i,w in enumerate(W)}
    def mask(strings):
        return sum(bit[w] for w in strings)
    @lru_cache(None)
    def funcs(t,mode):
        s={0,U} if mode in ('K','M') else set()
        if type(t)==str:
            x=mask(w for w in W if w[names.index(t)]=='1')
            s.add(x)
            if mode in ('S','M'):s.add(U^x)
        else:
            op,l,r=t
            for a,b in product(funcs(l,mode),funcs(r,mode)):
                if op=='&' or mode in ('S','M'):s.add(a&b)
                if op=='|' or mode in ('S','M'):s.add(a|b)
        return s
    tally=Counter()
    for t in shapes(names):
        tally['trees']+=1
        y,=funcs(t,'reference')
        def tests(mode):
            return {u^y for u in funcs(t,mode) if u!=y}
        s,k,m=map(tests,'SKM')
        # Incorporate both output classes for every criterion.
        s.update((y,U^y))
        assert s|k<=m
        def passes(d,r):return all(z&r for z in d)
        # No separating suite exists if every mixed difference contains
        # a difference required by a separate criterion (and conversely).
        weak=[z for z in m if not any(z&a==a for a in s|k)]
        tally['trees_with_gap']+=int(bool(weak))
        if n<=3:
            assert not weak
            for r in range(U+1):
                tally['subsets']+=1
                assert passes(s|k,r)==passes(m,r)
        else:
            for size in range(5):
                for rows in combinations(W,size):
                    tally['subsets']+=1
                    r=mask(rows)
                    assert passes(s|k,r)==passes(m,r)
        if t==('&',('|','A','B'),('|','C','D')):
            r=mask(['1000','0010','0110','1101','1011'])
            v=mask(w for w in W if w[1]=='1' or w[2:]=='11')
            assert v in funcs(t,'M') and v not in funcs(t,'S')|funcs(t,'K')
            assert passes(s,r) and passes(k,r) and not passes(m,r)
            assert y!=v and (y^v)&r==0
            print('Missed mixed differences:',[w for w in W if bit[w]&(v^y)])
            print('Five-row example, remaining undetected mixed functions:',sum(not(z&r) for z in m))
    print(n,dict(tally))
if __name__=='__main__':
    for n in range(1,5):check(n)
