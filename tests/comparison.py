from itertools import combinations, product
from trees import truth, columns, variants, trees, suite
from functools import lru_cache

@lru_cache(None)
def outputs(t,n,mode):
    # Functions represented as full truth tables in integer masks.
    U=(1<<(1<<n))-1
    const={0,U} if mode!='signed' else set()
    if type(t)==int:
        x=columns(n)[t]
        return const | ({x} if mode=='stuck' else {x,U^x})
    op,l,r=t
    return const | {a&b if o=='A' else a|b for o in (op if mode=='stuck' else 'AO')
                    for a,b in product(outputs(l,n,mode),outputs(r,n,mode))}

def differences(t,n,mode):
    y=truth(t,columns(n))
    return [y^x for x in outputs(t,n,mode) if x!=y]
def mask(rows):
    return sum(1<<sum(int(c)<<i for i,c in enumerate(s)) for s in rows)
def passed(ds,m):
    return all(d&m for d in ds)
modes=['signed','stuck','mixed']
for t,n,rows in [(('A',0,1),2,['11','10','00']),
                  (('A',('O',0,1),('O',2,3)),4,['1010','0101','0010','0100'])]:
    ds=[differences(t,n,k) for k in modes]
    y=truth(t,columns(n))
    def test(m):
        return tuple(int(bool(y&m and ~y&m) and passed(d,m)) for d in ds)
    print(rows,'passes',test(mask(rows)))
    assert test(mask(rows))==((1,0,0) if n==2 else (0,1,0))
    assert not any(any(test(sum(1<<i for i in c))) for c in combinations(range(2**n),len(rows)-1))
    counts=[0]*4
    for c in combinations(range(2**n),len(rows)):
        a,b,d=test(sum(1<<i for i in c))
        for j,k in enumerate((a,b,a*b,d)):counts[j]+=k
    print('minimum suites (signed, stuck, both separately, mixed)',counts)
tot=0
for n in range(1,6):
    N=0
    for t in trees(n):
        r,s=suite(t)
        d=differences(t,n,'mixed')
        assert passed(d,sum(1<<i for i in r+s))
        N+=len(d)
    print(n,len(trees(n)),N)
    tot+=N
print('total mixed comparisons',tot)
