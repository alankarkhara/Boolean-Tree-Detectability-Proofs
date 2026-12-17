"""Read-once binary trees. Leaves label distinct variables by index.
A and O denote AND and OR. Bit j of a world is the truth of signed literal j."""
from itertools import product
from functools import lru_cache
from collections import Counter
import json
@lru_cache(None)
def trees(n,start=0):
 if n==1:return (start,)
 return tuple((op,l,r) for k in range(1,n) for op in 'AO'
              for l in trees(k,start) for r in trees(n-k,start+k))
def suite(t,compact=True):
 if type(t)==int:return [[0],[1<<t]]
 op,l,r=t
 a,b=suite(l,compact),suite(r,compact)
 e=int(op=='A')
 out=[[],[]]
 x,y=a[e],b[e]
 if compact:
  out[e]=[x[i%len(x)]|y[i%len(y)] for i in range(max(len(x),len(y)))]
 else:out[e]=[i|y[0] for i in x]+[x[0]|j for j in y[1:]]
 out[1-e]=[i|y[0] for i in a[1-e]]+[x[0]|j for j in b[1-e]]
 return out
def truth(t,cols):
 if type(t)==int:return cols[t]
 op,l,r=t;x,y=truth(l,cols),truth(r,cols)
 return x&y if op=='A' else x|y
@lru_cache(None)
def variants(t,n):
 if type(t)==int:
  x=columns(n)[t];return x,x^((1<<(1<<n))-1)
 _,l,r=t
 return tuple(z for x,y in product(variants(l,n),variants(r,n)) for z in (x&y,x|y))
@lru_cache(None)
def columns(n):
 return tuple(sum(1<<w for w in range(1<<n) if w>>i&1) for i in range(n))
def cover(ds):
 @lru_cache(None)
 def go(todo):
  if not todo:return ()
  m=min(todo,key=int.bit_count);opts=[]
  while m:
   b=m&-m;m-=b
   opts.append((b.bit_length()-1,)+go(tuple(x for x in todo if not x&b)))
  return min(opts,key=len)
 s=set(ds);return go(tuple(sorted(x for x in s if not any(y!=x and y&x==y for y in s))))
def ordered(ts):
 # Outputs numbered from zero, with default len(ts).
 rows=[0]
 for t in reversed(ts):
  no,yes=suite(t)
  rows=yes+[no[j%len(no)]|rows[j%len(rows)] for j in range(max(len(no),len(rows)))]
 return rows
if __name__=='__main__':
 stats=[]
 for n in range(1,6):
  shapes=trees(n);pairs=Counter()
  for t in shapes:
   target=truth(t,columns(n));allv=variants(t,n)
   assert len(allv)==len(set(allv))==2**(2*n-1)
   ds=[target^v for v in allv if v!=target]
   for compact in [False,True]:
    no,yes=suite(t,compact);mask=sum(1<<i for i in no+yes)
    assert len(set(no+yes))==len(no+yes)<=n+1
    assert all((target>>i)&1==k for k,a in enumerate([no,yes]) for i in a)
    assert all(mask&d for d in ds)
   opt=len(cover(ds+[target,target^((1<<(1<<n))-1)])) if n<=5 else None
   pairs[len(no+yes),opt]+=1
  print(n,len(shapes),len(shapes)*len(ds),pairs)
  stats.append([n,len(shapes),len(shapes)*len(ds),[[a,b,v] for (a,b),v in pairs.items()]])
 json.dump(stats,open('results.json','w'),indent=1)
