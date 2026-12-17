from trees import *
def scan(t,n):
 tar=truth(t,columns(n));U=(1<<(1<<n))-1
 ds=set(tar^x for x in variants(t,n) if tar!=x)|{tar,tar^U}
 keep=[]
 for x in sorted(ds,key=int.bit_count):
  if all(x&y!=y for y in keep):keep.append(x)
 @lru_cache(None)
 def go(todo,k):
  if not todo:return ()
  pack=0;cnt=0
  for d in todo:
   if d&pack==0:
    pack|=d;cnt+=1
    if cnt>k:return None
  m=todo[0]
  while m:
   b=m&-m;m-=b
   z=go(tuple(x for x in todo if not x&b),k-1)
   if z is not None:return (b.bit_length()-1,)+z
 return go(tuple(keep),sum(map(len,suite(t)))-1)
def canonical(t):
 if type(t)==int:return 'x'
 op,l,r=t
 return op+''.join(sorted([canonical(l),canonical(r)]))
if __name__=='__main__':
 for n in [6,7]:
  seen=set()
  for t in trees(n):
   if t[0]=='O' or canonical(t) in seen:continue
   seen.add(canonical(t))
   z=scan(t,n)
   if z:print('FOUND',t,z,suite(t),flush=True);quit()
  print(n,len(seen),flush=True)
