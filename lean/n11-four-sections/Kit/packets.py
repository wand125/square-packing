"""Unsigned base-2 columns, saved endpoints, command words and role checks.
This unpacks the distributed Lean literals. It executes no generated source.
"""
import re,struct,itertools
from functools import lru_cache
from collections import Counter
S=3877084
unit=1000000
def valid(v):return v[0]<=v[1] and v[2]<=v[3] and v[4]<=v[5] and v[6]<=v[7]
def bounded(v):
    return all(0<=x<=(S if j<4 else 2*S)for j,x in enumerate(v))
@lru_cache(None)
def normal(n,i):
    assert 0<=i<=n and n>0
    x,y,d=n*n-i*i,2*n*i,n*n+i*i
    assert x*x+y*y==d*d
    return x,y,d
@lru_cache(None)
def axes(n,k,l,h):
    # Four endpoint normals, each with its three quarter-turns.
    assert k<n and 0<=l<h<=n
    out=[]
    for i,a,b,g in [(k,l,h,1),(k+1,l,h,1),(l,k,k+1,h-l),(h,k,k+1,h-l)]:
        x,y,d=normal(n,i)
        def width(j):
            u,v,e=normal(n,j)
            return (x*u+y*v+abs(x*v-y*u))*unit//e
        t=d*unit
        if not l<=k<h:t=(t+min(width(a),width(b)))//2
        H=t+(-unit*d*g*g)//(2*n*n)
        assert 0<H<=2*unit*d
        for _ in range(4):
            out.append((x,y,H))
            x,y=-y,x
    return tuple(out)
def rotate(u,k):
    x,y=u
    for _ in range(k):x,y=S-y,x
    return x,y
dots=[rotate(u,k)for u in ((999000,999000),(S//2,810000),(1700000,1700000))for k in range(4)]
EMPTY=(S,0,S,0,2*S,0,2*S,0)
LIMIT=(1<<23)-1
def num(x):return int(x,0)
def at(x,i,w):return (x>>i)&((1<<w)-1)
def inside(A,B):
    return A==EMPTY or all(l<=a<=b<=r for a,b,l,r in zip(A[::2],A[1::2],B[::2],B[1::2]))
def union(sets):
    keep=[q for q in sets if q!=EMPTY]
    return tuple((min if i%2==0 else max)(z)for i,z in enumerate(zip(*keep))) if keep else EMPTY

def pack(v):return sum(a<<(25*i) for i,a in enumerate(v))
def columns(piece):
    def raw(r,k):
        if k==8:return int(r[3])<<24
        v=r[2][k]
        return 2*(v if not k%2 else LIMIT-v)
    return [pack(raw(r,k) for r in piece) for k in range(9)]
def unpack(row,p):
    out=[]
    for c,w in enumerate(row):
        v=at(w,25*p,25)
        assert v%2==0 and v<1<<24
        out.append((LIMIT-v//2) if c%2 else (v//2))
    return tuple(out)
def patch(x,v,m,h):
    if v==0:return x
    cnt=v&255
    if not cnt:return v>>8
    a=at(v,8,13);b=at(v,21,4);s=at(v,25,4);w=at(v,29,5)
    assert 0<w<=25
    r=v>>34;pos=delta=0
    for _ in range(cnt):
        pos+=at(r,0,b);length=a+at(r,b,s);r>>=b+s
        delta+=at(r,0,length)<<(pos*w);r>>=length
    assert not r and not delta>>(w*m)
    fields=pack(at(delta,j*w,w)for j in range(m))
    assert fields==spread(w,delta)
    return x+(fields<<(24 if h==8 else 1))

def dictionary(book):
    w=book&15;m=at(book,4,11);bit=at(book,15,17)
    assert 0<w<=11
    rows=[]
    for u in range(8):
        fields=at(book,32+38*u,38)
        last=fields&2047;start=at(fields,11,17);stride=at(fields,28,7);mode=fields>>35
        assert len(rows)<=last<=m
        while len(rows)<last:
            line=at(book,start+stride*len(rows),stride)
            if not mode:idx=[line]*10
            elif mode==7:idx=[at(line,8*j,8)for j in range(10)]
            elif mode<=2:
                pool=line>>(9*mode)
                idx=[at(pool,8*at(line<<mode,mode*j,mode),8)for j in range(10)]
            else:idx=[(line&255)+at(line,8+j*mode,mode)for j in range(10)]
            rows.append([idx])
    assert len(rows)==m
    v=book>>bit
    assert v==0
    return w,rows
def bound_group(row,idx):
    v=[]
    for k,p in enumerate(idx):
        l,t,octagon,_=row[p]
        v.append(l+k if k<2 else octagon[k-2])
    return tuple(v)

tags=[[27,4],[31],[31],[23,8],[31],[31],[31],[15,16],[],[31],[31],[9,22]]
roles=[[0,8],[1],[2],[3,11],[4],[5],[6],[7,8],[],[9],[10],[8,11]]
avoid=[[[4,9,7],[0,4,7,9,10,11]],[[4,5,9]],[[5,6,10]],[[6,7,10],[6,3,7,8,9,10]],[[1,9]],[[1,2,9,10]],[[2,10]],[[9],[0,4,7,9,10,11]],[],[[4,1,5,8,10]],[[5,2,6,9,11]],[[0,4,7,9,10],[6,3,7,8,9,10]]]
post=[[0,47],[3],[3],[2,47],[0],[8],[0],[0,47],[],[31],[31],[15,47]]
def ones(m):return ((1<<(25*m))-1)//33554431
def spread(w,x):
    if not w:return 0
    for d in range(7,-1,-1):
        k=1<<d
        low=x&((((1<<6400)-1)//((1<<(50*k))-1))*((1<<(w*k))-1))
        x=low+((low^x)<<((25-w)*k))
    return x
def lengths(xs):
    return [len(row)for row in xs]
def ranks(inc):
    u=43557472234441965424307564606143227527169
    v=22301085486089920167905467806764065303363585
    return ((u*inc & v)*v)<<16
def roles_check(src):
    spec=src['TriSpec']
    pairs={int(i):[int(t),int(u)]for i,t,u in re.findall(r'\| (\d+) => if t=0 then (\d+) else (\d+)',spec)}
    geo=src['TriGeoNat'].replace(' half',' 1938542')
    assert [dots[int(j)]==(int(x),int(y)) for j,x,y in re.findall(r'\| (\d+) => pt (\d+) (\d+)',geo)]==[True]*12
    assert all(pairs.get(i,[31])==row for i,row in enumerate(tags)if row)
    assert lengths(tags)==lengths(roles)==lengths(avoid)==lengths(post)==[2,1,1,2,1,1,1,2,0,1,1,2]
    code=int(re.search(r'def extra .+? \((0x[0-9a-f]+) >>> ',src['TriMove'])[1],0)
    assert [[at(code,6*(2*i+t),6)for t in range(len(w))]for i,w in enumerate(tags)]==post
    guard=src['TriGuardNat'].split('def forbidden')[1].split('/--')[0]
    seen={int(i):[list(map(int,x.split(',')))for x in re.findall(r'\[([\d,]+)\]',v)]
          for i,v in re.findall(r'\| (\d+) => ([^\n]+)',guard)}
    assert [seen.get(i,[])for i in range(12)]==avoid
    assert all(at(ranks(i),16*j,4)==(i&((1<<j)-1)).bit_count()for i in range(256)for j in range(9))
    allpairs=list(itertools.product(range(12),repeat=2))
    order=(11,8,0,3,7)
    allowed=lambda z,q:z in order and (z,q)not in ((8,9),(11,10))
    grade=lambda z:(1,2,0)[z//4]
    rot=lambda i,j:4*(i//4)+(i+j)%4
    rev=lambda i:dots.index((dots[i][0],S-dots[i][1]))
    assert all(any(allowed(rot(i,d),rot(j,d))for d in range(4))for i,j in allpairs)
    assert all(allowed(rev(i),rev(j))for i,j in allpairs if allowed(i,j))
    rows=swaps=used=pairs=blocked=0
    for z,q in allpairs:
        if not allowed(z,q) or grade(z)>grade(q):continue
        rows+=1
        y=11 if (z,q)==(8,11) else z
        swaps+=int(y!=z)
        actual=[i for i in range(12)if i!=8]
        tag=lambda i,z:int(not (tags[i][0]>>order.index(z))&1)
        m={i:roles[i][tag(i,z)]for i in actual}
        assert set(m.values())==set(range(12))-{z}
        for i in actual:
            t=tag(i,y)
            assert not(i==7 and t==0) or m[i]==7
            inside={m[i]}|({z}if m[i]==q else set())
            assert roles[i][t] in inside and inside.isdisjoint(avoid[i][t])
            used+=1;blocked+=len(avoid[i][t])
            for j in actual:
                assert tags[i][t]&tags[j][tag(j,y)]
                pairs+=(i!=j)
    assert (rows,swaps,used,pairs,blocked)==(42,1,462,4620,1602)
    return dict(oriented=rows,swap=swaps,pieces=used,partners=pairs,forbidden=blocked)
def recover(v,atlas,m):
    p=at(v,0,17)
    w=at(v,17,5)
    lo=at(v,23,23)
    sign=1-2*at(v,22,1)
    direct=pack(2*(lo+sign*at(atlas,p+w*j,w))for j in range(m))
    assert direct==2*(lo*ones(m)+sign*spread(w,at(atlas,p,m*w)))
    return direct
def entry(text,n,prev,start):
    values={k:int(v,0)for k,v in re.findall(r'^def (\w+) : Nat := (0x[0-9a-f]+|\d+)$',text,re.M)}
    cells=re.search(r'^def s'+str(n)+r' : Board := board \[(.*)\]$',text,re.M)[1].split(',')
    assert len(cells)==12
    pieces=[];plans=[]
    for i,v in enumerate(cells):
        out=[]
        if i==8:
            assert v=='blank';plans.append(0);pieces.append(out);continue
        if prev is None:
            assert v.startswith('initialPack ')
            atlas,m,b,plan,angular,*codes=(values[k]if k in values else int(k,0) for k in v.split()[1:])
            assert 0<b<=m<=256 and len(codes)==8
            ws=[recover(c,atlas,b)+(recover(c>>46,atlas,m-b)<<(25*b))for c in codes]
            for p in range(m):
                k=at(angular,25*p,25)
                assert not k%2 and 0<=k//2<n
                out.append([k//2,int(p>=b),unpack(ws,p),False])
        else:
            assert v.startswith(f'children (z{start}.out {i}) ')
            plan,*corrections=map(lambda a:int(a,0),v.split(') ')[1].split())
            out=[[2*k+j,t,A,False]for k,t,A,d in prev[i]if not d for j in (0,1)]
            cols=[patch(a,c,len(out),0)for a,c in zip(columns(out),corrections,strict=False)]
            assert len(corrections)==len(cols)==8
            for p,row in enumerate(out):row[2]=unpack(cols,p)
            raw=columns(prev[i])
            assert len(prev[i])<=256
            for p in range(len(prev[i])+1):
                expected=2*sum(not gone for _,_,_,gone in prev[i][:p])
                actual=2*(p-at(2*raw[8]*ones(len(prev[i])),25*p,25))
                assert expected==actual
            cleared=[k for k,t,A,d in prev[i]if not d]
            twin=pack(2*k for k in cleared for _ in (0,1))
            assert pack(2*k for k,t,A,d in out)==2*twin+67108864*(ones(len(out))//33554433)
        assert len(out)<=256 and all(bounded(A) and valid(A) for k,t,A,d in out)
        plans.append(plan);pieces.append(out)
    return pieces,plans

def rect(l,r,b,u):return (l,r,b,u,l+b,r+u,l+S-u,r+S-b)
def partition(n):
    for i,x in enumerate(tags):
        for t in range(len(x)):
            for k in range(n):yield i,t,k,n*t+k,rect(0,S,0,S)
def children(pieces):
    for i,row in enumerate(pieces):
        live=0
        for p,(k,t,A,dead)in enumerate(row):
            if dead:continue
            q=live
            yield i,t,2*k,2*q,A
            yield i,t,2*k+1,2*q+1,A
            live+=1

def literal_slots(w,v):
    if not w:return [v&255]*10
    if w==7:return [at(v,8*j,8)for j in range(10)]
    if w>=3:return [(v&255)+at(v,8+w*j,w)for j in range(10)]
    pool=v>>(9*w)
    return [at(pool,8*at(v<<w,w*j,w),8)for j in range(10)]

def covered(j,row,tag,groups,st):
    # Use ordinary comparisons on each slot separately, without packed tricks.
    count=0
    for k,t,A,dead in row:
        if dead or not tags[j][t]&tag:continue
        count+=1
        for g in groups:
            if g[0]<=k<g[1] and g[2]<=A[0] and A[1]<=g[3] and g[4]<=A[2] and A[3]<=g[5] and \
             g[6]<=A[4] and A[5]<=g[7] and g[8]<=A[6] and A[7]<=g[9]:
                break
        else:raise AssertionError((j,k,t,A))
    assert bool(count)==bool(groups)
    st['covered']+=count
def restore(pieces,patches):
    out=[columns(row)for row in pieces]
    seen=set()
    items=re.findall(r'\((\d+),\[([0-9a-fx,]+)\]\)',patches)
    assert patches=='['+','.join('('+p+',['+w+'])'for p,w in items)+']'
    for p,values in items:
        i=int(p)
        assert i<12 and i not in seen and i!=8
        seen.add(i)
        for j,x in enumerate(values.split(',')):out[i][j]=patch(out[i][j],num(x),len(pieces[i]),j)
    return out
