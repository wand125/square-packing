"""Closed integer half-plane cuts from the four covectors.
Both variants are checked against the normalized targets read from the stream.
"""
from packets import S,axes,normal,valid,bounded,dots,roles,avoid,post,EMPTY,union,lru_cache
@lru_cache(None)
def bases(p,q):
    # Six unordered pairs in x,y,x+y,x-y+S; fixed order supplies the three
    # alternatives for each target, including the diagonal factor 2.
    out=[]
    E=((1,0),(0,1),(1,1),(1,-1))
    for i,(a,b) in enumerate(E):
        for j in range(i+1,4):
            x,y=E[j]
            m=a*y-b*x;r=p*y-q*x;t=a*q-b*p
            if m<0:m,r,t=-m,-r,-t
            assert m in (1,2) and (a*r+x*t,b*r+y*t)==(m*p,m*q)
            out.append((i*2,j*2,r,t,m,S*t if j==3 else 0))
    return tuple(out)
def high(A,p,q):
    # Write the tighter of Cartesian and single diagonal support.
    u=A[1] if p>=0 else -A[0]
    v=A[3] if q>=0 else -A[2]
    if p>=0:d=A[5] if q>=0 else A[7]-S
    else:d=S-A[6] if q>=0 else -A[4]
    return abs(p)*u+abs(q)*v-min(abs(p),abs(q))*max(0,u+v-d)
def intervals(A,p,q,h):
    ans=[[],[],[],[],[],[],[],[]]
    for i,j,r,t,m,f in bases(p,q):
        slack=r*A[i+(r>=0)]+t*A[j+(t>=0)]-m*h-f
        for k,z in ((i,r),(j,t)):
            a,b=A[k],A[k+1]
            if z:
                c=abs(z)
                if slack+2*c<=1:a,b=1,0
                elif z>0:a=max(a,b-(max(0,slack)+c-1)//c)
                else:b=min(b,a+(max(0,slack)+c-1)//c)
            ans[k].append(a);ans[k+1].append(b)
    return ans
def full(V):
    return tuple((min if i%2 else max)(vals)for i,vals in enumerate(V))
def early(V,A,R):
    out=[]
    for i,(x,y,z) in enumerate(V):
        old=A[i];target=R[i]
        if i%2:v=old if old<=target else x if x<=target else y if y<=target else min(x,y,z)
        else:v=old if old>=target else x if x>=target else y if y>=target else max(x,y,z)
        out.append(v)
    return tuple(out)
def accepts(V,R):
    return not valid(V) or (R[0]<=V[0] and V[1]<=R[1] and R[2]<=V[2] and V[3]<=R[3] and
        R[4]<=V[4] and V[5]<=R[5] and R[6]<=V[6] and V[7]<=R[7])
def cut(A,p,q,t,is_seek,st):
    st['mark']+=1
    if high(A,p,q)<t:return EMPTY
    if t<=-high(A,-p,-q):return A
    st['refined']+=1
    V=intervals(A,p,q,t)
    v=early(V,A,EMPTY)if is_seek else full(V)
    return v if valid(v)else EMPTY
@lru_cache(None)
def ordered(n,k):
    x,y,d=normal(n,k)
    return tuple((a,b,d) for a,b in ((x,y),(-y,x),(-x,-y),(y,-x)))
def outside(A,n,k,i,t,mask,is_seek,st):
    assert not mask>>len(avoid[i][t])
    for u,z in enumerate(avoid[i][t]):
        if A==EMPTY:break
        if not(mask>>u)&1:continue
        l,b=dots[z]
        A=union(cut(A,x,y,l*x+b*y+500000*d+(-250000*d)//(n*n),is_seek,st)
            for h in (k,k+1) for x,y,d in ordered(n,h))
    return A
def reduce(A,n,k,i,t,is_seek,st):
    if A==EMPTY:return A
    l,b=dots[roles[i][t]]
    for j in range(4):
        P=ordered(n,k)[j],ordered(n,k+1)[j]
        A=union(cut(A,x,y,x*l+y*b-500000*d,is_seek,st)for x,y,d in P)
        if A==EMPTY:return A
    return outside(A,n,k,i,t,post[i][t],is_seek,st)
def check_group(A,R,n,k,g,is_seek,total):
    l,h=g[:2]
    B=g[2:]
    assert 0<=l<h<=n and valid(B) and bounded(B)
    a,b,c,d=A[:4];e,f,u,v=B[:4]
    gap=drop=active=bad=fallback=0
    for p,q,H in axes(n,k,l,h):
        if p*(b-e if p>=0 else a-f)+q*(d-u if q>=0 else c-v)<H:
            gap+=1;continue
        threshold=H-high(B,-p,-q)
        if is_seek:
            values=intervals(A,p,q,threshold)
            Z=early(values,A,R)
            active+=1
            if not accepts(Z,R):
                fallback+=1
                assert not valid(early(values,A,EMPTY))
            if not valid(Z):bad+=1
        else:
            if high(A,p,q)<threshold:
                drop+=1;continue
            assert threshold > -high(A,-p,-q)
            active+=1
            Z=full(intervals(A,p,q,threshold))
            if not valid(Z):bad+=1
            assert accepts(Z,R)
    assert gap+drop+active==16
    total.update(gap=gap,upper=drop,active=active,invalid=bad,fallback=fallback,groups=1)
def examples():
    A=(100,200,100,200,200,400,S-100,S+100)
    B=(0,0,0,0,0,0,S,S)
    p,q=1,0
    t=130-high(B,-p,-q)
    assert -high(A,-p,-q)<t<=high(A,p,q)
    values=intervals(A,p,q,t)
    for l,ok in ((130,True),(131,False)):
        R=(l,*A[1:])
        assert accepts(full(values),R)==ok
        assert (accepts(early(values,A,R),R) or not valid(early(values,A,EMPTY)))==ok
