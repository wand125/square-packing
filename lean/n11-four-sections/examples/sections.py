"""Polynomial identities and rational estimates for the four cuts. No software outside Python."""
from fractions import Fraction as F
from itertools import combinations
import re,json,hashlib
if not __debug__:raise SystemExit('Run without -O.')
A=[-1,2,2,-6,12,14,-2,-10,5]
def mod(v):
    v=list(map(F,v))
    while len(v)>8:
        t=v.pop()/A[-1]
        for i,x in enumerate(A[:-1]):v[i+len(v)-8]-=t*x
    return tuple(v+[F(0)]*(8-len(v)))
def add(x,y): return mod([a+b for a,b in zip(x,y)])
def mul(x,y): return mod([sum(x[i]*y[j] for i in range(8) for j in range(8) if i+j==k) for k in range(15)])
def coeff(a,x,y):
    l=r=F(0)
    for t in reversed(a):
        t=F(t)
        l,r=min(x*l,y*l)+t,max(x*r,y*r)+t
    return l,r
lo=F('.365769307604');hi=F('.365769307605')
for x,y in [(F('.3657693'),F('.3657694')),(lo,hi)]:
    assert coeff(A,x,x)[1]<0<coeff(A,y,y)[0]
assert coeff([i*x for i,x in enumerate(A)][1:],F('.36'),F('.37'))[0]>4
for _ in range(200):
    z=(lo+hi)/2
    if coeff(A,z,z)[0]>0:hi=z
    else:lo=z
assert coeff(A,lo,lo)[1]<0<coeff(A,hi,hi)[0]
class Q:
    def __init__(self,u,v=(1,)):
        self.u=mod(u if isinstance(u,(tuple,list)) else (u,))
        self.v=mod(v)
        left,right=coeff(self.v,lo,hi)
        assert left>0 or right<0
    def __add__(self,b):
        b=q(b)
        return Q(add(mul(self.u,b.v),mul(self.v,b.u)),mul(self.v,b.v))
    def __neg__(self):return Q([-x for x in self.u],self.v)
    def __sub__(self,b):return self+(-q(b))
    def __rsub__(self,b):return q(b)-self
    def __mul__(self,b):
        b=q(b)
        return Q(mul(self.u,b.u),mul(self.v,b.v))
    def __truediv__(self,b):
        b=q(b)
        return Q(mul(self.u,b.v),mul(self.v,b.u))
    def __rtruediv__(self,b):return q(b)/self
    __radd__=__add__
    __rmul__=__mul__
    def zero(self):return not any(self.u)
    def positive(self):
        l,r=coeff(self.u,lo,hi)
        a,b=coeff(self.v,lo,hi)
        return (l>0 and a>0) or (r<0 and b<0)
def q(b):return b if isinstance(b,Q) else Q(b)
def inside(y,a,b):return (q(y)-a).positive() and (q(b)-y).positive()
p=Q((0,1))
L=(4+6*p)/(1+2*p-p*p)
c=(1-p*p)/(1+p*p);s=2*p/(1+p*p)
w=(c+s)/2;Y=s/c;a=F(1,2);b=L-a
assert (c*c+s*s-1).zero()
assert inside(L,'3.87708359','3.87708360') and inside(c,'.76399','.76401') and inside(s,'.64521','.64523')
assert inside(Y,'.844','.845') and inside(w,0,'.705')
u=3*a+2*s;v=c*(L-1)-s-a;z=2*c-3*a;k=(w-c*(z-1))/s
poses={'A':(a,b),'B':(a,a),'C':(b,a+Y),'D':(b-1,b),'E':(b,b),'F':(b,b-1)}
tilted=dict(G=(u,v),I=(u+c-s,v-1),P=(u-1,z+1),J=(c+s+a,z),K=(k,z-1))
for key,(x,y) in tilted.items():poses[key]=(c*x-s*y,s*x+c*y)
assert (poses['P'][0]-w).zero() and (poses['K'][1]-w).zero()
panel={"A":[0,1000,2877,3877],"B":[0,1000,0,1000],"C":[2877,3877,840,1850],"D":[1877,2877,2877,3877],"E":[2877,3877,2877,3877],"F":[2877,3877,1877,2877],"G":[730,2170,1880,3330],"I":[1470,2910,1190,2630],"P":[0,1420,1220,2660],"J":[720,2160,530,1980],"K":[1620,3060,0,1420]}
def tick(k):return q(F(k,1000))+(L-F('3.877') if k>=1877 else 0)
def nonnegative(a):return a.zero() or a.positive()
for name,(x,y) in poses.items():
    h=w if name in tilted else a
    l,r,d,t=map(tick,panel[name])
    assert all(nonnegative(w) for w in [q(x)-h-l,r-x-h,q(y)-h-d,t-y-h]),name
    assert all(nonnegative(w) for w in [l,L-r,d,L-t])
sep=[];strict=[];eq=[]
for name,j in combinations(poses,2):
    l,r,d,t=panel[name];x,X,y,Ymax=panel[j]
    if r<=x or X<=l or t<=y or Ymax<=d:sep.append(name+j);continue
    v1=poses[name];v2=poses[j]
    thresholds=sum(w if key not in tilted else a for key in [name,j])
    gaps=[cx*(q(v1[0])-v2[0])+cy*(q(v1[1])-v2[1])-thresholds for cx,cy in [(c,s),(-c,-s),(-s,c),(s,-c)]]
    if any(v.positive() for v in gaps):strict.append(name+j)
    else:
        assert any(v.zero() for v in gaps),(name,j)
        eq.append(name+j)
assert len(sep)==42 and sorted(strict)==['GJ','IK']
assert sorted(''.join(sorted(s)) for s in eq)==sorted(['AG','DG','BJ','CK','CI','FI','GP','GI','JK','IJ','JP'])
print('Rational enclosure and polynomial remainders at the isolated root: 44 exact tick bounds, 42 separated pairs, 11 equality pairs, 2 strict oblique pairs, 2 tilted wall equalities.')

# Reference contacts and uniqueness, with exact equalities checked mod f.
corner={'O':(1,L-1),'Q':(L-2,L-1),'N':(1,1),
        'T':(L-1,Y+1),'Z':(L-1,Y),'M':(L-1,L-2)}
uv=lambda x,y:(c*x+s*y,c*y-s*x)
for item,point,j,sgn in [('G','O',1,1),('G','Q',0,1),('J','N',0,-1),
                          ('K','Z',0,1),('I','T',1,-1),('I','M',0,1)]:
    assert (sgn*(uv(*corner[point])[j]-tilted[item][j])-a).zero(),point
comparisons=[('J','I',0),('I','G',1),('K','J',1),('J','P',1),('P','G',0)]
for i,j,axis in comparisons:
    assert (tilted[j][axis]-tilted[i][axis]-1).zero()
    assert inside(tilted[j][1-axis]-tilted[i][1-axis],-1,1)
assert (v-z-1-F('.024')).positive() and (c-s-F('.118')).positive()
xi,yi=poses['I']
assert inside(xi,'2.1884','2.1886') and inside(yi,'1.9174','1.9176')
assert (yi-(L-xi)).positive() and (L/2-yi).positive() and (xi-L/2).positive()
for x in poses['I']:assert inside(x-L/2,'-.28','.28')
assert 2*F('.28')**2<a*a
print('Six signed supports, five unit gaps, both contact gaps and the center of I verified.')

# Rational boxes. All upper and lower bounds include the endpoints.
def row(s):return tuple(map(F,s.split()))
cl,ch,sl,sh,Ll,Lh=row('.76399 .76401 .64521 .64523 3.8770835 3.8770836')
Yl,Yh=sl/ch,sh/cl
wl,wh=(cl+sl)/2,(ch+sh)/2
Dl,Dh=(cl-sh)/2,(ch-sl)/2
boxes={'G':'1.439 1.47 2.58 2.62 .79 .93',
       'I':'2.182 2.202 1.90 1.93 .80 .87',
       'P':'.70 .72 1.91 1.96 .769 .92',
       'J':'1.43 1.46 1.23 1.27 .75 .88',
       'K':'2.32 2.39 .694 .730 .68 .95'}
fixed={}
for key,rect in boxes.items():
    x,X,y,Ymax,t,T=row(rect)
    lo_t=(t-Yh)/(1+t*Yh); B0=(T-Yl)/(1+T*Yl)
    assert F('-.105')<=lo_t<=B0<=F('.059')
    if key=='P':assert B0<=F('.045')
    fixed[key]=((cl*x+sl*y,ch*X+sh*Ymax),(cl*y-sh*X,ch*Ymax-sl*x))
assert fixed['I'][0][1]<=F('2.92764392')
assert fixed['K'][0][1]<=F('2.2970018')
for i,j,axis in comparisons:
    assert fixed[j][axis][0]-fixed[i][axis][1]>F('.936')
for ids,axis,levels in [('JI',1,[cl-sh,ch-sl]),('IG',0,row('2.49 2.87')),
                        ('KJP',0,row('1.975 1.86')),('PG',1,row('.91 1.13'))]:
    for name in ids:
        for lev in levels:
            for end in fixed[name][axis]:assert abs(end-lev)<=F('.44')
assert 1+F('.105')**2<F('1.006')**2
assert a-F('.44')*F('1.006')-F('.105')/2==F('.00486')
assert 2*F('.44')*F('.105')<F('.936')
print('All cut choices meet opposite edges. Projection slack at least 0.00486.')

# Sign estimates in the closing chain.
assert cl-sh>ch*(Lh-2)-sl*(Ll-1)
assert cl*(Ll-1)+sl*F('1.82')>F('3.37')
assert F('2.620')<=cl+sl*(Ll-1)<=ch+sh*(Lh-1)<=F('2.621')
assert F('.986')<=cl*(Ll-1)-sh*(Lh-2)<=ch*(Lh-1)-sl*(Ll-2)<=F('.988')
assert (ch/sl)**3<=F('1.665')
assert F('2.49')-F('2.620')+F('1.665')*F('.078')==F('-.00013')
assert F('2.87')-F('2.621')-F('1.665')*F('.144')==F('.00924')
assert Dl-F('.36')*F('.059')==F('.03814') and Dh+F('.36')*F('.105')==F('.09720')
assert F('.71')/2<F('.36') and 2*F('.71')**2>1
assert sh*(Lh-1)-cl*F('.82')<=F('1.231')
assert F('.09720')+ch*F('1.86')-F('2.32')+sh*F('1.231')<0
assert ch*Yh-sl*(Ll-1)<=F('-1.21')
assert fixed['K'][1][0]+F('1.21')>=F('.198')
assert (F('2.245')-k).positive()
assert (k-c*(L-1)-s*Y+a).zero()
assert ch*(Lh-1)+sh*sh/cl-a<F('2.245')
assert F('.198')+F('.038')*sl>=F('.222')
assert (F('2.245')-sl*wl)/cl<=F('2.344')
assert F('.222')/ch>=F('.29')
assert Dl+cl*F('1.975')-F('2.344')+sl*F('1.21')-F('.07')*F('.059')>0
assert F('.098')+F('1.96')-cl*F('1.13')-sl*F('1.86')<0
assert Dl-F('.36')*F('.045')>=F('.043')
assert fixed['P'][0][0]>=F('1.767')
assert (2*cl-a+sl*wl-F('.208')*F('.045'))/ch>=F('1.928')
assert F('.043')+F('1.928')-ch*F('.91')-sh*F('1.975')>0
print('Two G signs, two K signs and two P signs verified. Smaller G margin 0.00013.')
