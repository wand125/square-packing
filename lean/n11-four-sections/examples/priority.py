"""Check only the worked example in Section 11, not the P1 trace.
Python 3.8+, standard library. All endpoints are rational; run without -O."""
from fractions import Fraction as F
from itertools import product
if not __debug__:raise SystemExit("Run without -O")
class I:
    def __init__(self,x,y=None):
        self.l=F(x)
        self.r=F(x if y is None else y)
        assert self.l<=self.r
    def __add__(self,b):
        b=to(b)
        return I(self.l+b.l,self.r+b.r)
    __radd__=__add__
    def __neg__(self):return I(-self.r,-self.l)
    def __sub__(self,b):return self+(-to(b))
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        v=to(b)
        a=[x*y for x,y in product((self.l,self.r),(v.l,v.r))]
        return I(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=to(b)
        assert b.l>0
        return self*I(1/b.r,1/b.l)
    def below(self,m):return max(abs(self.l),abs(self.r))<F(m)
    def fits(self,*bounds):return F(bounds[0])<=self.l<=self.r<=F(bounds[1])
def to(x):return x if isinstance(x,I) else I(x)
def f(x):return 5*x**8-10*x**7-2*x**6+14*x**5+12*x**4-6*x**3+2*x**2+2*x-1
# The monotonicity argument in Section 1 singles out the root in this interval.
p=I('.365769307604','.365769307605')
assert f(p.l)<0<f(p.r)
S=I('3.877084')
L=(4+6*p)/(1+2*p-p*p)
c=(1-p*p)/(1+p*p)
s=2*p/(1+p*p)
half=I('0.5')
delta=(S-L)*half
b=L-half
Y=s/c
w=(c+s)*half
u=3*half+2*s
v=c*(L-1)-s-half
z=2*c-3*half
k=(w-c*(z-1))/s
def xy(a,b):return (c*a-s*b,s*a+c*b)
tilt=dict(G=xy(u,v),I=xy(u+c-s,v-1),P=xy(u-1,z+1),J=xy(c+s+half,z),K=xy(k,z-1))
centers=dict(A=(half,b),B=(half,half),C=(b,half+Y),D=(b-1,b),E=(b,b),F=(b,b-1),**tilt)
def symmetry(pt,n):
    x,y=pt
    for j in range(n%4):x,y=S-y,x
    return (x,S-y if n>=4 else y)
def orientation(pt,n):
    x,y=pt
    for j in range(n%4):x,y=-y,x
    return x,-y if n>=4 else y
marks=[symmetry(pt,j) for pt in ((I('.999'),I('.999')),(S*half,I('.810')),(I('1.70'),I('1.70'))) for j in range(4)]
names=['0','R','R²','R³','H','HR','HR²','HR³']
expected=['BCEAKFDPJIIG','ABCEPKFDGJII','EABCDPKFIGJI','CEABFDPKIIGJ',
          'AECBDFKPGIIJ','ECBAFKPDIIJG','CBAEKPDFIJGI','BAECPDFKJGII']
# Actual coordinates and slope windows in Section 5. Narrow windows on
# the upright tiles are relative to the actual box. Preserve that shift.
def near(x):return (x-F('.05'),x+F('.05'))
unit=near(half)
top=near(b)
zero=near(I(0))
def interval(l,h):return I(l),I(h)
window={
 0:(top,top,zero),1:(unit,top,zero),2:(unit,unit,zero),
 3:(interval('3.35','3.378'),interval('1.32','1.37'),zero),
 4:(near(b-1),top,zero),
 5:(interval('.70','.72'),interval('1.91','1.96'),interval('.769','.92')),
 6:(interval('2.32','2.39'),interval('.694','.730'),interval('.68','.95')),
 7:(interval('3.35','3.378'),interval('2.34','2.39'),zero),
 9:(interval('1.439','1.47'),interval('2.58','2.62'),interval('.79','.93')),
 10:(interval('1.43','1.46'),interval('1.23','1.27'),interval('.75','.88')),
 11:(interval('2.182','2.202'),interval('1.90','1.93'),interval('.80','.87'))}
def fits(value,target):
    lower,upper=target
    if lower.r<=value.l and value.r<=upper.l:return True
    assert value.r<lower.l or value.l>upper.r
    return False
results=[]
for n in range(8):
    pos={t:symmetry((x+delta,y+delta),n) for t,(x,y) in centers.items()}
    hits=''
    for i,(x,y) in enumerate(marks):
        contain=[]
        for t,(px,py) in pos.items():
            g,h=orientation((c,s) if t in tilt else (I(1),I(0)),n)
            left=g*(x-px)+h*(y-py)
            up=g*(y-py)-h*(x-px)
            if left.below('.5') and up.below('.5'):contain.append(t)
            else:assert any(q.l>half.l or q.r< -half.l for q in (left,up)),(n,t,i)
        assert len(contain)==1
        hits+=contain[0]
    assert set(hits)==set(centers) and hits.count('I')==2
    pair=tuple(i for i,t in enumerate(hits) if t=='I')
    t=hits[7]
    x,y=pos[t]
    assert y.r< (S/2).l or y.l> (S/2).r
    allowed=[i for i in pair if i in (8,11) and y.r < (S/2).l]
    results.extend((n,i) for i in allowed)
    assert hits==expected[n]
    if n==3:
        assert hits=='CEABFDPKIIGJ' and t=='K'
        assert x.fits('.704608','.704609') and y.fits('1.536287','1.536288')
        assert (S-x).fits('3.172475','3.172476') and Y.fits('.844525','.844526')
    if allowed:
        # Both spare choices in R² give the same ownership after step 3.
        spare=11 if n==2 else 8
        failure=[]
        for slot,limits in window.items():
            mark=(8 if spare==11 else 11) if slot==11 else slot
            tile=hits[mark]
            xp,yp=pos[tile]
            t0=(Y if n<4 else -Y) if tile in tilt else I(0)
            actual=(S-xp-delta,S-yp-delta,t0)
            missed=[k for k,w,e in zip('xyt',actual,limits) if not fits(w,e)]
            if missed:failure.append((slot,''.join(missed)))
            if n==3 and slot==7:
                assert tile=='K' and missed==['x','t']
                assert actual[0].fits('3.17247542','3.17247543')
                assert actual[2].fits('.84452527','.84452528')
            if n==5 and slot==7:
                assert tile=='D' and not missed
                assert (actual[0]-b).below('.000000001') and (actual[1]-b+1).below('.000000001')
            if n==5 and slot==1:
                assert tile=='C' and missed==['x']
                assert actual[0].fits('1.34452527','1.34452528')
        assert failure=={2:[],3:[(0,'x'),(3,'y'),(4,'x'),(5,'xyt'),(6,'x'),(7,'xt'),(9,'xy'),(10,'xy'),(11,'xy')],
                         5:[(1,'x'),(3,'y'),(5,'yt'),(6,'xt'),(9,'xyt'),(10,'xyt'),(11,'xyt')]}[n]
        print(names[n],'after the half-turn, outside windows:',failure)
    print(names[n],hits,pair,'W3',t,'possible spare before reassignment under relaxed adjacency',allowed)
assert results==[(2,8),(2,11),(3,8),(5,8)]
print("1056 mark tests and 99 final coordinate and slope tests passed. This example is independent of the interval trace.")
