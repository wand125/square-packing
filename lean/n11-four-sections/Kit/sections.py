"""Independent checks in the polynomial ring over the rationals. No dependencies."""
from fractions import Fraction as Q
from collections import defaultdict

class Poly(dict):
    def __init__(self,c=0):
        if isinstance(c,str): super().__init__({(c,):1})
        elif isinstance(c,dict): super().__init__((m,t) for m,t in c.items() if t)
        elif c: super().__init__({():Q(c)})
        else: super().__init__()
    def __neg__(self):return Poly({m:-t for m,t in self.items()})
    def __add__(self,b):
        r=defaultdict(Q,self)
        for m,t in Poly(b).items():r[m]+=t
        return Poly(r)
    __radd__=__add__
    def __sub__(self,b):return self+-Poly(b)
    def __rsub__(self,b):return b+-self
    def __mul__(self,b):
        r=defaultdict(Q)
        terms=Poly(b)
        for m,t in self.items():
            for n,q in terms.items():r[tuple(sorted(m+n))]+=t*q
        return Poly(r)
    __rmul__=__mul__

def same(name,left,right):
    assert not left-right,(name,left-right)
    print(name,'exact')

def syms(row): return tuple(map(Poly,row.split()))
def identities():
    c,s,U,V,u,v,t,L,Z,a,x,y=syms('c s U V u v t lambda Z alpha x y')
    A=U-u+t*(V-a)
    B=V-v+t*(L-U)
    W=Q(1,2)*(c+s)
    dx=c*U-s*V
    dy=s*U+c*V
    same('P rotation',c*A-s*B,dx-(c*u-s*v)+t*(dy-c*a-s*L))
    same('K rotation',s*A+c*B,dy-(s*u+c*v)+t*(c*L-dx-s*a))
    same('P reference',c*(Q(1,2)+2*s)-s*(2*c-Q(1,2)), W)
    r,h,D=syms('r h D')
    # Assuming r²=1+t² and rh=W+tD, this is a positive decomposition.
    same('width', h-W-t*(D-Q(36,100)*t),
         (r*h-W-t*D)+(Q(72,100)-h)*(r-1)+
         Q(36,100)*((r-1)*(r-1)+(1+t*t-r*r)))
    l,O,Q0,M,b=syms('ell O Q mu b')
    ga,gb=syms('ga gb')
    same('G interpolation',(gb+t*M)+l*l*l*(ga-t*a)-
         (gb+t*O)-l*l*l*(ga-t*Q0),t*(M-O-l*l*l*(a-Q0)))
    im,gbm,ka,kb,jb,pb,pa,gac=syms('im gbm ka kb jb pb pa gac')
    g,i,p,j,k=syms('g i p j k')
    costs=g+i+l*l*(p+2*j+k)+l*l*l*(g+p)
    # Each summand on the right is nonnegative with (1) through (7).
    same('weighted sum',-costs,
         (im-l*b)+(gbm-im-i-g)+(-gbm-l*l*l*gac)+
         l*l*l*(gac-pa-p-g)+l*l*(l*pa-pb)+l*l*(pb-jb-j-p)+
         l*l*(jb-kb-k-j)+l*(ka+l*kb)+l*(b-ka))
    n,m,ti,tj,w=syms('n m ti tj w')
    same('finite JI substitute',(n-m)*ti-((w-m)*ti+(n-w)*tj),(n-w)*(ti-tj))

from itertools import product
def algebra():
    # Polynomial identity by interpolation on an injective grid of integers.
    # Each variable has degree at most four. The half-angle cubic is cleared.
    for c,s in product(range(-3,4),repeat=2):
        a=1+c
        left=2*a*a*(100*(c+s-1)-94*c*s+18*s*s)
        right=s*(6*a-4*s)*(5*s-a)**2+4*a*s**3
        assert left-right==(200*a-194*a*s+100*s*s)*(c*c+s*s-1)
    L=3877084
    W=(L//2,810000)
    I=(1700000,1700000)
    C=(999000,999000)
    Q=(L-I[0],I[1])
    for x,y in product((0,800000,1000000,1599921,1700000,1938542),repeat=2):
        z=890000*(x-W[0])+238542*(y-W[1])
        for pts,weights in [((C,W,I),(-z,701000*(x-y),939542*(y-999000)+189000*(x-999000))),
                ((W,I,Q),(477084*(1700000-y),238542*(y-810000)+890000*(W[0]-x),z))]:
            assert sum(weights)>0
            for a,p in enumerate((x,y)):
                assert sum(k*(r[a]-p) for r,k in zip(pts,weights))==0
            assert all((b-d)**2+(e-f)**2<10**12 for (b,e),(d,f) in product(pts,repeat=2))
    print('cleared SOS, six signed areas and both coordinate relations PASS')

def check(tag, lo, hi):
    diff=hi-lo
    assert diff>0,(tag,lo,hi)
    print(f'{tag:32s} {diff}')
def frac(x): return Q(str(x))
def margins():
    c,C,s,S,l,L=map(frac,[.76399,.76401,.64521,.64523,3.8770835,3.8770836])
    W=(c+s)/2
    d=(c-S)/2
    e=(C-s)/2
    check('D-.36 t minimum',frac(.038),d-frac(.36)*frac(.059))
    check('D-.36 t maximum',e+frac(.36)*frac(.105),frac(.098))
    check('width factor',frac(.71)/2,frac(.36))
    check('t_P upper',C*frac(.92)-s,frac(.045)*(c+frac(.92)*s))
    check('P delta lower',frac(.043),d-frac(.36)*frac(.045))
    check('ell lower',frac(1.184),c/S)
    check('ell upper',C/s,frac(1.185))
    check('cube lower',frac(1.65),frac(1.184)**3)
    check('cube upper',frac(1.185)**3,frac(1.665))
    u=c+s*(l-1); U=C+S*(L-1)
    q=c*(l-1)-S*(L-2); R=C*(L-1)-s*(l-2)
    for name,lo,x,y,hi in (
        ('O',2.620,u,U,2.621), ('Q',.986,q,R,.988), ('N',.118,c-S,C-s,.119),
        ('M',-.423,c*(l-2)-S*(L-1),C*(L-2)-s*(l-1),-.422),
        ('-Z',1.191,s*(l-1)-C*frac(.87),S*(L-1)-c*frac(.82),1.231)):
        check(name+' lower',frac(lo),x)
        check(name+' upper',y,frac(hi))
    check('T',frac(3.37),c*(l-1)+s*frac(1.82))
    boxes={
       'G':[1.439,1.47,2.58,2.62], 'I':[2.182,2.202,1.90,1.93],
       'P':[.70,.72,1.91,1.96], 'J':[1.43,1.46,1.23,1.27], 'K':[2.32,2.39,.694,.730]}
    us,vs={},{}
    for name,p in boxes.items():
        x,X,y,Y=map(frac,p)
        us[name]=(c*x+s*y,C*X+S*Y)
        vs[name]=(c*y-S*X,C*Y-s*x)
    for group,a,b,A,B in [('PG',.91,1.13,vs,us),('IG',2.49,2.87,us,vs),
                           ('KJP',1.86,1.975,us,vs),('JI',.118,.119,vs,us)]:
        for i in group:
            check(group+' '+i+' (left)',A[i][1]-frac(a),frac(.44))
            check(group+' '+i+' (right)',frac(b)-A[i][0],frac(.44))
        for i,j in zip(group,group[1:]):
            check(group+' '+i+j+' (order)',B[i][1]+frac(.936),B[j][0])
    assert us['I'][1]==frac(2.92764392)
    assert us['K'][1]==frac(2.2970018)
    # The tangent of the angle difference increases with the actual slope
    # and decreases with the reference slope.
    ta,tb=frac(.68),frac(.95)
    ra,rb=s/C,S/c
    check('signed tangent lower',-frac(.105),(ta-rb)/(1+ta*rb))
    check('signed tangent upper',(tb-ra)/(1+tb*ra),frac(.059))
    check('r squared',1+frac(.105)**2,frac(1.006)**2)
    assert d-frac(.36)*frac(.059)==frac(.03814)
    assert e+frac(.36)*frac(.105)==frac(.09720)
    excursion=frac(.44)*frac(1.006)+frac(.105)/2
    assert excursion==frac(.49514)
    check('endpoints in sides',excursion,Q(1,2))
    check('order at midpoints',2*frac(.44)*frac(.105),frac(.936))
    check('G positive',frac(2.49),frac(2.620)+frac(1.665)*(frac(.91)-frac(.988)))
    check('G negative',frac(2.621)+frac(1.665)*(frac(1.13)-frac(.986)),frac(2.87))
    check('K negative',frac(1.86)*C+S*frac(1.231),frac(2.32)-frac(.098))
    check('P negative',frac(1.96)+frac(.098),frac(1.13)*c+s*frac(1.86))
    check('Z once tau_I nonpositive',C*frac(.845)-s*frac(2.87708),frac(-1.21))
    check('K section offset',frac(.198),vs['K'][0]+frac(1.21))
    check('K slope',frac(.222),frac(.198)+frac(.038)*s)
    check('K x intercept',frac(2.245)-s*W,frac(2.344)*c)
    check('K x slope',frac(.29)*c,frac(.222))
    check('K positive',frac(2.344)-d+frac(.07)*frac(.059)-s*frac(1.21),c*frac(1.975))
    check('P projection',frac(1.767),us['P'][0])
    check('P height',frac(1.928)*C,2*c-frac(.5)+s*W-frac(.208)*frac(.045))
    check('P positive',frac(.91)*C+frac(1.975)*S,frac(1.928)+frac(.043))
    check('separate V gap',2*C-frac(1.5)+1+frac(.024),c*(l-1)-S-frac(.5))
    check('minimum U gap',frac(.118),c-S)

    print('All four-section bounds verified by rational arithmetic.')
def tests():
    assert __debug__, 'enable assertions'
    algebra()
    identities()
    margins()

if __name__=='__main__':tests()
