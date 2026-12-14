// Verify a cover by split-band packings with GMP only. C++17.
// Read intervals.csv from standard input. Optional arguments select a range
// of bit lengths, leaving continuity and field checks enabled on all lines.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <sstream>
#include <vector>
#include <stdexcept>
using Z=mpz_class;
using Rat=mpq_class;
using std::string;
void check(bool ok, const char *name){if(!ok)throw std::runtime_error(name);}
Z floorDiv(const Z &a,const Z &b){Z x;mpz_fdiv_q(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return x;}
Z ceilDiv(const Z &a,const Z &b){return -floorDiv(-a,b);}
Z fl(const Rat &a){return floorDiv(a.get_num(),a.get_den());}
Z ce(const Rat &a){return -fl(-a);}
Rat rat(const Z& n,const Z& d){Rat a(n,d);a.canonicalize();return a;}
Z powi(const Z& a,int p){Z b;mpz_pow_ui(b.get_mpz_t(),a.get_mpz_t(),p);return b;}
Z sqrtz(const Z& a){Z b;mpz_sqrt(b.get_mpz_t(),a.get_mpz_t());return b;}
Z floors(Z n,const Rat &a,const Rat &b){
    // Reverse the list of levels. Negative steps and arbitrary origins work
    // by Euclidean division; all three integers retain a common denominator.
    Z m=a.get_den()*b.get_den(),s=a.get_num()*b.get_den(),r=b.get_num()*a.get_den(),out=0;
    while(n>0){
        Z d,t;
        mpz_fdiv_qr(d.get_mpz_t(),s.get_mpz_t(),s.get_mpz_t(),m.get_mpz_t());
        mpz_fdiv_qr(t.get_mpz_t(),r.get_mpz_t(),r.get_mpz_t(),m.get_mpz_t());
        out+=t*n+d*n*(n-1)/2;
        if(!s)break;
        // Count i with s*i+r >= m*j for j=1..k. Start at j=k.
        Z k=floorDiv(s*(n-1)+r,m);
        if(!k)break;
        r+=s*n-m*k;
        n=k;swap(m,s);
    }
    return out;
}
struct Angle{
    Z A,B,C,D;
    Angle(const Z&t,const Z&q):A(q*q-t*t),B(q*q+t*t),C(2*t*q),D(2*t*t){}
    Rat T()const{return rat(C,A);}
    Rat halfsec()const{return rat(D,A);}
};


struct Count { Z n; long steps=0; };
Count finish(const Rat& x,const Rat& z,const Rat& L,const Rat& s,const Z& m,
             const Rat& co,const Rat& sn, Z& P) {
    Rat T=sn/co, d=1+z*T, inc=1/co-1, cut=(1-co)*(co+z*sn)/z;
    Rat out=T-inc*cut;
    check(s>=m*T&&m>0&&x+z*s>=m*co*d+sn-z*co,"terminal input");
    check(T<1&&sn>=z*co&&out>0,"terminal slope");
    P=std::min(fl((L-s)*co),fl(m*cut));
    Rat end=s+P/co;
    Z j=fl((x+z*end)/d);
    check(P>=0&&0<=j&&j<=m&&j*T<=end&&end<=L&&P-1<cut*(j+1),"terminal height");
    Z threshold=std::max(Z(0),std::min(j,Z(ce((P-1)/cut)-1)));
    Z n=std::max(Z(0),Z(fl(x+z*(L-T))-j));
    // Break ties on the affine branch opposite to the Python implementation.
    return {(m-j)*P+floors(threshold,out,L-s-inc*(cut+1))
            +floors(j-threshold,T,L-s-inc*P+T*threshold)
            +floors(n,-1/z,L-T-(j+1-x)/z)};
}

struct Wall {
    Z x, y, u, v, G, shift;
    Rat chi,z,L;
    Wall(const Rat& c,const Rat& s,const Rat& length,const Z& h,bool bias)
        :x(c.get_num()),y(c.get_den()),u(s.get_num()),v(s.get_den()),G(powi(h,10)),
         shift(0),chi(c),z(s),L(length) {
        check(chi>=0&&z>0&&L>=0&&h>=3,"wedge inputs");
        if(bias)shift=4*sqrtz(u*G*G/v);
    }
    Z needed(const Angle& g,const Z& m)const {
        Z a=(g.A*m+g.C)*v+u*(g.C*m-g.A);
        return ceilDiv(G*(a*y-x*v*g.B),g.B*u*y);
    }
    Count wing(const Z& h,const Rat& t)const {
        Count best{floors(fl(L),z,chi)};
        try {
            auto alt=run(h,t);
            if(alt.n>best.n)return alt;
        }catch(const std::runtime_error&) {
            // An inadmissible oblique filling leaves the plain columns intact.
        }
        return best;
    }
    Count run(const Z& h,const Rat& t)const {
        check(0<t&&t<h&&chi>=1&&L>0,"parameters");
        Angle g(t.get_num(),t.get_den()*h);
        Rat ct=rat(g.A,g.B),sn=rat(g.C,g.B),ds=ct-(1-ct)*z*g.T();
        check(ds>0&&sn>=z*ct&&sn<ct,"first slope");
        Z m=ce((chi-sn+z*ct)/ds),U=needed(g,m);
        Rat s0=rat(U,G);
        check(m>=fl(chi)&&s0>=m*g.T()&&s0<L,"first cut");
        Count acc{floors(fl(chi),-g.T(),s0-g.T())};
        Z stop=fl(L*G);
        for(;;) {
            check(m>0&&U*g.A>=m*G*g.C&&g.A>g.C&&g.C*v>=g.A*u,"input block");
            Z Y=g.A*g.B*g.B*u;
            Z X=g.C*g.B*g.B*u-g.D*g.D*(g.A*v+g.C*u);
            check(X>0,"right slope");
            Z k=(sqrtz(G*G*(X*X+Y*Y))-Y*G)/X;
            Angle n(k,G);
            check(k>0&&k<G&&n.C*Y<=n.A*X&&2*(k+1)*G*Y>(G*G-(k+1)*(k+1))*X,"next slope grid");
            check(n.C*v>=n.A*u&&n.D*n.D*(n.A*v+n.C*u)<n.C*n.B*n.B*u,"next angle");
            Z normal=n.A*v+n.C*u;
            Z de=n.A*normal;
            Z dm=m*n.D*normal-n.A*(n.C*v-n.A*u);
            Z h2=m+floorDiv((2*dm+de)*G+2*shift*de,2*de*G);
            Z gap=ceilDiv(G*(g.C+g.D),g.A),bound=needed(n,h2);
            Z P=ceilDiv(bound-U-gap,G),next=U+P*G+gap;
            check(P>=1&&h2>=1&&next>=bound&&next<bound+G,"next intercept");
            if(next>stop)break;
            ++acc.steps;
            acc.n+=m*P;
            U=next;m=h2;g=n;
        }
        Z final_columns;
        acc.n+=finish(chi,z,L,rat(U,G),m,rat(g.A,g.B),rat(g.C,g.B),final_columns).n;
        return acc;
    }
};

using Fields=std::vector<Z>;
Z recount(const Fields& p, Z& steps) {
    Z low=p[0], K=p[1], id=p[3], h=p[4], b=p[5];
    check(low>b&&b>2&&K>=low&&id>=-2&&id<=14,"band");
    Angle base(b*b+1,b*b*b);
    Rat g=rat(base.A,base.B),s=rat(base.C,base.B),z=base.T(),w=b*g+s;
    check(g>0&&s>0&&w<b&&w>b-1,"box");
    auto v=[&](int i){return rat(p[i],10000);};
    Rat D=v(7),alpha=v(8),B=v(9),beta=v(10),gap=v(11),phi=v(12),cap=v(13),hat=v(14);
    auto band=[&](const Z& S,const Rat& L,int off)->Z {
        // Compute the true packing size, including the regular strip.
        auto roof=[&](const Z& m)->Rat {
            Z rows=S-2*m;
            Rat y=(L-(rows-1)/g-b*s-g)/2-s*z;
            check(rows>K-low&&0<y&&y+z*w<L-(K-low),"shortening");
            return y;
        };
        Fields values;
        Z filled;
        if(id==-2) {
            check(!h&&std::all_of(p.begin()+6,p.begin()+15,[](const Z& v){return !v;}),"grid type");
            Z n=floors(fl(w),z,roof(2));
            values={2,0,0,n,0,0,0,0,0};
            filled=n;
        } else {
            check(v(6)>1,"angle input");
            Angle a0(10000,p[6]);
            Rat a=rat(a0.A,a0.B),u=rat(a0.C,a0.B),T=a0.T(),turn=T+a0.halfsec();
            Rat tau=T-(1-a)*(1-a)*(1+z*T)/z;
            check(tau>0&&tau<T&&T<1&&z<T,"tilt");
            Rat rate=1/g-a+z*(T-u);
            Rat shift=((S-1)/g+b*s+g-L)/2+s*z+u-a*z;
            if(id==-1) {
                check(!h&&std::all_of(p.begin()+7,p.begin()+15,[](const Z& v){return !v;}),"single type");
                Z M=fl((shift+1/g)/rate),I;
                Rat x=roof(M-1);
                Rat extra=turn+b-w,cut=ce((M*(a+u*z)+u-a*z-x)/z+extra)-extra;
                check(M>=fl(x)&&cut>=M*T,"single left");
                Z l=floors(fl(x),T,cut-T*fl(x));
                Z r=finish(x,z,w,cut,M,a,u,I).n;
                values={M-1,I,0,l,r,0,0,0,0};
                filled=l+r;
            } else {
                check(h>=3&&std::all_of(p.begin()+6,p.begin()+15,[](const Z& v){return v>0;}),"split type");
                bool bias=id<14;
                Z m=ce((shift-z*D*h*h*h)/rate);
                Rat x=roof(m);
                Rat cut=D*h*h*h+m*T;
                if(bias)cut=(m*(a+u*z)+u-a*z-x)/z;
                Rat cut2=cut+(a+u*z)/z;
                Z I=fl(cut2-gap*h*h*h-cut-turn),J=fl(w-cut2-turn-B*h*h*h);
                Rat e=cut+I+turn,e2=cut2+J+turn;
                check(m>0&&I>0&&J>0&&e<cut2&&e2<=w&&cut>=m*T&&cut2>=(m+1)*T,"strip cuts");
                check(x+z*(cut-m*u+a)>=m*a+u&&x+z*(cut2-(m+1)*u+a)>=(m+1)*a+u,"contact");
                Rat Lr=(x+z*e2)/(1+z*tau);
                check(e2>=tau*Lr,"right cut");
                Count left=Wall(cut-x*T,T,x,h,bias).run(h,alpha);
                Count right=Wall(w-e2,tau,Lr,h,bias).run(h,beta);
                Rat den=a+tau*u,W=(cut2-e)/den,r=a*(T-tau)/den;
                Rat H=(x+z*cut2)/(a+z*u),slope=(u-z*a)/(a+z*u);
                Rat G=cap*h*h,U=H-G,X=W-r*G,Y=W-r*(H+slope*W);
                check(X>0&&Y>0&&r>0&&r<1&&0<slope&&slope<T&&0<G&&G<U&&G>=T*X,"channel");
                Count foot=Wall(G-X*T,T,X,h,bias).wing(h,hat);
                Count head=Wall(G,slope,Y,h,bias).wing(h,hat);
                Count bridge=Wall(W-r*U,r,U-G,h,bias).wing(h,phi);
                Z gsteps=left.steps+right.steps+foot.steps+head.steps+bridge.steps;
                steps+=gsteps;
                values={m,I,J,left.n,right.n,foot.n,head.n,bridge.n,gsteps};
                filled=m*I+(m+1)*J+left.n+right.n+foot.n+head.n+bridge.n;
            }
        }
        check(std::equal(values.begin(),values.end(),p.begin()+off),"end counts");
        return (S-2*values[0])*b+2*filled;
    };
    Z N=(K-b)*(K-b);
    N+=band(K,K-b+w,15);
    N+=band(K-b,Rat(K-b),24);
    return K*K-N;
}

Fields parse(string line) {
    Fields fields;
    std::istringstream st(line);
    string s;
    while(std::getline(st,s,',')) {
        auto b=s.begin()+(s.size()&&s[0]=='-');
        check(b!=s.end()&&std::all_of(b,s.end(),[](char c){return c>='0'&&c<='9';}),"integer");
        fields.emplace_back(s,10);
    }
    check(fields.size()==33&&line.back()!=',',"column count");
    return fields;
}
int main(int argc,char** argv) {
    int a=argc>1?std::stoi(argv[1]):6,b=argc>2?std::stoi(argv[2]):92;
    string line;
    long count=0,idx=1;
    Z prev=32,steps=0,total=0,first,last,top=0,bot=1,worst=0;
    try {
        check(6<=a&&a<=b&&b<=92,"bit lengths");
        Z start=powi(2,a-1)+1,end=powi(2,b);
        for(int k=2;k<=32;++k)check(powi(2*k-1,8)<powi(25,8)*powi(k,3),"small grid");
        std::getline(std::cin,line);
        check(line=="lo,hi,C,profile,h,b,v,A,alpha,B,beta,gap,phi,cap,omega,m_V,I_V,J_V,left_V,right_V,bottom_V,top_V,bridge_V,steps_V,m_H,I_H,J_H,left_H,right_H,bottom_H,top_H,bridge_H,steps_H","header");
        while(std::getline(std::cin,line)) {
            ++idx;
            Fields r=parse(line);
            Z lo=r[0],hi=r[1],C=r[2];
            check(lo==prev+1&&hi>=lo&&hi<=powi(2,92),"continuity");
            prev=hi;
            if(hi<start||lo>end)continue;
            check(lo>=start&&hi<=end,"chunk");
            Z num=powi(C,8),den=powi(lo,3);
            check(C>0&&C<2*lo-1&&num<powi(25,8)*den,"coefficient");
            check(recount(r,steps)==C,"count");
            if(num*bot>top*den){top=num;bot=den;worst=lo;}
            if(!count)first=lo;
            last=hi;
            total+=C;++count;
        }
        check(first==start&&last==end&&prev==powi(2,92)&&count>0,"coverage");
        std::cout<<"{\"first\":"<<first<<",\"last\":"<<last<<",\"intervals\":"<<count<<",\"blocks\":"
                 <<steps<<",\"sum_C\":"<<total<<",\"worst_lo\":"<<worst<<"}\n";
    } catch(const std::exception& error) {
        std::cerr<<"line "<<idx<<": "<<error.what()<<'\n';
        return 1;
    }
}
