"""Integer replay of the additional product tests in TriNat. No Lean executed."""
import argparse,csv,io,json,re,sys,os,struct
from pathlib import Path
from hashlib import sha256
from collections import Counter
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from integers import entry,replay,skip,PARTS,columns
from projection import accepts,intervals,full,high,bases
from packets import axes
KEYS='step groups directions rectangle diagonal passed fallback post localCuts localRefined covered'.split()
FIELDS='module degree block start end'.split()+KEYS
def directions(A,R,n,k,G):
    # With a fixed ordered pair of covectors, the slack is an integer.
    # A positive coefficient bounds the lower endpoint, a negative one the upper.
    need=sum((R[j]!=A[j])<<j for j in range(8))
    early=drop=paid=fallback=0
    for l,h,*B in G:
        px=A[1]-B[0];mx=A[0]-B[1]
        py=A[3]-B[2];my=A[2]-B[3]
        for p,q,H in axes(n,k,l,h):
            if p*(px if p>=0 else mx)+q*(py if q>=0 else my)<H:
                early+=1;continue
            t=H-high(B,-p,-q)
            if high(A,p,q)<t:
                drop+=1;continue
            left=need
            for i,j,r,s,m,fix in bases(p,q):
                g=r*A[i+(r>=0)]+s*A[j+(s>=0)]-m*t-fix
                if r>0 and g<=r*(A[i+1]-R[i]):left&=~(1<<i)
                if r<0 and g<=(-r)*(R[i+1]-A[i]):left&=~(2<<i)
                if s>0 and g<=s*(A[j+1]-R[j]):left&=~(1<<j)
                if s<0 and g<=(-s)*(R[j+1]-A[j]):left&=~(2<<j)
                if not left:break
            if not left:
                paid+=1;continue
            fallback+=1
            old=A if t<=-high(A,-p,-q) else full(intervals(A,p,q,t))
            assert accepts(old,R)
    assert early+drop+paid+fallback==16*len(G)
    return early,drop,paid,fallback
def segment(src,ledger,part):
    low,high_idx=PARTS[part:part+2]
    digest=sha256();out=[];prev=None;pos=block=0
    for n,end in [(58,9305),(116,23097),(232,28242)]:
        state,_=entry(src['TriSeed'+str(n)],n,prev,pos)
        pred='begin'+str(n)
        while pos<end:
            name='Run'+str(pos)
            for line in src[name].splitlines():
                if not line.startswith('def z'):continue
                if os.getloadavg()[0]>30:raise SystemExit('high load')
                if not low<=block<high_idx:
                    pos=skip(line,state,n,pos,pred)
                else:
                    before=[[c[2]for c in row]for row in state]
                    st=Counter();normal=Counter();off=ref=0;start=pos
                    for a,i,j,p,k,t,c,R,T,G in replay(line,state,n,pos,pred,False,st,False,Counter()):
                        A=before[i][p]
                        g0,g1,g2,g3=directions(A,R,n,k,G)
                        digest.update(struct.pack('<24I',a,i,j,p,k,t,len(G),c,*R,*T))
                        for g in G:digest.update(struct.pack('<10I',*g))
                        normal.update(step=1,groups=len(G),directions=16*len(G),rectangle=g0,diagonal=g1,
                            passed=g2,fallback=g3,post=c,localCuts=c*(st['mark']-off),
                            localRefined=c*(st['refined']-ref))
                        off,ref=st['mark'],st['refined']
                        before[i][p]=T;pos+=1
                    normal['covered']=st['covered']
                    assert normal['step']==pos-start and st['groups']==normal['groups']
                    out.append([name,n,block,start,pos]+[normal[x]for x in KEYS])
                pred='z'+str(pos);block+=1
            assert pos>int(name[3:])
        prev=state
    assert len(out)==high_idx-low and out[0][2]==low and out[-1][2]==high_idx-1
    assert digest.hexdigest()==ledger['trace']['chunks'][part]
    return out
def inventory(rows):
    out=io.StringIO();writer=csv.writer(out,delimiter='\t',lineterminator='\n')
    writer.writerow(FIELDS);writer.writerows(rows)
    return out.getvalue().encode()
def verify(rows):
    assert len(rows)==157 and rows[0][3]==0 and rows[-1][4]==28242
    total=Counter()
    for i,row in enumerate(rows):
        assert row[2]==i and (not i or rows[i-1][4]==row[3])
        assert len(row)==len(FIELDS)
        total.update(dict(zip(KEYS,row[5:])))
        assert row[4]-row[3]==row[5] and 16*row[6]==row[7]==sum(row[8:12])
    assert total==Counter(step=28242,groups=388359,directions=6213744,rectangle=4547893,
        diagonal=186845,passed=1478892,fallback=114,post=11288,localCuts=435320,
        localRefined=77799,covered=2964217)
    return dict(total)
def workload(src,base):
    s=src['TriNat']
    for expr in ['Nat.ble (s.1+k*a) (s.2+k*b)','def check (A R : Oct)',
                 'Pressure.check A R p q u v (Pressure.threshold B H p q u v) ||',
                 'R.restricts (clip A x y ((H:Int)-high B (-x) (-y)))']:
        assert s.count(expr)==1
    b=(base/'directions.tsv').read_bytes()
    assert sha256(b).hexdigest()=='2c0868dc6529fd901ea9b9f32265287861ff987599bc9a0616d752cc7d1848d0'
    rows=[[r[0],*map(int,r[1:])]for r in list(csv.reader(b.decode().splitlines(),delimiter='\t'))[1:]]
    assert inventory(rows)==b
    verify(rows)
    workload=list(csv.DictReader((base/'workload.tsv').read_text().splitlines(),delimiter='\t'))
    seen=[]
    for m in workload:
        if m['kind']!='advance':continue
        selected=[r for r in rows if r[0]==m['module']]
        assert selected and len(selected)==int(m['parts'])
        assert all(r[1]==int(m['n'])for r in selected)
        assert selected[0][3]==int(m['first']) and selected[-1][4]==int(m['stop'])
        assert ','.join(f'{r[5]}/{r[6]}'for r in selected)==m['spans']
        assert all(sum(r[k]for r in selected)==int(m[j])for k,j in [(5,'steps'),(6,'groups'),(12,'post'),(15,'covered')])
        seen.extend(selected)
    assert seen==rows
    return rows
def main():
    from inspect_source import check_tree,check_data
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--part',type=int,choices=range(6))
    args=p.parse_args()
    tree=check_tree()[0];check_data(tree)
    src={m:(HERE/r['file']).read_text()for m,r in tree.items()}
    ledger=json.loads((HERE/'ledger.json').read_bytes())
    rows=workload(src,HERE)
    print(json.dumps(verify(rows),sort_keys=True))
    for part in range(6) if args.part is None else [args.part]:
        x,y=PARTS[part:part+2]
        assert segment(src,ledger,part)==rows[x:y]
        print('Product and fallback checks passed for part',part,flush=True)
if __name__=='__main__':main()
