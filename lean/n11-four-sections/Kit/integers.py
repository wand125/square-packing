"""Independent integer replay from the emitted Lean literals. No Lean process.
Use --trace for command, terminal and coverage checks. Each --part 0..5 also
verifies all signed comparisons within the selected interval of checkpoints.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys,os,json,argparse,struct,re
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from packets import (normal,dots,roles,tags,S,partition,children,at,rect,valid,bounded,
    EMPTY,post,restore,dictionary,unpack,LIMIT,inside,literal_slots,bound_group,
    covered,columns,entry,roles_check)
from projection import outside,reduce,check_group,examples
PARTS=(0,25,50,75,100,125,157)
HASHES={'seeds':'1dc8212174c1460df5b594cbc1952275168a297a78aac7fc5ac93844ff06924d',
 'updates':'3288cc154ad8b209ed03c1a404b34f7c8fd37641536fb092a23ef6ae1926f36a',
 'groups':'7d969f14e620b17c334168304b2f877b501169e3e8eddd73aab8ed2f5f43b74c',
 'boards':'9eb3d6daff2284c9c7bdc5f9037080fd0a2fc8ee45b9d9c4b239d7e3018f8b05'}
def routes(n,pieces,plans,old,is_seek,st):
    seen=set()
    for i,t,k,q,F in (partition(n) if old is None else children(old)):
        w=min(500000*(x+y)//d for x,y,d in [normal(n,k),normal(n,k+1)])
        points=[dots[roles[i][t]]]
        x,y=zip(*points)
        L=max(w,max(x)-707107,F[0]);R=min(S-w,min(x)+707107,F[1])
        b=max(w,max(y)-707107,F[2]);u=min(S-w,min(y)+707107,F[3],S//2 if (i,t)==(7,0)else S)
        assert L<=R and b<=u
        m=3 if i in (9,10) and old is None else 1
        for j in range(m):
            width=9 if old is None else 3
            a=width*(m*q+j)
            v=at(plans[i],a,width);plans[i]^=v<<a
            h,mask=v&7,v>>3
            d=q if m==1 else 2*q+j+(q+1)//n
            assert h<=4 and (old is None or not mask)
            A=rect(L+(R-L)*j//m,L+(R-L)*(j+1)//m,b,u)
            A=tuple((max if a%2==0 else min)(v,w)for a,(v,w)in enumerate(zip(F,A)))
            if not valid(A):A=EMPTY
            for _ in range(h):A=reduce(A,n,k,i,t,is_seek,st)
            A=outside(A,n,k,i,t,mask,is_seek,st)
            st.update(slices=1,loops=h,guards=mask.bit_count(),initial=h*post[i][t].bit_count())
            if A==EMPTY:continue
            assert (i,d) not in seen and pieces[i][d]==[k,t,A,False],(n,i,t,k,d,A)
            seen.add((i,d))
    assert len(seen)==sum(map(len,pieces)) and not any(plans)

def replay(line,pieces,n,start,pred,is_seek,stats,verify,total):
    hit=re.fullmatch(r'def z(\d+) := advance (\w+) (\[.*\]) (0x\w+) (\d+) (0x\w+) \(by decide \+kernel\)',line)
    end,label,frame,book,count,raw=hit.groups()
    end,book,count,raw=(int(v,0)for v in (end,book,count,raw))
    assert pred==label and end==start+count and 1<=count<=192
    target=restore(pieces,frame)
    w,table=dictionary(book)
    old=[];actor=0
    for _ in range(count):
        if not raw&1:actor+=256;raw>>=1
        elif raw&2:actor=at(raw,2,16);raw>>=18
        else:actor+=256*(2+at(raw,2,4));raw>>=6
        i=actor&15;j=(actor>>4)&15;p=actor>>8&255
        assert actor<65536 and i!=j and max(i,j)<12 and i!=8 and j!=8
        k,t,A,gone=pieces[i][p]
        assert not gone and valid(A) and bounded(A) and k<n
        c=raw&1
        added=at(raw,1,7);mode=at(raw,8,2)
        style=at(raw,10,2);raw>>=12
        if style==0:R=EMPTY
        else:
            Z=unpack(target[i][:8],p)
            if style==1:R=Z
            else:
                change=raw&255;raw>>=8
                extra=raw&255 if style==3 else 0
                if style==3:raw>>=8
                assert not extra&~change
                R=list(A)
                for h in range(8):
                    if (extra>>h)&1:R[h]=raw&LIMIT;raw>>=23
                    elif (change>>h)&1:R[h]=Z[h]
                R=tuple(R)
        assert bounded(R) and inside(R,A)
        if not mode:G=[]
        elif mode==1:
            G=[v for u,v in enumerate(old)if raw>>u&1]
            raw>>=len(old)
        elif mode==2:G=old[:raw&63];raw>>=6
        else:G=old[:]
        for _ in range(added):
            if raw&1:
                part=at(raw,1,3)
                d=at(book,43+38*part,27)
                width=at(d,17,7)
                row=literal_slots(d>>24,at(raw,4,width));raw>>=4+width
            else:
                (row,)=table[at(raw,1,w)];raw>>=1+w
            G.append(bound_group(pieces[j],row))
        old=G[:]
        covered(j,pieces[j],tags[i][t],G,stats)
        if verify:
            for g in G:check_group(A,R,n,k,g,is_seek,total)
        else:
            assert all(0<=g[0]<g[1]<=n and bounded(g[2:])and valid(g[2:]) for g in G)
        T=reduce(R,n,k,i,t,is_seek,stats)
        assert bounded(T) and c==int(T!=R)
        if T==EMPTY:pieces[i][p][3]=True
        else:pieces[i][p][2]=T
        stats.update(steps=1,groups=len(G),clip=c,empty=not G)
        yield (n,i,j,p,k,t,c,R,T,tuple(sorted(G)))
    assert not raw and target==[columns(row)for row in pieces]
    stats.update(blocks=1)

def finish(state,stage,st):
    target=[
        (450000,550000,3327084,3427084,950,1050),
        (450000,550000,450000,550000,950,1050),
        (3350000,3378000,1320000,1370000,950,1050),
        (2327084,2427084,3327084,3427084,950,1050),
        (3327084,3427084,3327084,3427084,950,1050),
        (3350000,3378000,2340000,2390000,950,1050),
        (1439000,1470000,2580000,2620000,1790,1930),
        (2182000,2202000,1900000,1930000,1800,1870),
        (700000,720000,1910000,1960000,1769,1920),
        (1430000,1460000,1230000,1270000,1750,1880),
        (2320000,2390000,694000,730000,1680,1950)]
    place=[4,0,1,2,3,8,10,5,0,6,9,7]
    L=[];s=[]
    for (n,i,p),(k,t,A)in state.items():
        if n!=stage or not valid(A):continue
        l,r,b,u,lo,hi=target[place[i]]
        L.append(min(S-A[1]-l,r+A[0]-S,S-A[3]-b,u+A[2]-S))
        horizontal=normal(n,k)[0]>normal(n,k)[1]
        for j in (k,k+1):
            x,y,_=normal(n,j)
            if not horizontal:x,y=y,-x
            assert abs(y)<x
            D=1000*(x+y)
            s.append(min(D-lo*x,hi*x-D)*1000//x)
    assert (len(L),min(L),min(s))==(103,21,1359)
    st.update(final=len(L),position=min(L),slope=min(s))

def skip(line,pieces,n,start,pred):
    # Reconstruct a checkpoint outside a requested slice. Its full ordered
    # column digest is pinned separately and --trace replays all commands.
    hit=re.fullmatch(r'def z(\d+) := advance (\w+) (\[.*\]) (0x\w+) (\d+) (0x\w+) \(by decide \+kernel\)',line)
    end,label,frame,_,count,_=hit.groups()
    assert label==pred and int(end)==start+int(count)
    target=restore(pieces,frame)
    for i,ys in enumerate(pieces):
        v=target[i]
        for p,t in enumerate(ys):
            flag=at(v[8],25*p,25)
            assert flag in (0,1<<24)
            t[2]=unpack(v[:8],p)
            t[3]=bool(flag)
        assert columns(ys)==v
    return int(end)
def scan(src,sizes):
    stages={58:[58*len(row)for row in tags],116:sizes[58],232:sizes[116],0:sizes[232]}
    answer={}
    for n,counts in stages.items():
        pred=f'w{n}.beginning';cursor=parts=0
        for m,v in src.items():
            if not m.startswith(f'TriGate{n}P'):continue
            for line in v.splitlines():
                if not line.startswith('theorem'):continue
                g=re.fullmatch(r'theorem (\w+) : w(\d+)\.(upto (\d+) (\d+)|done) := scanned (\d+) ([\w.]+) \(by decide \+kernel\)',line)
                node,degree,phase,i,p,fuel,before=g.groups()
                assert before==pred and int(degree)==n
                if phase=='done':
                    assert node==f'cover{n}'
                    i,p=12,0
                else:
                    assert node==f'c{n}_{i}_{p}'
                    i,p=int(i),int(p)
                    assert 0<=i<12 and 0<=p<=counts[i]
                cursor+=int(fuel);parts+=1
                assert cursor==sum(counts[:i])+i+p
                pred=node
        assert pred==f'cover{n}' and cursor==sum(counts)+12
        answer[str(n)]=[cursor-12,parts]
    assert answer=={'58':[870,28],'116':[990,11],'232':[1650,6],'0':[1022,3]}
    return answer
def run(src,kind,part='trace',pause=None):
    assert kind in ('Clip','Seek')
    seek=(kind=='Seek')
    assert ('refineOct A emptyOct' in src['TriNat'])==seek
    all_rows=part in ('trace','all')
    check_pairs=(part!='trace')
    low,high=(0,157)if all_rows else PARTS[part:part+2]
    records=Counter();comparisons=Counter();sizes={}
    examples()
    result={'method':kind,'labels':roles_check(src),'first_block':low,'after_block':high}
    hashes={k:sha256() for k in HASHES}
    chunks=[sha256()for i in range(len(PARTS)-1)]
    prev=None;pos=block=0
    for n,end,num,live in [(58,9305,990,825),(116,23097,1650,511),(232,28242,1022,103)]:
        state,plans=entry(src['TriSeed'+str(n)],n,prev,pos)
        sizes[n]=list(map(len,state));assert sum(sizes[n])==num
        if all_rows:routes(n,state,plans,prev,seek,records)
        for i,row in enumerate(state):
            for p,(k,t,A,g)in enumerate(row):
                assert not g and valid(A)
                hashes['seeds'].update(struct.pack('<13I',n,i,p,k,t,*A))
        pred=f'begin{n}'
        while pos<end:
            first=pos
            for text in src[f'Run{pos}'].splitlines():
                if not text.startswith('def z'):continue
                if pause:pause()
                if low<=block<high:
                    if block==low:result['first_command']=pos
                    u=next(j for j in range(6)if block<PARTS[j+1])
                    for a,i,j,p,k,t,c,R,T,G in replay(text,state,n,pos,pred,seek,records,check_pairs,comparisons):
                        w=struct.pack('<24I',a,i,j,p,k,t,len(G),c,*R,*T)
                        hashes['updates'].update(w);chunks[u].update(w)
                        for g in G:
                            w=struct.pack('<10I',*g)
                            hashes['groups'].update(w);chunks[u].update(w)
                        pos+=1
                    if block+1==high:result['after_command']=pos
                else:pos=skip(text,state,n,pos,pred)
                block+=1;pred=f'z{pos}'
                hashes['boards'].update(struct.pack('<II',n,pos))
                for row in state:
                    for v in columns(row):
                        hashes['boards'].update(v.to_bytes((25*len(row)+7)//8,'little'))
            assert pos>first
        assert pos==end and sum(not dead for row in state for k,t,A,dead in row)==live
        prev=state
    assert block==157 and records['blocks']==high-low
    finish({(n,i,p):(k,t,A) for i,row in enumerate(state)
        for p,(k,t,A,d)in enumerate(row)if not d},n,records)
    assert records['steps']==result['after_command']-result['first_command']
    if all_rows:
        assert (records['slices'],records['groups'],records['steps'],records['clip'])==(3774,388359,28242,11288)
        assert (records['covered'],records['guards'],records['loops'])==(2964217,2794,5978)
        assert records['empty']==0 and records['initial']==19682
        assert (records['mark'],records['refined'])==(1029738,192447)
        result['chunks']=[h.hexdigest()for h in chunks]
    else:result['chunk']=chunks[part].hexdigest()
    for k,h in hashes.items():
        if all_rows or k in ('seeds','boards'):assert h.hexdigest()==HASHES[k],k
    if check_pairs:
        c=comparisons
        assert c['groups']==records['groups']
        assert c['gap']+c['upper']+c['active']==16*c['groups']
        if all_rows:check_counts(c,seek)
    result.update(scan=scan(src,sizes),statistics=records,comparisons=comparisons)
    return result
def check_counts(c,seek):
    assert c['groups']==388359 and c['gap']==4547893
    if seek:
        assert c['active']==1665851 and c['invalid']==103150 and c['fallback']==24332
    else:
        assert c['active']==1479006 and c['invalid']==282 and c['upper']==186845
def combine(trace,parts):
    assert len(parts)==6
    start=0;totals=Counter();add=Counter()
    for j,slice in enumerate(parts):
        assert trace['chunks'][j]==slice['chunk']
        assert slice['method']==trace['method'] and slice['labels']==trace['labels']
        assert slice['first_command']==start and slice['scan']==trace['scan']
        assert (slice['first_block'],slice['after_block'])==PARTS[j:j+2]
        start=slice['after_command'];totals.update(slice['comparisons']);add.update(slice['statistics'])
    assert start==28242
    for k in ('groups','blocks','covered','steps','clip','empty'):
        assert add[k]==trace['statistics'][k]
    check_counts(totals,trace['method']=='Seek')
    return dict(method=trace['method'],commands=start,directions=16*totals['groups'],
        hashes=HASHES,comparison=totals,stats=trace['statistics'])
def expected(row,ledger,section):
    direct=row.copy()
    if section=='all':
        totals=direct.pop('comparisons')
        assert totals==ledger['total']['comparison']
        direct['comparisons']={}
        assert direct==ledger['trace']
    elif section=='trace':assert direct==ledger['trace']
    else:assert direct==ledger['pieces'][section]
def check_cli():
    from inspect_source import check_tree,check_data,encode
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--part',type=int,choices=range(6))
    g.add_argument('--trace',action='store_true')
    g.add_argument('--all',action='store_true')
    p.add_argument('--max-load',type=float,default=30)
    args=p.parse_args()
    def pace():
        if os.getloadavg()[0]>args.max_load:raise SystemExit('high load')
    pace()
    rows=check_tree()[0]
    check_data(rows)
    contract=json.loads((D/'ledger.json').read_text())
    src={m:(D/r['file']).read_text()for m,r in rows.items()}
    task='all'if args.all else args.part if args.part is not None else 'trace'
    report=run(src,contract['method'],task,pace)
    expected(report,contract,task)
    print(encode(report).decode().strip())
    print('Static integer witness check passed; Lean has not been invoked.')
if __name__=='__main__':check_cli()
