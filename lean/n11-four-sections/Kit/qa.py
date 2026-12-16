"""Offline self-tests. All fabricated values stay in temporary test directories."""
import sys
if not(sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__):
    raise SystemExit('Use python3 -IB qa.py')
import contextlib,io,json,re,subprocess,tempfile
from pathlib import Path
def no_subprocess(*args,**kw):
    raise AssertionError('static mode attempted to start a program')
subprocess.Popen=no_subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as v
from inspect_source import *
def reject(f,*args):
    try:f(*args)
    except (ValueError,OSError,KeyError,TypeError,IndexError,AssertionError):return 1
    raise AssertionError(f.__name__+' accepted a damaged fixture')
def names(rows):
    decls={};mentions={};private=set()
    for name,row in rows.items():
        text=(HERE/row['file']).read_text('utf8')
        text=re.sub(r'/\-.*?\-/|--[^\n]*','',text,flags=re.S)
        text=re.sub(r'"[^"\n]*"','',text)
        stack=[];ns=['']
        opening={'{':'}','[':']','(':')','⟨':'⟩','⟪':'⟫'}
        for ch in re.findall(r'[{}\[\]()⟨⟩⟪⟫]',text):
            if ch in opening:stack.append(opening[ch])
            else:require(stack and stack.pop()==ch,'delimiter '+name)
        require(not stack,'unclosed delimiter '+name)
        for line in text.splitlines():
            m=re.match(r'^namespace\s+(\S+)',line)
            if m:ns.append(ns[-1]+m[1]+'.')
            elif re.match(r'^(?:noncomputable )?section\b',line):ns.append(ns[-1])
            elif re.match(r'^end\b',line):
                if len(ns)>1:ns.pop()
            else:
                m=re.match(r'^(?:@\[.*?\] )?(?:(?:protected|private|noncomputable) )*(?:def|theorem|lemma|abbrev|structure|inductive)\s+([^\s:(]+)',line)
                if m:
                    x=ns[-1]+m[1]
                    require(x not in decls or (x in private and 'private ' in line),'repeated declaration '+x)
                    if 'private ' in line:private.add(x)
                    decls[x]=name
        text=re.sub('(?m)^import .*','',text)
        mentions[name]=set(re.findall(r'\b(?:S11|Domino|Tn5|Independent101)(?:\.[A-Za-z_0-9]+)+',text))
    for m,row in rows.items():
        scope=set(closure(rows,[m]))
        for key in row.get('names',[]):
            require(key in decls and decls[key] in scope and key not in private,'unreachable audit '+key)
        for key in mentions[m]:
            if key in decls:require(decls[key] in scope,'unimported token '+key)
            else:require(any(d.startswith(key+'.') for d in decls),'unknown qualified token '+key)
    return len(decls)
def tests():
    sys.argv=[sys.argv[0],'--static']
    v.main()
    rows,_,versions,counts,seal=check_tree()
    print('distinct declaration-like labels',names(rows))
    good="'Test.a' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Test.b' does not depend on any axioms\n"
    requests=['Test.a','Test.b']
    assert checked_axioms(good,requests)=={'Test.a':sorted(SAFE),'Test.b':[]}
    bad=sum(reject(checked_axioms,q,requests) for q in [
        '',good.replace('propext','sorryAx'),good.replace('Quot.sound','Test.extra'),
        good+good,good.splitlines()[0],good.replace('Test.b','Test.c'),good+'not a report'])
    for text in ['axiom bad : False','example : False := by sorry','example : True := by native_decide',
                 '#eval 12','run_cmd test','import Foo Bar','import Foo\nimport Foo']:
        bad+=reject(imports,text)
    with tempfile.TemporaryDirectory() as d:
        p=Path(d);test=p/'sample'
        test.write_bytes(b'hello')
        (p/'SHA256SUMS').write_text(sha(b'hello')+'  sample\n')
        read_manifest(p)
        test.write_bytes(b'hellp');bad+=reject(read_manifest,p)
        test.unlink();bad+=reject(read_manifest,p)
        test.write_bytes(b'hello')
        (p/'extra').write_bytes(b'');bad+=reject(read_manifest,p)
        # A local fixture for log storage only. No proof and no recognized job directory.
        for n in ['logs','records','objects']:(p/n).mkdir()
        phases={k:{'seconds':0.2,'stdout':''} for k in ['compile','replay','audit']}
        phases['audit']['stdout']=good
        phases['compile']['peak_rss_bytes']=123
        v.check_log(phases,{'audit':'fixture','names':requests})
        for invalid in [-1,True,'0',0.1]:
            phases['compile']['peak_rss_bytes']=invalid
            bad+=reject(v.check_log,phases,{'audit':'fixture','names':requests})
        del phases['compile']['peak_rss_bytes']
        key={'module':'Fixture','parents':{'A':'test'}}
        row={'audit':'fixture','names':requests}
        fake=b'not executable or usable'
        h=sha(fake);log=sha(encode(phases))
        cp={'object':h,'log':log,'inputs':key,'id':sha(encode([key,h,log])),'axioms':v.check_log(phases,row)}
        v.safe_save(p/'logs/Fixture.json',phases)
        v.safe_save(p/'records/Fixture.json',cp)
        obj=p/'objects/Fixture.olean';obj.write_bytes(fake)
        v.check_record(p,'Fixture',row,key)
        bad+=reject(v.check_record,p,'Fixture',row,dict(key,parents={}))
        obj.write_bytes(fake+b'!');bad+=reject(v.check_record,p,'Fixture',row,key)
        obj.write_bytes(fake)
        del phases['replay']
        bad+=reject(v.check_log,phases,row)
        v.safe_save(p/'logs/Fixture.json',phases)
        bad+=reject(v.check_record,p,'Fixture',row,key)
    for m in ['PairNat','TriNat','TriMain','TriRoute','TriPatch','TriGate58P0','Run0','TriResolved','TriFinal']:
        q=closure(rows,[m]);print('target',m,len(q))
    # These tests use changed source strings in memory, independently of file inventory.
    import copy
    from inspect_data import workflow
    from integers import combine,entry,replay
    ledger=json.loads((HERE/'ledger.json').read_bytes())
    src={n:(HERE/r['file']).read_text()for n,r in rows.items()}
    for module,term,replacement in [
            ('TriSeed58','initialPack ','fresh '),
            ('TriTransition','i = 9 ∨ i = 10','i = 9 ∨ i = 11'),
            ('TriTransition','2 * a.gone * ones a.m','3 * a.gone * ones a.m'),
            ('TriSeed116','children (z9305.out 0)','children (z9306.out 0)'),
            ('TriMove','(0xbcf0','(0xbce0'),
            ('TriMove','postBox extra','trimBox'),
            ('TriSpec','then 27 else 4','then 27 else 5'),
            ('TriGuardNat','[4,9,7]','[4,9,11]'),
            ('TriGeoNat','pt 999000 999000','pt 999001 999000'),
            ('TriNat','Oct.holds_of_tight','bad'),
            ('TriNat','s.2+k*b','s.2+k*a'),
            ('Run0','advance begin58','advance begin57'),
            ('Run0','firstStage 58','firstStage 57'),
            ('Run9305','doubled z9305','doubled z9306'),
            ('TriGate58P0','w58.beginning','w58.end'),
            ('TriGate58P0','scanned ','scanned 99'),
            ('TriGate0P0','finalWork 232','finalWork 116'),
            ('TriResolved','terminal z28242','terminal z28241')]:
        altered=src.copy()
        assert term in src[module]
        altered[module]=src[module].replace(term,replacement,1)
        bad+=reject(workflow,altered,ledger)
    # Intrinsic numeric tests bypass outer hashes. Corrupt one component at a time.
    line=next(l for l in src['Run0'].splitlines()if l.startswith('def z'))
    fields=line.split()
    assert len(fields)==12 and fields[3]=='advance' and fields[4]=='begin58'
    def try_one(changes):
        state,_=entry(src['TriSeed58'],58,None,0)
        data=fields[:]
        for index,value in changes.items():data[index]=value
        return list(replay(' '.join(data),state,58,0,'begin58',ledger['method']=='Seek',Counter(),True,Counter()))
    assert len(try_one({}))==int(fields[7])
    raw=int(fields[8],0)
    for change in [{7:'0'}, {7:'193'}, {4:'begin116'}, {6:'0x0'}, {8:'0x0'}, {8:hex(raw>>3)},
         {8:hex((raw&~((1<<18)-1))|3|(8<<2))}, {8:hex(raw+(1<<(raw.bit_length()+1)))}]:
        bad+=reject(try_one,change)
    for prop in ('chunk','first_command','first_block','method'):
        altered=copy.deepcopy(ledger['pieces'])
        altered[1][prop]='wrong'
        bad+=reject(combine,ledger['trace'],altered)
    bad+=reject(combine,ledger['trace'],ledger['pieces'][:-1])
    # These empty files exercise only the inventory. No object or certificate can be read.
    with tempfile.TemporaryDirectory() as d:
        root=Path(d);records=root/'records';records.mkdir()
        allrows={'A':{'parents':[]},'B':{'parents':[]},'C':{'parents':['A']}}
        p=records/'C.json';p.touch()
        bad+=reject(v.recorded,root,allrows,list(allrows))
        (records/'A.json').touch()
        assert v.recorded(root,allrows,list(allrows))==['A','C']
        assert v.recorded(root,allrows,['B'])==[]
        (root/'complete.json').touch()
        bad+=reject(v.recorded,root,allrows,list(allrows))
        (records/'B.json').touch()
        assert v.recorded(root,allrows,list(allrows))==list(allrows)
        (records/'Alien.json').touch()
        bad+=reject(v.recorded,root,allrows,list(allrows))
    # Try changes to real files in a disposable copy, including a refreshed
    # outer inventory and a modified dependency table.
    import shutil
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)/'Kit'
        shutil.copytree(HERE,root)
        check_tree(root)
        order=(root/'ORDER.tsv').read_text()
        inventory=(root/'SHA256SUMS').read_text()
        for key,find,replace in [
                ('src/TriFinal.lean','completed','completed1'),
                ('audit/CheckFinal.lean','count_eight','count_only'),
                ('src/Run0.lean','advance begin58','advance begin57'),
                ('src/TriNat.lean','import TriPlane','import DoesNotExist'),
                ('src/TriSeed58.lean','atlas58 : Nat := 0x','atlas58 : Nat := 0x1'),
                ('src/TriMove.lean','postBox extra','badMask extra')]:
            path=root/key
            raw=path.read_text()
            assert find in raw
            fresh=raw.replace(find,replace,1)
            path.write_text(fresh)
            bad+=reject(check_tree,root)
            old=sha(raw.encode());new=sha(fresh.encode())
            changed=order.replace(old,new)
            (root/'ORDER.tsv').write_text(changed)
            outer=inventory.replace(old,new).replace(sha(order.encode()),sha(changed.encode()))
            (root/'SHA256SUMS').write_text(outer)
            bad+=reject(recheck,root)
            (root/'ORDER.tsv').write_text(order)
            (root/'SHA256SUMS').write_text(inventory)
            path.write_text(raw)
        recheck(root)
    print('static QA complete, negative tests',bad,'subprocesses disabled; Lean not run')
def recheck(base):check_data(check_tree(base)[0],base)
if __name__=='__main__':tests()
