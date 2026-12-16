"""Frozen source and checkpoint structure, with no executable lookup."""
from inspect_source import require,sha_file
from integers import combine,PARTS,HASHES,scan
from packets import roles_check
from pathlib import Path
import json,re
NAME='Clip'
ORDER='4bdf29f0746c6f36fea2caa4f9928189f860efee07e075b4e9e19cdbddd02e59'
GENERATED='3265bfe52511c5479b7264af25c6a2522e613c150e2b32bc60a4331d336ce513'
LEDGER='c1b300f001627846a9000593e7d77005490f43adaa2434a2120d3e521de2db5f'
AUDIT='3bf1c8eaf9f289555ecc491ff66c188438157fa7f7108eb85cf9b168008c6e39'
SIZES={58: [116, 58, 58, 116, 58, 58, 58, 116, 0, 118, 118, 116], 116: [122, 116, 116, 138, 116, 116, 116, 170, 0, 218, 218, 204], 232: [24, 214, 116, 66, 28, 52, 98, 110, 0, 92, 88, 134]}
def numbered(m):return m.startswith(('Run','TriGate')) or re.fullmatch('TriSeed[0-9]+',m) or m=='TriResolved'
def workflow(src,ledger):
    # Check references, counts, declarations and every transition boundary,
    # independent of the archive digest and of all arithmetic predicates.
    require('Nat.ble (s.1+k*a) (s.2+k*b)' in src['TriNat'],'wrong product comparison')
    seek=(NAME=='Seek')
    require(('refineOct A emptyOct' in src['TriNat'])==seek,'wrong projection algorithm')
    for m in ['TriNat','TriRoute','TriMask']:
        require('Oct.holds_of_tight' in src[m],m+' missing containment')
    require('def compatible (i t j u : Nat) : Prop := (bits i t &&& bits j u) ≠ 0' in src['TriSpec'],'changed compatibility')
    require('let p := if m=1 then q else 2*q+j+(q+1)/n' in src['TriTransition'],'changed landing')
    require('i = 9 ∨ i = 10' in src['TriTransition'] and '2 * a.gone * ones a.m' in src['TriTransition'],'changed routing')
    require('def localUpdate := postBox extra' in src['TriMove'],'changed trim')
    require('2*q+j-1' not in src['TriTransition'],'old columns')
    require('terminal z28242 cover0' in src['TriResolved'],'terminal reference')
    require(scan(src,SIZES)==ledger['trace']['scan'],'coverage schedule')
    require(roles_check(src)==ledger['trace']['labels'],'label contract')
    pos=block=0;used=set()
    for n,end in ((58,9305),(116,23097),(232,28242)):
        seed=src['TriSeed'+str(n)]
        if n==58:
            require(seed.count('initialPack ')==11,'initial count')
            work='entryWork 58 s58'
            init='firstStage 58 s58 (by decide) (by decide)'
        else:
            require(seed.count('children (z'+str(pos)+'.out ')==11,'wrong children')
            work=f'doubleWork {n//2} z{pos}.out s{n}'
            init=f'doubled z{pos} s{n} (by decide)'
        require(f'def w{n} : Work := {work}\n' in src[f'TriGate{n}P0'],'wrong start')
        require(f'def begin{n} : Live {n} := {init} cover{n}\n' in src[f'Run{pos}'],'wrong parent')
        before=f'begin{n}'
        while pos<end:
            module=f'Run{pos}';used.add(module);old=pos
            for line in src[module].splitlines():
                if not line.startswith('def z'):continue
                g=re.fullmatch(r'def z(\d+) := advance (\w+) (\[.*\]) (0x[0-9a-f]+) (\d+) (0x[0-9a-f]+) \(by decide \+kernel\)',line)
                require(g and g[2]==before and 0<int(g[5])<=192 and pos+int(g[5])==int(g[1]),'broken advance')
                if block in PARTS[:-1]:
                    require(ledger['pieces'][PARTS.index(block)]['first_command']==pos,'wrong window')
                pos=int(g[1]);block+=1;before=f'z{pos}'
            require(pos>old,'no commands')
        require(pos==end,'incomplete stage')
    require(block==157 and used=={m for m in src if m.startswith('Run')},'checkpoint set')
    require('finalWork 232 z28242.out' in src['TriGate0P0'],'wrong final work')
def fingerprint(items):
    import hashlib
    return hashlib.sha256(''.join(k+'\t'+v+'\n' for k,v in sorted(items)).encode()).hexdigest()
def check_data(rows,base):
    # Pin the inventory independently of the editable, human-readable manifest.
    require(sha_file(base/'ORDER.tsv')==ORDER,'wrong order or variant')
    require(sha_file(base/'ledger.json')==LEDGER,'damaged static record')
    ledger=json.loads((base/'ledger.json').read_bytes())
    require(ledger['method']==NAME and ledger['total']==combine(ledger['trace'],ledger['pieces']),'record mismatch')
    src={}
    for m,r in rows.items():
        path=base/r['file']
        require(path==base/'src'/(m+'.lean') and sha_file(path)==r['source'],'wrong input '+m)
        src[m]=path.read_text('utf8')
    require(fingerprint((n,r['source'])for n,r in rows.items()if numbered(n))==GENERATED,'generated source')
    require(fingerprint((r['audit'],r['check'])for r in rows.values()if 'audit'in r)==AUDIT,'audit signature')
    workflow(src,ledger)
    from products import workload
    workload(src,base)
    d=json.loads((base/'basis.json').read_bytes())
    require(d['variant']==NAME and d['lean_checked'] is True,'wrong classification')
    for group,pathways in [('hand',[m for m in src if not numbered(m)]),('generated',[m for m in src if numbered(m)])]:
        values=[src[m]for m in pathways]
        require(d['sizes'][group]==dict(modules=len(values),lines=sum(len(t.splitlines())for t in values),
            bytes=sum(len(t.encode())for t in values)),group+' totals')
    return dict(variant=NAME,blocks=157,steps=28242,groups=388359,final=103,
        ledger='static signatures checked; use integers.py for arithmetic replay')
