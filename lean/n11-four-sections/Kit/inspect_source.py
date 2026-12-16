"""Check this frozen input without locating or launching a Lean executable."""
from pathlib import Path
from collections import Counter
import csv, hashlib, json, re
HERE=Path(__file__).resolve().parent
FINAL='TriFinal'
ROOT_SHA='7b0ec9589b640886f8beba7ed16a0237961766b59ca7a0b3d8c6a4eb0fa01239'
CHECK_SHA='ef4b07b3bdae4df9dfe509b30ab68bb567ecbd2be0012303a7107e880161903e'
LEAN='513160ea59dfd60defec325636bbc5215a8a6e7e'
VERSION='4.29.0-rc8'
PUBLIC=['S11.Single.'+s for s in ['completed','reduce_one','exact_pose','describe','count_eight']]
AUDITS={'CheckGuard': 'TriGuardSound', 'CheckTriGeo': 'TriMain', 'AuditNat': 'TriNat', 'CheckSolve': 'TriRoute', 'CheckPatch': 'TriPatch', 'CheckResolved': 'TriResolved', 'CheckFinal': 'TriFinal'}
SAFE={'propext','Classical.choice','Quot.sound'}
def require(test,label):
    if not test: raise ValueError(label)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def encode(x):
    return (json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'))+'\n').encode()
def sha_file(p):
    require(p.is_file() and not p.is_symlink(),str(p))
    h=hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def modpath(m):
    require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*',m),m)
    return Path(m.replace('.','/'))
def read_manifest(base=HERE):
    path=base/'SHA256SUMS'
    require(path.is_file() and not path.is_symlink(),'missing SHA256SUMS')
    raw=path.read_bytes();files={}
    for row in raw.decode().splitlines():
        value,key=row.split('  ')
        require(re.fullmatch('[0-9a-f]{64}',value) and key not in files and
                re.fullmatch('[A-Za-z0-9_.][A-Za-z0-9_./-]*',key) and '..' not in key and
                Path(key).as_posix()==key,'invalid hash entry '+key)
        files[key]=value
    actual=set()
    for f in base.rglob('*'):
        require(not f.is_symlink(),'link '+str(f))
        if f!=path and not f.is_dir():actual.add(f.relative_to(base).as_posix())
    require(actual==set(files),'unexpected/missing files '+repr(sorted(actual^set(files))[:10]))
    for key,h in files.items():require(sha_file(base/key)==h,'hash '+key)
    return files,sha(raw)
def imports(text):
    require(not re.search(r'(?m)^\s*(?:axiom|unsafe|partial|run_cmd|#eval|#run|#exit|#guard_msgs|opaque|initialize|builtin_initialize)\b|\b(?:native_decide|implemented_by|extern|run_tac|sorryAx|admit|sorry|axiom)\b',text),'disallowed source form')
    mods=[]
    for row in text.splitlines():
        if re.match(r'\s*(?:(?:public|meta)\s+)*import\b',row):
            m=re.fullmatch(r'import (\S+)',row)
            require(m,'noncanonical import '+row[:140])
            modpath(m[1]);mods.append(m[1])
    require(len(set(mods))==len(mods),'repeated import')
    return mods
def prints(text):
    names=re.findall(r'^#print axioms (\S+)$',text,re.M)
    require(names and len(set(names))==len(names),'no or duplicate axiom requests')
    for name in names:modpath(name)
    return names
def checked_axioms(output,names):
    found={}
    for line in output.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
        require(m and m[1] in names and m[1] not in found,'unexpected or duplicate audit line '+line[:180])
        deps=m[2].split(', ') if m[2] else []
        require(set(deps)<=SAFE and len(set(deps))==len(deps),'unapproved axiom '+line[:160])
        found[m[1]]=sorted(deps)
    require(list(found)==list(names),'missing or misordered axiom reports')
    return found
def closure(rows,targets):
    seen=set();todo=list(targets)
    while todo:
        m=todo.pop()
        require(m in rows,'unknown target '+m)
        if m not in seen:
            seen.add(m);todo.extend(rows[m]['parents'])
    return [m for m in rows if m in seen]
def check_tree(base=HERE):
    files,seal=read_manifest(base);rows={};extern=set();tot=Counter()
    for i,row in enumerate(csv.DictReader((base/'ORDER.tsv').read_text('utf8').splitlines(),delimiter='\t')):
        name=row['module'];key='src/'+modpath(name).as_posix()+'.lean'
        require(int(row['number'])==i and name not in rows and
                name.split('.')[0] not in ('Lean','Init','Std','Lake','Mathlib','LeanChecker'),name)
        b=(base/key).read_bytes();txt=b.decode()
        require(sha(b)==row['source']==files[key] and int(row['lines'])==len(b.splitlines()) and
                int(row['bytes'])==len(b),name+' size or hash')
        imp=imports(txt)
        require(','.join(imp)==row['imports'],name+' dependency mismatch')
        ps=[]
        for dep in imp:
            if dep.startswith('Mathlib.'):extern.add(dep)
            else:
                require(dep in rows,name+' out of order '+dep);ps.append(dep)
        rows[name]=dict(file=key,source=sha(b),parents=ps,imports=imp)
        tot.update(modules=1,lines=len(b.splitlines()),bytes=len(b))
    require(set(k for k in files if k.startswith('src/'))=={r['file']for r in rows.values()},'src coverage')
    require(len(extern)==16 and rows[FINAL]['source']==ROOT_SHA and closure(rows,[FINAL])==list(rows),'closure')
    require(tot=={'modules': 114, 'lines': 6819, 'bytes': 1725253},'source dimensions')
    require({k for k in files if k.startswith('audit/')}=={'audit/'+k+'.lean' for k in AUDITS},'audit coverage')
    for case,name in AUDITS.items():
        key='audit/'+case+'.lean';text=(base/key).read_text('utf8')
        require(imports(text)==[name],case+' import')
        names=prints(text)
        if name==FINAL:
            require(files[key]==CHECK_SHA and names==PUBLIC and len(re.findall(r'^example\b',text,re.M))==5,'public type contract')
        rows[name].update(audit=key,check=files[key],names=names)
        tot.update(audits=1,axiom_requests=len(names),examples=len(re.findall(r'^example\b',text,re.M)))
    require(tot['examples']==21 and tot['axiom_requests']==32 and tot['audits']==7,'audit dimensions')
    pkgs=json.loads((base/'env/lake-manifest.json').read_bytes())['packages']
    versions={p['name']:p['rev'] for p in pkgs}
    require(len(pkgs)==len(versions)==9 and versions['mathlib']=='698d2b68b870f1712040ab0c233d34372d4b56df' and
            (base/'env/lean-toolchain').read_text('utf8').strip()=='leanprover/lean4:v'+VERSION,'dependency versions')
    return rows,sorted(extern),versions,dict(tot),seal
def check_data(rows,base=HERE):
    from inspect_data import check_data as inspect
    return inspect(rows,base)
