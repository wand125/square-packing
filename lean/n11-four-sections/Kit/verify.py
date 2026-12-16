"""Offline S11 verification. The default only examines the distributed source."""
import argparse,contextlib,datetime,fcntl,json,os,re,shutil,signal,subprocess,sys,tempfile,time
from pathlib import Path
if not(sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__):
    raise SystemExit('Use python3 -IB verify.py ...')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from inspect_source import (HERE,FINAL,VERSION,LEAN,PUBLIC,check_tree,check_data,closure,modpath,
    sha,sha_file,encode,require,checked_axioms)
def say(**d):
    print(encode(d).decode().strip(),flush=True)
def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def safe_save(p,data):
    with tempfile.NamedTemporaryFile(dir=p.parent,prefix='.tmp-',delete=False) as tmp:
        tmp.write(encode(data));tmp.flush();os.fsync(tmp.fileno())
    os.replace(tmp.name,p)
def load(p):
    require(p.is_file() and not p.is_symlink(),'missing record '+p.name)
    return json.loads(p.read_bytes())
def subdir(p):
    p.mkdir(parents=True,exist_ok=True)
    require(p.is_dir() and not p.is_symlink(),'not a directory '+str(p))
    return p
@contextlib.contextmanager
def locked(f):
    require(not f.is_symlink(),'lock symlink')
    with f.open('a+b') as fd:
        try:fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:yield False;return
        yield True
@contextlib.contextmanager
def seat(a):
    end=time.monotonic()+a.wait
    while True:
        for i in range(a.seats):
            with locked(a.locks/('lock'+str(i))) as ok:
                if ok:yield i;return
        require(time.monotonic()<end,'shared seats busy')
        time.sleep(.4)
def pressure(a):
    free=shutil.disk_usage(a.work).free
    require(free>=a.free_gib*(1<<30),'low disk space')
    require(os.getloadavg()[0]<=a.max_load,'high one-minute load')
    if sys.platform=='darwin':
        value=subprocess.check_output(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'],timeout=4,text=True)
        require(int(value.strip())==1,'memory pressure')
        listing=subprocess.check_output(['/bin/ps','-A','-o','pcpu=,ni=,ucomm='],timeout=4,text=True)
        heavy=active=0
        for line in listing.splitlines():
            fields=line.split(None,2)
            if len(fields)==3:
                pc,nice,proc=fields;prog=Path(proc).name
                active+=int(prog=='lean')
                heavy+=int(float(pc)>=20 and (int(nice)>=10 or prog in ('lean','lake','clang++','cc1plus')))
        require(heavy<6 and active<2,'other active computations')
    elif sys.platform.startswith('linux') and Path('/proc/meminfo').is_file():
        stats=Path('/proc/meminfo').read_text()
        available=re.search(r'MemAvailable:\s+(\d+) kB',stats)
        require(available and int(available[1])>=2*1024**2,'low available RAM')
    require(os.getpriority(os.PRIO_PROCESS,0)>=12,'priority')
def options(root,libs,home):
    return dict(PATH='/usr/bin:/bin',HOME=str(home),LANG='C',LC_ALL='C',
        LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_SYSROOT=str(root),LEAN_NUM_THREADS='1')
def measured(a,folder,args,env,code):
    require(hasattr(os,'wait4')and (sys.platform=='darwin'or sys.platform.startswith('linux')),
            'peak RSS requires Linux or macOS with wait4')
    with tempfile.TemporaryFile(dir=folder)as cin,tempfile.TemporaryFile(dir=folder)as cout,tempfile.TemporaryFile(dir=folder)as cerr:
        cin.write(code.encode());cin.seek(0)
        p=subprocess.Popen(args,cwd=folder,env=env,stdin=cin,stdout=cout,stderr=cerr,start_new_session=True)
        limit=time.monotonic()+a.timeout
        try:
            while True:
                pid,status,usage=os.wait4(p.pid,os.WNOHANG)
                if pid:
                    assert pid==p.pid
                    p.returncode=os.waitstatus_to_exitcode(status)
                    break
                if time.monotonic()>=limit:raise subprocess.TimeoutExpired(args,a.timeout)
                time.sleep(.025)
        except BaseException:
            if p.poll()is None:
                with contextlib.suppress(ProcessLookupError):os.killpg(p.pid,signal.SIGKILL)
            p.wait();raise
        cout.seek(0);cerr.seek(0)
        peak=int(usage.ru_maxrss)*(1 if sys.platform=='darwin' else 1024)
        require(peak>=0,'unexpected resident set size')
        return p,cout.read(),cerr.read(),peak
def invoke(a,folder,args,env,code=''):
    pressure(a)
    start=time.monotonic()
    if a.rss:
        p,out,err,peak=measured(a,folder,args,env,code)
    else:
        p=subprocess.Popen(args,cwd=folder,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE,start_new_session=True)
        try:out,err=p.communicate(code.encode(),timeout=a.timeout)
        except BaseException:
            if p.poll() is None:
                with contextlib.suppress(ProcessLookupError):os.killpg(p.pid,signal.SIGKILL)
            p.wait();raise
    sec=round(time.monotonic()-start,5)
    msg=out.decode('utf8')
    if p.returncode or err or re.search(r"error:|sorryAx|uses .sorry.",msg):
        raise RuntimeError('exit '+str(p.returncode)+'\n'+(msg+err.decode('utf8','replace'))[:16000])
    info={'seconds':sec,'stdout':msg}
    if a.rss:info['peak_rss_bytes']=peak
    return info
def environment(a,versions,extern,rows):
    root=a.sysroot;exe=root/'bin/lean';pkgs=a.packages;home=a.work/'home'
    std=root/'lib/lean';libs=[pkgs/n/'.lake/build/lib/lean' for n in versions]
    libs=[v for v in libs if v.is_dir()]
    require(exe.is_file() and std.is_dir() and libs,'missing toolchain or libraries')
    for p in [root,*libs,a.work]:require(os.pathsep not in str(p),'search path separator in path')
    for name in extern+['LeanChecker']:
        f=modpath(name).with_suffix('.olean')
        require(sum((dir/f).is_file() for dir in [std,*libs])==1,'external import '+name)
    for name in rows:
        f=modpath(name).with_suffix('.olean')
        require(not any((dir/f).exists() for dir in [std,*libs]),'shadowed import '+name)
    for name,rev in versions.items():
        p=pkgs/name
        # Prepared public checkouts only. No fetch and no use of project executables.
        commit=subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=5,
            env={'PATH':os.environ.get('PATH','/usr/bin:/bin'),'HOME':str(home),'GIT_CONFIG_NOSYSTEM':'1'})
        require(commit.strip()==rev,'revision '+name)
    entries=[]
    for idx,d in enumerate([std,*libs]):
        for f in sorted(d.rglob('*')):
            require(not f.is_symlink(),'library symlink '+str(f))
            if f.is_file() and f.name.endswith(('.olean','.olean.private','.olean.server','.ir','.dylib','.so')):
                entries.append([idx,f.relative_to(d).as_posix(),sha_file(f)])
    signature=sha(encode(entries))
    version=invoke(a,a.work,[str(exe),'--version'],options(root,libs,home))['stdout'].strip()
    require('version '+VERSION+',' in version and 'commit '+LEAN+',' in version,'wrong Lean release '+version)
    return exe,libs,dict(toolchain=version,exe=sha_file(exe),libraries=signature,packages=versions)
def check_log(phases,r):
    expect=['compile','replay']+(['audit'] if 'audit' in r else [])
    require(set(phases)==set(expect),'missing check')
    for item in phases.values():
        if 'peak_rss_bytes' in item:
            require(type(item['peak_rss_bytes'])is int and item['peak_rss_bytes']>=0,'bad resident set size')
        require({'seconds','stdout'}<=set(item)<={'seconds','stdout','peak_rss_bytes'} and
                isinstance(item['seconds'],(float,int)) and
                item['seconds']>=0 and not re.search(r"error:|sorryAx|uses .sorry.",item['stdout']),'failed check')
    require(not phases['replay']['stdout'].strip(),'unexpected replay message')
    return checked_axioms(phases['audit']['stdout'],r['names']) if 'audit' in r else {}
def keys(env_id,name,r,prior):
    return dict(environment=env_id,module=name,source=r['source'],audit=r.get('check'),
        parents={k:prior[k] for k in r['parents']})
def check_record(base,name,r,fields):
    cp=base/'records'/(name+'.json')
    rec=load(cp)
    require(rec['inputs']==fields and rec['id']==sha(encode([fields,rec['object'],rec['log']])),name+' identity')
    obj=base/'objects'/modpath(name).with_suffix('.olean')
    require(sha_file(obj)==rec['object'],name+' object')
    log=base/'logs'/(name+'.json')
    require(sha_file(log)==rec['log'],name+' log')
    phases=load(log)
    require(check_log(phases,r)==rec['axioms'],name+' axiom receipt')
    return rec,obj
def replay_code(name):
    modpath(name)
    return 'import LeanChecker\n#eval replayFromImports '+chr(96)+name+'\n'
def process(a,name,r,fields,exe,libs,verified,slot):
    w=a.work;src=HERE/r['file'];out=w/'objects'/modpath(name).with_suffix('.olean')
    subdir(out.parent);phases={}
    with tempfile.TemporaryDirectory(dir=w,prefix='one-') as tmp:
        folder=Path(tmp);source=modpath(name).with_suffix('.lean');obj=modpath(name).with_suffix('.olean')
        subdir((folder/source).parent)
        b=src.read_bytes();require(sha(b)==r['source'],'input changed '+name)
        (folder/source).write_bytes(b)
        env=options(a.sysroot,[folder,verified,*libs],w/'home')
        def call(phase,args,code=''):
            safe_save(w/'progress.json',dict(module=name,phase=phase,slot=slot,start=now()))
            try:phases[phase]=invoke(a,folder,[str(exe),'-j1',*args],env,code)
            except BaseException as e:
                safe_save(w/'progress.json',dict(module=name,phase=phase,stopped=now(),error=str(e)[:16000]))
                raise
        call('compile',['-o',str(obj),str(source)])
        digest=sha_file(folder/obj)
        call('replay',['--stdin'],replay_code(name))
        if 'audit' in r:
            b=(HERE/r['audit']).read_bytes()
            require(sha(b)==r['check'],'audit changed '+name)
            call('audit',['--stdin'],b.decode())
        axioms=check_log(phases,r)
        require(sha_file(folder/obj)==digest,'changed during replay')
        log=sha(encode(phases));ident=sha(encode([fields,digest,log]))
        rec=dict(inputs=fields,object=digest,log=log,id=ident,axioms=axioms,stamp=now(),timeout=a.timeout)
        os.replace(folder/obj,out)
        safe_save(w/'logs'/(name+'.json'),phases)
        safe_save(w/'records'/(name+'.json'),rec)
        say(module=name,phases={k:v['seconds'] for k,v in phases.items()},axioms=axioms,record=ident)
def recorded(work,rows,targets):
    have=set()
    for p in (work/'records').iterdir():
        if p.suffix!='.json':continue
        require(p.is_file() and not p.is_symlink() and p.stem in rows,'unexpected record '+p.name)
        have.add(p.stem)
    for name in have:
        require(all(parent in have for parent in rows[name]['parents']),'missing recorded dependency '+name)
    if (work/'complete.json').exists():require(have==set(rows),'lost records after completion')
    return [name for name in targets if name in have]
def verify_run(a,rows,extern,versions,seal,targets):
    w=a.work;envfile=w/'environment.json';running=a.run
    if running:
        for sub in ['records','logs','objects','home']:subdir(w/sub)
        with seat(a):
            pressure(a)
            exe,libs,host=environment(a,versions,extern,rows)
        env=dict(kit=seal,host=host)
        if envfile.exists():require(load(envfile)==env,'different source or environment, use fresh work')
        else:
            require(not any((w/'records').iterdir()),'records missing environment')
            safe_save(envfile,env)
    else:
        env=load(envfile)
        require(env['kit']==seal and env['host']['packages']==versions and 'commit '+LEAN+',' in env['host']['toolchain'],'recorded environment')
        targets=recorded(w,rows,targets)
    fingerprint=sha(encode(env));prior={};certs={};fresh=0;rss=[];phases=0
    tmp=tempfile.TemporaryDirectory(dir=w,prefix='ready-') if running else contextlib.nullcontext()
    with tmp as staging:
        for name in targets:
            r=rows[name];fields=keys(fingerprint,name,r,prior)
            cp=w/'records'/(name+'.json')
            if running and not cp.exists():
                if a.limit and fresh>=a.limit:break
                with seat(a) as idx:process(a,name,r,fields,exe,libs,Path(staging),idx)
                fresh+=1
            rec,obj=check_record(w,name,r,fields)
            prior[name]=rec['id'];certs.update(rec['axioms'])
            for phase,item in load(w/'logs'/(name+'.json')).items():
                phases+=1
                if 'peak_rss_bytes' in item:rss.append((item['peak_rss_bytes'],name,phase))
            if running:
                path=Path(staging)/modpath(name).with_suffix('.olean');subdir(path.parent)
                os.link(obj,path)
    full=list(prior)==list(rows)
    if full:
        require({p.name for p in (w/'records').iterdir() if p.suffix=='.json'}=={m+'.json' for m in rows},'extra record')
        require(all(n in certs for n in PUBLIC) and len(certs)==32,'missing public assertion')
        require(check_tree()[-1]==seal,'kit changed')
    summary=dict(status='all-records' if full else 'partial-records',kit=seal,environment=fingerprint,
        count=len(prior),total=len(rows),chain=sha(encode(prior)),claims={k:certs[k] for k in PUBLIC if k in certs},
        axioms_checked=len(certs))
    if running:
        safe_save(w/'progress.json',summary)
        if full:safe_save(w/'complete.json',summary)
    elif full:require(load(w/'complete.json')==summary,'missing complete summary')
    if rss:
        peak,tag,phase=max(rss)
        say(peak_rss_bytes=peak,module=tag,phase=phase,rss_phases=len(rss),phases=phases)
    say(**summary,mode='run' if running else 'receipt',built=fresh)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    for flag in ['static','run','receipt']:group.add_argument('--'+flag,action='store_true')
    for x in ['sysroot','packages','work','locks']:p.add_argument('--'+x,type=Path)
    p.add_argument('--target',nargs='+',default=[FINAL])
    p.add_argument('--limit',type=int,default=0,help='max number of new modules, 0 = all targets')
    p.add_argument('--timeout',type=int,default=300)
    p.add_argument('--seats',type=int,choices=[1,2],default=1)
    p.add_argument('--wait',type=int,default=0)
    p.add_argument('--free-gib',type=int,default=20)
    p.add_argument('--max-load',type=int,default=16)
    p.add_argument('--rss',action='store_true',help='record peak resident set size for each new process')
    a=p.parse_args()
    rows,extern,versions,counts,seal=check_tree()
    targets=closure(rows,a.target)
    say(mode='source-only',kit=seal,targets=len(targets),external=len(extern),sizes=counts,trace=check_data(rows))
    if not(a.run or a.receipt):return
    require(a.work,'--work required')
    a.work=a.work.resolve()
    require(not a.work.is_relative_to(HERE),'--work outside Kit')
    if a.run:
        require(a.sysroot and a.packages and a.locks,'provide --sysroot --packages --locks')
        require(a.limit>=0 and 1<=a.timeout<=600 and a.free_gib>=20 and 1<=a.max_load<=16 and 0<=a.wait<=3600,'limits')
        for k in ['sysroot','packages','locks']:
            path=getattr(a,k).resolve()
            require(path.is_dir() and not path.is_relative_to(HERE),'invalid --'+k)
            setattr(a,k,path)
        for root in [a.sysroot,a.packages]:
            require(not a.work.is_relative_to(root) and not root.is_relative_to(a.work),'separate work and dependencies')
        require(not a.locks.is_relative_to(a.work),'keep locks outside work')
        for sig in [signal.SIGTERM,signal.SIGHUP]:
            signal.signal(sig,lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
        os.umask(0o077)
        if os.getpriority(os.PRIO_PROCESS,0)<12:os.setpriority(os.PRIO_PROCESS,0,12)
        subdir(a.work)
        marker=a.work/'S11-WORK'
        if not marker.exists():
            require(not any(a.work.iterdir()),'new work directory must be empty')
            with marker.open('xb') as fd:fd.write((seal+'\n').encode())
    else:require(a.work.is_dir() and (a.work/'run.lock').is_file(),'missing work')
    require((a.work/'S11-WORK').read_bytes()==(seal+'\n').encode(),'foreign work directory')
    with locked(a.work/'run.lock') as ok:
        require(ok,'this output is in use')
        verify_run(a,rows,extern,versions,seal,targets)
if __name__=='__main__':
    try:main()
    except KeyboardInterrupt:raise SystemExit('Interrupted. Resume using the same inputs.')
    except Exception as e:raise SystemExit(type(e).__name__+': '+str(e))
