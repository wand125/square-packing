"""Boundary, negative and arithmetic tests for the finite-interval verifier."""
import argparse
import csv
import json
import subprocess
from math import floor
from random import Random
from pathlib import Path
from tempfile import TemporaryDirectory

from check import F, HEADER, HERE, END, need, floor_sum, verify, check_row
from generate import find
from comparisons import deficit


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f'accepted bad data in {f.__name__}')


def test(cpp=None):
    path = HERE/'intervals.csv'
    text = path.read_text(encoding='ascii')
    src = iter(csv.reader(text.splitlines()))
    need(next(src) == HEADER, 'column names')
    rows = [tuple(map(int,x)) for x in src]
    rng = Random(20261214)
    for _ in range(2000):
        n = rng.randrange(100)
        step, base = (F(rng.randint(-1000,1000),rng.randint(1,59)) for _ in range(2))
        need(floor_sum(n,step,base) == sum(floor(base+j*step) for j in range(n)),
             'floor sum')
    for k in [2,15,32]:
        need(find(k)['N'] == (k-1)**2, 'grid')
    for k in [1,END+1]:
        reject(find,k)
    for z in [2,10,13,16,19,25,30,40]:
        # Substitute k=z^5 in the reference for an independent rational check.
        k = z**5
        a = 1
        while a*a < 2*k-7:
            a *= 2
        t = a//2
        while t:
            if (a-t)**2 >= 2*k-7:
                a -= t
            t //= 2
        want = 4*a
        if k >= 300000:
            want = min(want,(189*z*z+357*z+1229)//10)
        need(deficit(k) == want, 'published formula')
    selected = [rows[0],rows[160],rows[496],next(r for r in rows if r[3]==14),
                next(r for r in rows if r[0]==13354663937),rows[-1]]
    mutations = 0
    for r in selected:
        check_row(r)
        for k in sorted(set([r[0], r[1], (r[0]+r[1])//2])):
            item = find(k)
            need(tuple(item[x] for x in HEADER)==r, 'table-free construction')
            need(item['N']==k*k-r[2], 'transfer count')
        for i in [2,3,5,*range(15,len(HEADER))]:
            bad = list(r)
            bad[i] = {3:99,5:r[0]}.get(i,bad[i]+1)
            reject(check_row,tuple(bad))
            mutations += 1
    # Invalid data on an unselected line must still fail the coverage check.
    lines = text.splitlines(keepends=True)
    malformed = [lines[:-1],lines[:1]+lines[2:],lines[:2]+lines[1:],
                 [lines[0].replace('m_V','m_Z')]+lines[1:],
                 lines[:2]+[lines[2].replace('35,36','36,36')]+lines[3:],
                 lines[:1]+[lines[1].replace('33,34,42','33,34,43')]+lines[2:],
                 lines[:1]+[lines[1].replace('33,34,42','33,34,5000')]+lines[2:],
                 lines[:-1]+[lines[-1].replace(str(END),str(END+1))]]
    with TemporaryDirectory() as tmp:
        file = Path(tmp)/'cover.csv'
        for i,group in enumerate([lines]+malformed):
            data = ''.join(group)
            file.write_text(data,encoding='ascii')
            if not i:
                need(verify(file,6,6)['intervals']==16,'initial rows')
            else:
                reject(verify,file,6,6)
            if cpp:
                res = subprocess.run([cpp,'6','6'],input=data,text=True,capture_output=True)
                need(res.returncode == int(i!=0), 'C++ coverage')
    return dict(floor_sums=2000, sample_intervals=len(selected),
                rejected_records=mutations, rejected_files=len(malformed),
                cpp_file_tests=bool(cpp))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpp', type=Path)
    opt = parser.parse_args()
    print(json.dumps(test(opt.cpp.resolve() if opt.cpp else None),sort_keys=True))
