#!/usr/bin/env python3
"""Recreate certificate data from the tracked recipes. No network access."""
import argparse
import gzip
from hashlib import sha256
from shutil import copyfileobj
import json
import subprocess
import sys
from tempfile import TemporaryFile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from small.generate import generate

DATA = json.loads((ROOT/'data.json').read_bytes())
PARTS = DATA['interval_parts']
HASHES = DATA['uncompressed_sha256']
CACHE = ROOT/'finite/.rebuild'


def checked(data, expected, name):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f'wrong SHA-256 for {name}')
    return data


def install(name, raw):
    checked(raw, HASHES[name], name)
    dest = ROOT/name
    if dest.exists():
        old = dest.read_bytes()
        if name.endswith('.gz'):
            old = gzip.decompress(old)
        if old != raw:
            raise ValueError(f'keeping different file at {name}')
        print('Confirmed', name)
    else:
        with dest.open('xb') as f:
            f.write(gzip.compress(raw, compresslevel=9, mtime=0) if name.endswith('.gz') else raw)
        print('Created', name)


def path(i):
    return CACHE/f'chunk-{i}.csv'


def build(i):
    part = PARTS[i-1]
    args = [sys.executable, '-EBS', str(ROOT/'finite/generate.py'),
            '--from-bit', str(part['start']), '--to-bit', str(part['stop'])]
    print('Computing finite chunk', i, flush=True)
    raw = subprocess.check_output(args, cwd=ROOT).replace(b'\r\n', b'\n')
    checked(raw, part['sha256'], f'chunk {i}')
    CACHE.mkdir(exist_ok=True)
    if path(i).exists():
        checked(path(i).read_bytes(), part['sha256'], path(i))
    else:
        with path(i).open('xb') as f:
            f.write(raw)
    print('Confirmed finite chunk', i, flush=True)


def hash_stream(stream):
    result = sha256()
    for chunk in iter(lambda: stream.read(2**20), b''):
        result.update(chunk)
    return result.hexdigest()


def coordinates(case):
    name = f'finite/{case}.jsonl.gz'
    target = ROOT/name
    print('Generating', name, flush=True)
    # Stream the large examples to keep memory use independent of total size.
    with TemporaryFile() as tmp:
        args = [sys.executable, '-EBS', str(ROOT/'finite/export.py'), '--case', case]
        subprocess.run(args, stdout=tmp, cwd=ROOT, check=True)
        tmp.seek(0)
        if hash_stream(tmp) != HASHES[name]:
            raise ValueError(f'wrong SHA-256 for {name}')
        if target.exists():
            with gzip.open(target, 'rb') as old:
                if hash_stream(old) != HASHES[name]:
                    raise ValueError(f'keeping different file at {name}')
            print('Confirmed', name)
        else:
            tmp.seek(0)
            with target.open('xb') as dest:
                with gzip.GzipFile(filename='', mode='wb', fileobj=dest,
                                   compresslevel=6, mtime=0) as zipped:
                    copyfileobj(tmp, zipped, 2**20)
            print('Created', name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cases = ('first', 'tight', 'point')
    parser.add_argument('--part', choices=('all', '1', '2', '3', 'small', *cases), default='all')
    part = parser.parse_args().part
    if part in ('all', '1', '2', '3'):
        for i in range(1, 4):
            if part in ('all', str(i)):
                build(i)
        if all(path(i).is_file() for i in range(1, 4)):
            data = b''.join(checked(path(i).read_bytes(), p['sha256'], path(i))
                            for i, p in enumerate(PARTS, 1))
            install('finite/intervals.csv', data)
        else:
            print('The interval file will be assembled when all three chunks are present.')
    if part in ('all', 'small'):
        for name in ('packings', 'powers'):
            install(f'small/{name}.jsonl.gz', b''.join(generate(name)))
    for case in cases:
        if part in ('all', case):
            coordinates(case)


if __name__ == '__main__':
    main()
