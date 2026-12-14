#!/usr/bin/env python3
"""Replay the numerical and geometric certificates. Python 3.10+, standard library."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from finite.check import verify as cover, need
from finite.hulls import verify as coordinate_check
from small.check import check as packings
from tail.check import check as estimates
from tail.ranges import check as ranges
from tail.construct import count as large_count


def read(name):
    return json.loads((ROOT/name).read_bytes())


def execute(script, *args):
    return subprocess.check_output([sys.executable, '-EBS', str(ROOT/script), *args],
                                   cwd=ROOT).replace(b'\r\n', b'\n')


def match(actual, expected, name):
    need(actual == expected, f'unexpected result for {name}')


def files():
    for name, digest in read('data.json')['uncompressed_sha256'].items():
        f = ROOT/name
        if not f.is_file():
            raise ValueError(f'missing {name}. Unpack the release or run python3 -IS rebuild.py')
        sha = hashlib.sha256()
        with (gzip.open if name.endswith('.gz') else open)(f, 'rb') as stream:
            for block in iter(lambda: stream.read(2**20), b''):
                sha.update(block)
        match(sha.hexdigest(), digest, name)
    print('All six certificate streams match data.json.')


def finite(part):
    ranges = read('data.json')['interval_parts']
    prev = 32
    summary = dict(first=33, blocks=0, intervals=0, sum_C=0, worst=[1, 0, 0])
    for i, span in enumerate(ranges, 1):
        if part and i != part:
            continue
        a, b = span['start'], span['stop']
        result = cover(ROOT/'finite/intervals.csv', a, b)
        match(result, span['expected'], f'finite part {i}')
        print(f'2^{a-1} < K <= 2^{b}', json.dumps(result, sort_keys=True), flush=True)
        if part:
            return
        match(result['first'], prev+1, 'interval join')
        prev = result['last']
        for k in ('blocks', 'intervals', 'sum_C'):
            summary[k] += result[k]
        w, r = summary['worst'], result['worst']
        if r[2]**8*w[0]**3 > w[2]**8*r[0]**3:
            summary['worst'] = r
    need(not part and prev == 2**92, 'coverage')
    summary['last'] = prev
    match(summary, read('finite/result.json'), 'whole cover')
    print('Grid and finite cover', json.dumps(summary, sort_keys=True))


def tail():
    match(ranges(), read('tail/ranges-result.json'), 'primary dimension intervals')
    result = estimates()
    match(result, read('tail/result.json'), 'large K')
    print('Rational estimates, upper coefficient', result['coefficient_upper'])


def examples():
    expected = [json.loads(line) for line in (ROOT/'tail/examples.jsonl').read_bytes().splitlines()]
    match([r['K'] for r in expected], [2**92+1, 10**30], 'large examples')
    for row in expected:
        match(large_count(row['K']), row, 'direct large count')
        print('Large count', row['K'], row['C'])


def small():
    out = io.StringIO(newline='')
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(('K', 'b_evand', 'N_evand', 'N', 'gain', 'side'))
    record = packings(writer=writer)
    match(json.loads(json.dumps(record)), read('small/result.json'), 'small examples')
    match(out.getvalue(), (ROOT/'small/comparison.csv').read_text(encoding='ascii'), 'comparison')
    print('Geometry and default rule', json.dumps(record, sort_keys=True))


def powers():
    raw = execute('small/powers.py')
    match(raw, (ROOT/'small/power-results.jsonl').read_bytes(), 'two larger comparisons')
    print(raw.decode('ascii').rstrip())


def hulls(case):
    with gzip.open(ROOT/f'finite/{case}.jsonl.gz', 'rb') as data:
        actual = coordinate_check(data, case)
    match(actual, read('finite/hull-results.json')[case], f'coordinate proof {case}')
    print('Coordinate proof', case, [(b['K'], b['C']) for b in actual['boxes']])


def tables():
    raw = execute('finite/comparisons.py')
    match(raw, (ROOT/'finite/comparisons.csv').read_bytes(), 'formula comparisons')
    print('Six comparisons with the formula match.')


def tests():
    match(json.loads(execute('finite/geometry.py')), read('finite/geometry-result.json'),
          'transfer geometry')
    print('Both endpoints of six geometric tests verified. Four incorrect shifts rejected.')
    print(execute('finite/test.py').decode('ascii').strip())
    print(execute('finite/test_hulls.py').decode('ascii').strip())
    print(execute('small/test.py').decode('ascii').strip())
    print(execute('small/generate.py', '--check').decode('ascii').strip())


def main():
    work = dict(files=files, finite=finite, tail=tail, examples=examples,
                small=small, powers=powers, tables=tables, first=lambda: hulls('first'),
                tight=lambda: hulls('tight'), point=lambda: hulls('point'), tests=tests)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=['all', *work], default='all')
    parser.add_argument('--chunk', choices=(1, 2, 3), type=int, help='one part of the finite check')
    args = parser.parse_args()
    if args.chunk and args.part != 'finite':
        parser.error('--chunk requires --part finite')
    if sys.version_info < (3, 10):
        parser.error('Python 3.10 or later is required')
    for name, step in work.items():
        if args.part in ('all', name):
            print('Checking', name, flush=True)
            if name == 'finite':
                step(args.chunk)
            else:
                step()
    print('PASS', args.part + (f' chunk {args.chunk}' if args.chunk else ''))


if __name__ == '__main__':
    main()
