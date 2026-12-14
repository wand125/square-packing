"""Reproduce the finite witness file, or construct a certificate for one K."""
import argparse
import csv
import json
import sys
from check import HEADER, row, need
from rules import candidates, cells, bits, recipe, END


def witness(lo, hi, a):
    for i in candidates(a):
        try:
            r = row(lo, hi, i, recipe(hi, i))
        except ValueError:
            continue
        if r[2]**8 < 25**8*lo**3:
            return r
    return None


def cover(lo, hi, a):
    ans = witness(lo, hi, a)
    if ans is not None:
        yield ans
        return
    need(lo < hi, 'exhausted integer range')
    m = (lo+hi)//2
    yield from cover(lo, m, a)
    yield from cover(m+1, hi, a)


def find(k):
    need(2 <= k <= END, 'finite K')
    if k <= 32:
        return dict(K=k, C=2*k-1, N=(k-1)**2, side=k-1)
    a = (k-1).bit_length()
    step = 1 << (a-bits(a))
    while step:
        j = (k-1)//step
        r = witness(j*step+1, (j+1)*step, a)
        if r is not None:
            ans = dict(zip(HEADER, r))
            ans.update(K=k, N=k*k-ans['C'])
            return ans
        step //= 2
    raise ValueError('no witness')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('K', type=int, nargs='?')
    p.add_argument('--from-bit', type=int, default=6)
    p.add_argument('--to-bit', type=int, default=92)
    args = p.parse_args()
    if args.K is not None:
        print(json.dumps(find(args.K), sort_keys=True))
    else:
        need(6 <= args.from_bit <= args.to_bit <= 92, 'bit range')
        writer = csv.writer(sys.stdout, lineterminator='\n')
        if args.from_bit == 6:
            writer.writerow(HEADER)
        for a in range(args.from_bit, args.to_bit+1):
            for l, k in cells(a):
                writer.writerows(cover(l, k, a))
