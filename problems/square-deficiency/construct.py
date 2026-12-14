#!/usr/bin/env python3
"""Return a construction at one integer side threshold. No archived data required."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT/'finite')]
from check import END, HEADER, check_row, need, row, trig
from comparisons import deficit
from generate import find
from rules import candidates, recipe
from small.generate import POWERS, records
from tail.construct import params, count


def prescribed(k, point=False):
    record = find(k)
    if k <= 32:
        return dict(method='grid', **record)
    if point:
        # A valid interval is always available as a fallback.
        for profile in candidates((k-1).bit_length()):
            try:
                trial = row(k, k, profile, recipe(k, profile))
            except ValueError:
                continue
            if trial[2] < record['C']:
                check_row(trial)
                record = dict(zip(HEADER, trial))
    check_row(tuple(record[h] for h in HEADER))
    b = record['b']
    gamma, sigma = trig(Fraction(b*b+1, b**3))
    side = k-b+b*gamma+sigma
    need(record['lo'] <= k <= record['hi'] and k-1 < side < k, 'side or interval')
    return dict(K=k, method='bands', N=k*k-record['C'], C=record['C'],
                side=str(side), shorten=record['hi']-k, parameters=record)


def choose(k, theorem=False, walk=False):
    need(k >= 2, 'K must be at least 2')
    if k > END:
        return dict(method='contact', **(count(k) if walk else params(k)))
    ans = prescribed(k, point=not theorem)
    if not theorem and (15 <= k <= 1000 or k in POWERS):
        doc = next(records('powers' if k in POWERS else 'packings', k))
        if doc['N'] > ans['N']:
            ans = dict(K=k, method='rectangles', N=doc['N'], C=k*k-doc['N'],
                       side=str(Fraction(doc['S'], doc['Q'])))
    return ans


def report(k, theorem=False, walk=False, details=False):
    result = choose(k, theorem, walk)
    if not details:
        for key in ('parameters', 'vertical', 'horizontal'):
            result.pop(key, None)
    c = result['C'] if 'C' in result else result['C_max']
    need(0 < c < k*k and c**8 < 25**8*k**3, 'deficiency')
    if k >= 7:
        result['C_D'] = deficit(k)
        key = 'gain_over_formula' if 'C' in result else 'gain_at_least'
        result[key] = result['C_D']-c
    return result


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('K', type=int)
    ap.add_argument('--theorem', action='store_true', help='use the unmodified Theorem 1 recipe')
    ap.add_argument('--count', action='store_true', help='compute the exact count also above 2^92')
    ap.add_argument('--details', action='store_true', help='include band parameters and counts')
    opt = ap.parse_args()
    if opt.K < 2:
        ap.error('K must be at least 2')
    print(json.dumps(report(opt.K, opt.theorem, opt.count, opt.details), indent=2))
