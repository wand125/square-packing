"""Negative tests for integer rectangle certificates."""
from copy import deepcopy
import json
from check import verify, read_records, HERE, require


def rejected(case):
    try:
        verify(case, case['K'])
    except ValueError:
        return 1
    raise ValueError('verifier accepted a corrupted witness')


def test():
    # Two runs whose hulls overlap but whose members touch only at edges.
    doc = dict(K=5, S=42, Q=10, N=4,
               runs=[[0, 0, 10, 0, 1, 1, 2, 20, 0],
                     [10, 0, 10, 0, 1, 1, 2, 20, 0]])
    require(verify(doc, 5) == 4, 'subdivision and edge contact')
    doc['runs'][1][0] -= 1
    n = rejected(doc)
    samples = read_records(HERE/'packings.jsonl.gz')
    for k in (15, 113, 400, 401, 1000):
        d = json.loads(samples[k-15])
        verify(d, k)
        bad = deepcopy(d)
        bad['S'] = k*bad['Q']
        n += rejected(bad)
        bad = deepcopy(d)
        bad['N'] += 1
        n += rejected(bad)
        for i, x in [(0, -1), (3, 1), (4, 0), (5, True)]:
            bad = deepcopy(d)
            bad['runs'][0][i] = x
            n += rejected(bad)
        bad = deepcopy(d)
        run = next(r for r in bad['runs'] if r[6] > 1)
        run[7] = run[8] = 0
        n += rejected(bad)
        bad = deepcopy(d)
        bad['runs'].append([0, 0, bad['Q'], 0, 1, 1, 1, 0, 0])
        bad['N'] += 1
        n += rejected(bad)
    print(n, 'corrupted witnesses rejected')


if __name__ == '__main__':
    test()
