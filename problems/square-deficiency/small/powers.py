"""Two larger, explicit certificates in the same tiled-rectangle format."""
from check import HERE, verify, require, read_records, reference
from fractions import Fraction
import json


def main():
    rows = read_records(HERE/'powers.jsonl.gz')
    require(len(rows) == 2, 'coverage')
    for k, line in zip((10**5, 10**6), rows):
        d = json.loads(line)
        n = verify(d, k)
        e, b = reference(k)
        require((k*k-n, n-e) == {10**5:(1482,306),10**6:(3582,2074)}[k], 'gain')
        print(json.dumps(dict(K=k, N=n, runs=len(d['runs']), side=str(Fraction(d['S'],d['Q'])),
                              N_evand=e, b=b, gain=n-e)))


if __name__ == '__main__':
    main()
