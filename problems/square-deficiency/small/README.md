# Exact packings for all 986 integers from 15 to 1,000

For each integer $K$ we exhibit a packing of $N$ unit squares in a square of side strictly less than $K$. Our reference is the maximum count $N_E$ returned by Evan Daniel's `junction.py` with its default angle. The gain $\Delta N=N-N_E$ is positive throughout. The comparison is with this particular construction. It does not claim to improve every published packing at the same $N$.

| $K$ | Reference | Cases | Total gain | Mean gain |
|---|---|---:|---:|---:|
| 15 to 400 | Daniel's published table | 386 | 1,576 | 4.083 |
| 401 to 1,000 | The same rule evaluated here | 600 | 2,658 | 4.430 |
| 15 to 1,000 | Both ranges | 986 | 4,234 | 4.294 |

The gain is 2 squares in 4 cases, 3 in 114, 4 in 456, and 5 in 412. Totals add differences across distinct boxes. At $K=400$, the default fits 159,888 squares and the supplied packing fits 159,892.

## Replay

Run these commands in this directory using Python 3.10 or newer. All dependencies are in the standard library.

```sh
python3 -IS check.py
python3 -IS check.py --first 400 --last 400 --csv
python3 -IS check.py --csv > reproduced.csv
cmp comparison.csv reproduced.csv
python3 -S test.py
```

The first command checks **all** 35,090 rectangle families, representing 333,718,953 squares in total. It also recomputes both the count and the smallest maximizing strip width in [the published range](junction-table-15-400.txt). The output should match [result.json](result.json). The last command tests legal edge contacts, a case requiring subdivision and deliberately corrupted certificates.

## Two larger cases

The two certificates in `powers.jsonl.gz` use the same geometry format. The two ends of a strip share one angle but have different column heights and different width allocations. The verifier has no knowledge of their construction.

| $K$ | Default count | New count | Gain | Run count |
|---|---:|---:|---:|---:|
| 100,000 | 9,999,998,212 | 9,999,998,518 | 306 | 723 |
| 1,000,000 | 999,999,994,344 | 999,999,996,418 | 2,074 | 1,663 |

```sh
python3 -S powers.py
```

This verifies both geometries and tests every admissible default width. [Expected output](power-results.jsonl) includes the exact side and the maximizing width in each case. These comparisons extend the default angle rule beyond the published table. At $K=10^6$ the better [published formula](https://evand.github.io/square-packing/k2c/) gives a deficit of 5,436, so the gain over that guarantee is 1,854.

## From parameters to coordinates

[parameters.csv](parameters.csv) gives one choice of parameters for each $K$ from 15 to 1,000. The integer `L_ticks` is the side multiplied by $10^{15}$. Each strip has six fields, suffixed `V` and `H` for vertical and horizontal. Read `A`, `I` and `J` as colon-separated lists of integers, with `-` for the empty list.

| Field | Role |
|---|---|
| `b` | Width of a full tilted row, in unit squares |
| `p` | The half-angle tangent multiplied by $10^9$ |
| `r` | Number of tilted rows |
| `A` | Widths of horizontal rows at the starting end |
| `I` | Squares omitted at the start of successive rows, from the bottom |
| `J` | Squares omitted at the far end of successive rows, from the top |

For $t=p/10^9$, put $c=(1-t^2)/(1+t^2)$ and $s=2t/(1+t^2)$. In strip coordinates adjacent rows have vertical separation $1/c$ and the strip has width $bc+s$. The offset in `Strip` makes the rows clear both the bottom and the starting steps. The second strip is turned clockwise. The function `corner` fills the horizontal intervals left between the two tilted ends. It uses the exposed tips of the last rows of the horizontal strip as lower limits on the starting coordinate.

For $10^5$ and $10^6$, `POWERS` in [generate.py](generate.py) gives the parameters directly. Each quadruple sets the full column height, the width assigned to the steps, the number of rows trimmed from those steps, and the number of shortened columns at the boundary. The corners and counts in the generated file are verified independently.

```sh
python3 -IS generate.py --k 400 > k400.json
python3 -IS generate.py --k 1000000 > million.json
python3 -IS generate.py --check
```

The last command regenerates all 988 records and compares both decoded files byte by byte. The parameters reproduce the selected packings. Searching for better parameters is a separate question.

## Reading a certificate

Decompress `packings.jsonl.gz` with any gzip reader. In that file line $K-14$ contains one JSON object with five keys. The values of `K`, `N`, `S` and `Q` are integers. The container is $[0,S/Q]^2$, where $(K-1)Q<S<KQ$ and $Q>0$. The list `runs` describes its contents. Read the values as arbitrary-precision integers.

A record `[x,y,c,s,w,h,n,dx,dy]` represents $n$ translates of a $w$ by $h$ rectangle tiled by unit squares. Write $e=(c,s)$ and $f=(-s,c)$. Its unit squares are

$$
\frac{(x,y)+j(dx,dy)+(i+[0,1])e+(\ell+[0,1])f}{Q},
\quad 0\le j<n,\quad 0\le i<w,\quad 0\le\ell<h
$$

with integer indices. The central grid is a single rectangle. A row of tilted squares is a thin rectangle, and consecutive rows having the same shape share a record. Shortening one or more rows leaves room for horizontal rows across the corner. A run need not represent a connected region.

## What the verifier proves

It checks $c^2+s^2=Q^2$ and positivity of the three integer sizes. Within a rectangle the orthonormal grid is disjoint in the interior. Within a run the step separates adjacent rectangles by at least one of the two full projected widths, which also separates nonadjacent members. Summing $whn$ gives the claimed count.

For a vector $a$ the extreme projections of the family are the projection of $(x,y)$ plus the minima or maxima of zero and the projections of each of $we$, $hf$, $(n-1)(dx,dy)$. Two coordinate directions suffice to check the box. For different runs a disjoint projected interior suffices. The checker tries the two edge normals of each rectangle and the normals to the two steps. If none separates the runs it bisects the longer run and checks both halves. At singleton runs the remaining test uses the four rectangle edge normals, a complete separating-axis test. Equality is permitted throughout. No floating-point tolerances, original search program or imported layout-specific inequalities enter this geometric test.

## Comparison source

[Daniel's code](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction.py) uses $\tan(\theta/2)=1/b+10^{-12}$ and tests all integers $2\le b\le K-4$. The comparison in [check.py](check.py) evaluates the same corner-fill count after clearing denominators. For each number of reserved rows, merging can start no farther right than a separate fill. Reserving a row past the width of the band adds no squares. It therefore suffices to try the merged starts and at most $\min(5,b-1)$ rows. Ties use the smallest $b$.

[Daniel's original table](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction-table-15-400.txt) is included verbatim with [its MIT notice](UPSTREAM-LICENSE.txt). The published table ends at 400. Rows after 400 of [comparison.csv](comparison.csv) are local computations. The last column is the exact side of the new packing.

The separate [deficiency construction](../PAPER.md) handles the asymptotic question. These fixed cases certify the comparison with the default, independently of any argument about the asymptotic coefficient.
