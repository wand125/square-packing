# Five large packings checked directly in coordinates

These certificates verify individual packings by exact geometry. To check one, the only files needed are [hulls.py](hulls.py) and the corresponding compressed file from the [release](../README.md). The checker takes its input from coordinates and integer multiplicities. It does not import the construction, evaluate a floor sum or read the interval table.

| Case | Integer thresholds $K$ | Deficit $C$ per box | Stored runs | Runs per expanded box |
|---|---|---:|---:|---:|
| `first` | 8,589,934,593 and 8,623,489,024 | 132,606 | 159,791 | 319,573 |
| `tight` | 13,354,663,937 and 13,388,218,368 | 156,694 | 204,302 | 408,595 |
| `point` | 100,000,000,000 | 332,224 | 547,582 | 1,095,161 |

The first two cases test transfer at both ends of an interval. The first is the earliest split interval and the second has the largest $C/l^{3/8}$ in the finite cover. The last case certifies $10^{22}-332\,224$ squares, an increase of 148,303 relative to Daniel's published formula. It uses the profile evaluated at $10^{11}$ itself. The general bound needs the proof in the [paper](../PAPER.md) even if all five examples pass.

## Replay

Use Python 3.10 or later in this directory. No optional packages are required.

```sh
python3 -IS hulls.py --case first
python3 -IS hulls.py --case tight
python3 -IS hulls.py --case point
python3 -BS test_hulls.py
```

[Expected results](hull-results.json) give the exact fractions for the sides. To rebuild any input file, use [export.py](export.py), for instance

```sh
python3 -BS export.py --case tight > result.jsonl
python3 -IS hulls.py --case tight result.jsonl
```

The exporter needs `intervals.csv` for `first` and `tight`. The `point` example can be generated without any of the six data files. The [rebuild command](../rebuild.py) writes the compressed versions. The largest file occupies about 155 MB uncompressed.

## Format

Each file consists of JSON arrays, one per line. All numbers are integers. A node has the zero-based index of its line. Every reference must point to an earlier node. The final one or two lines describe boxes.

* `["runs",q,rows]` is a leaf. Each row uses the [rectangle format](../small/README.md#reading-a-certificate) with local denominator $q$. The leaf can have many rectangles, all in one local coordinate system.
* `["join",children]` is a union of isometric copies of earlier nodes. For each child `[i,x,y,a,b,c,d,q]` map point $(X,Y)$ of node $i$ to
  $((x+aX+cY)/q,(y+bX+dY)/q)$. Every copy contributes its own count, even if two copies use the same node. A half-turn allows opposite ends to share one set of coordinates.
* `["box",i,K,N,S,Q]` asserts that node $i$ contains exactly $N$ squares, lies in $[0,S/Q]^2$, and $K-1<S/Q<K$. The checker also compares the two integers $K$ and $K^2-N$ with the stated claim.

For example, the leaf `["runs",1,[[0,0,1,0,2,1,3,0,1]]]` contains three rows of two squares. The join `["join",[[0,0,0,1,0,0,1,1],[0,4,0,-1,0,0,1,1]]]` adds a reflected copy. Their shared edge has zero area. The two nodes together describe a $4$ by $3$ rectangle.

## Why acceptance certifies a packing

**Leaves.** Check the unit basis, positive multiplicities and the step that separates consecutive translates. Each translate is a solid rectangle tiled by squares. The convex hull of a translated family equals the hull of the first and last rectangles, since every intermediate point is a convex combination of their corresponding points. Thus eight corners suffice for all projections.

In these leaves, axis-parallel families have disjoint projected interiors in $y$, or in $x$ if there are no inclined families. All inclined families share a first edge $(a,b)/q$ and have disjoint projected interiors on that edge. To test the pairs of different types, sort the horizontal families from bottom to top. For each inclined family, discard horizontal families ending at or below its lowest point. All remaining families must have minimum projection on $(a,b)$ at least the maximum of the inclined family. A table of suffix minima tests them all at once. This is a sufficient separation test for this certificate format. Some other valid layouts would require additional directions.

**Joins.** Check that $q>0$, $a^2+b^2=c^2+d^2=q^2$ and $ac+bd=0$ for each child. These are isometries. Compute the convex hull of every child after mapping. For each pair, either the horizontal projections have disjoint interiors or one directed hull edge separates the other polygon. The convex hull of all child vertices contains their union. At the root, testing the hull vertices against the four sides establishes containment.

All determinant and projection signs are integer signs. A point is stored as $(x,y,d)$ with $d>0$, so the sign of a determinant is unchanged by clearing denominators. Touching edges and corners are allowed. The verification uses no tolerance.
