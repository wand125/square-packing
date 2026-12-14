# Packing unit squares just below an integer side length

[Read the paper](PAPER.md) · [PDF](https://wand125.github.io/square-packing/papers/square-deficiency/PAPER.pdf) · [Bilingual edition](https://wand125.github.io/square-packing/paper-square-deficiency.html) · [Download the certificates and code](https://github.com/wand125/square-packing/releases/download/square-deficiency-v1/square-deficiency-v1.tar.gz)

How many of the $K^2$ unit squares in a grid can still fit if both sides of the box shrink? For every integer $K\ge2$ the construction gives $N=K^2-C$ squares in side length **strictly below $K$**, with $0<C<25K^{3/8}$. The main step is to put two blocks of tilted columns of different heights at each end of a band. A change of coordinates turns the space between them into three smaller filling problems.

Write $s(N)$ for the least side length for $N$ unit squares and $c^*(K)$ for the largest $j$ with $s(K^2-j)=K$. Since an admissible deficit $C$ gives $c^*(K)\le C-1$, the two conclusions are

$$
 \begin{aligned}
 c^*(K)&\le\lceil25K^{3/8}\rceil-2 &&(K\ge2),\\
 c^*(K)&\le64\left(\frac{\sqrt{2}}6\right)^{3/4}K^{3/8}+O(K^{7/20})
 &&(K\to\infty).
 \end{aligned}
$$

The second leading coefficient is approximately 21.649745. Only the first statement supplies the displayed bound for each finite input. The exponent in the upper bound is due to [Sungjoon Ryu](https://github.com/squarepacker/k2-minus-c-upper/blob/v1.1/paper/paper.tex). See the paper for the relation to earlier work.

**Status.** AI-assisted working draft 1, 14 December 2026, wand125. The proofs have not undergone peer review or formal verification. The code checks the finite data, specified inequalities and individual packings. The geometric lemmas, the uniform argument in Sections 6–9 and the asymptotic proof in Section 10 must also be read.

## Reproduce a count

Only Python 3.10 or later and its standard library are needed. All commands below run from the directory containing this file. These queries work with the source files alone.

```sh
python3 -IS construct.py 400
python3 -IS construct.py 13354663937 --theorem --details
python3 -IS construct.py 100000000000
python3 -IS construct.py 10000000000000000
python3 -IS construct.py 1000000000000000000000000000000 --count
```

* `C` is an actual deficit and `N` is the count. The side is an integer or an exact fraction. For a band packing `shorten` gives the number of rows removed from each of the two regular strips. With `--details` the original cuts refer to `hi`, even when the requested threshold is lower.
* `--theorem` follows Theorem 1 alone. By default the program also tries the listed profiles at the requested threshold, and uses the separate rectangle construction when available and better. This does not optimize over all packings.
* Above $2^{92}$ the default computes `C_max` and `N_min` from the uniform bound (25) using integer roots. Add `--count` to walk the chains and compute the exact `C` and `N`. The number of trial cuts grows as $O(K^{1/8})$.
* For $K\ge7$ the comparison `C_D` comes from [Evan Daniel's published formulas](https://evand.github.io/square-packing/k2c/). The signed gain in squares is `C_D - C`. A negative value means that the selected construction guarantees fewer squares than the reference at this input.

## Verify the supplement

The [release archive](https://github.com/wand125/square-packing/releases/download/square-deficiency-v1/square-deficiency-v1.tar.gz) is self-contained. Check its SHA-256 against the release checksum or [the repository manifest](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/ASSET.json). Extract it in a fresh directory.

```sh
tar -xzf square-deficiency-v1.tar.gz
cd square-deficiency
python3 -IS verify.py
```

A successful full run ends in `PASS all`. It verifies six decoded data streams using [data.json](data.json), recomputes every interval, checks the rational estimates, reproduces the comparisons, verifies the coordinates and runs negative tests. The archive also includes `SHA256SUMS` for the individual files. No network connection, solver or graphics library is needed for verification.

**Starting from a Git checkout.** The six data files are release assets. To use the source alone, run `python3 -IS rebuild.py` before `python3 -IS verify.py`. The rebuild makes the interval cover from the fixed rules and the packings from the specified parameters. It compares the uncompressed SHA-256 values before installing the files. It refuses to replace different data. Temporary interval chunks are stored in `finite/.rebuild/`. Different gzip versions can give different compressed bytes.

## What to check

Run an individual part with `python3 -IS verify.py --part NAME`.

| Name | Input or argument | Expected result |
|---|---|---|
| `files` | [Hashes and chunk boundaries](data.json) | Six matching decoded streams |
| `finite` | [Integer interval cover](finite/README.md) | 31 grids, 2,778 intervals, 4,039,288 accepted intermediate blocks |
| `tail` | [Rational bounds](tail/README.md) and [scaled dimensions](tail/RANGES.md) | Coefficient at most 24.96139146 for $K>2^{92}$ |
| `examples` | [Two large counts](tail/examples.jsonl) | $C=587\,728\,482\,328$ at $2^{92}+1$ and $4\,256\,998\,918\,972$ at $10^{30}$ |
| `first` | [Coordinates](finite/COORDINATES.md) for the first interval with two blocks | Both endpoints have $C=132\,606$ |
| `tight` | Coordinates for the interval with the largest $C/l^{3/8}$ | Both endpoints have $C=156\,694$ |
| `point` | Coordinates for $K=10^{11}$ | $C=332\,224$ |
| `small` | [All 986 cases](small/README.md), $15\le K\le1\,000$ | Gains of 2 to 5 squares over the default rule |
| `powers` | [Two larger examples](small/power-results.jsonl) | Gains of 306 and 2,074 over the default rule |
| `tables` | [Six formula comparisons](finite/comparisons.csv) | Reproduces the second table in Section 11 |
| `tests` | Geometry, invalid inputs, arithmetic and regeneration | Rejection tests pass and all 988 flat records match |

The finite pass can be split at $2^{78}$ and $2^{87}$ using `--part finite --chunk 1`, then `2` and `3`. The [C++17 verifier](finite/check.cpp) with GMP checks the same interval cover using a different calculation of the total. The [coordinate verifier](finite/hulls.py) can check each of the three large coordinate files on its own. For example, `python3 -IS finite/hulls.py --case point` needs only the script and `finite/point.jsonl.gz`.

## Comparisons at fixed thresholds

The two baselines have different meanings. Daniel's [junction rule](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction.py) uses a fixed default angle for each width and chooses the best width. His published table runs through $K=400$. Larger values of this reference are our own evaluations of the same rule. The other reference uses the two published formula guarantees. Neither represents the best known packing at every integer threshold.

| $K$ | Baseline | Baseline deficit | Constructed deficit | Additional squares |
|---:|---|---:|---:|---:|
| 400 | Published table | 112 | 108 | 4 |
| 1,000 | Default rule | 178 | 173 | 5 |
| 100,000 | Default rule | 1,788 | 1,482 | 306 |
| 1,000,000 | Default rule | 5,656 | 3,582 | 2,074 |
| 1,000,000 | Formula | 5,436 | 3,582 | 1,854 |
| $10^{11}$ | Formula | 480,527 | 332,224 | 148,303 |
| $10^{16}$ | Formula | 47,531,357 | 24,312,320 | 23,219,037 |

The 386 comparisons against the published table sum to 1,576 additional squares across different boxes. The total through 1,000 is 4,234. [All individual counts](small/comparison.csv) include exact sides. The upstream table is accompanied by [Evan Daniel's MIT notice](small/UPSTREAM-LICENSE.txt).

## Contents of the archive

`PAPER.md` is the English text with relative links. `PAPER.pdf` is the typeset edition. The LaTeX source and two vector figures are in `print/`. To typeset the paper, run `pdflatex PAPER.tex` twice in that directory with a TeX distribution including the New TX fonts. The package checks do not require TeX. The SVG versions used in the Markdown paper are in [figures](figures/).
