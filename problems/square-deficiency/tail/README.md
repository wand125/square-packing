# Rational bounds for the infinite range

Let $K>2^{92}$ be an integer. [Sections 6–9](../PAPER.md) give a construction with $C<24.962K^{3/8}$. [check.py](check.py) checks the numerical inequalities used in that argument. [ranges.py](ranges.py) encloses the rescaled dimensions in Sections 8–9. Both use exact fractions from Python's standard library. Run in `tail/`.

```sh
python3 -IS ranges.py
python3 -IS check.py
python3 -IS check.py > replay.json
cmp result.json replay.json
```

[The rescaling formulas](RANGES.md) document the cancellations and the full ranges of the variables. The geometry, bounds on the cuts, induction and passage from the scaled variables to constants are on paper. The programs evaluate the intervals and the remaining rational constants, checking strict inequalities before printing rounded values. These verifications are conditional on the derivations in the paper. The asymptotic expansion in Section 10 is a separate analytic argument.

## Correspondence with the paper

| Code | Role |
|---|---|
| `ROWS` | The five input rows of Section 7, in the same order |
| `Wall` | Bounds on height, slope, trial cut, reciprocal slope and end costs in (16)–(20) |
| `gap, lo, hi` | $G_*,\nu_-,\nu_+$ |
| `slow, fast, S, V` | $r_-,r_+,S_*,V_*$ |
| `loss, envelope` | The convex upper bound in (20) and its two-endpoint maximum |
| `dimensions` | Scale, width, primary loss, bounds for the gap and its contact block in Sections 8–9 |
| `check` | Sums the costs in Section 9 and evaluates (25) at both endpoints |

The only quadrature uses four equal subintervals and the trapezoidal upper bound for a convex function. The costs per band end are measured in units of $h^3$ after reserving $K/b+2b/h^2$. The sum used in (25) is 6.94. In [result.json](result.json) the displayed coefficient is rounded **up** to 24.96139146. The field `step_lower_trillionths` gives a lower bound on $\nu$ in units of $10^{-12}$, rounded down.

## Constructing a particular packing

```sh
python3 -IS construct.py 4951760157141521099596496897
python3 -IS construct.py 4951760157141521099596496897 --count
python3 -IS construct.py 1000000000000000000000000000000 --count
```

The first command computes $n$, $h$, $b$, the rational container side, and the count guaranteed by (25). Here `C_max` is the largest integer strictly smaller than $24.962K^{3/8}$, so `N_min` is guaranteed even without walking through the blocks. With `--count` the program constructs both ends by exact contact and walks the chains, giving the actual deficit `C` and count `N` as well as the counts in each subregion. For very large $K$ the number of steps grows. The bounds require only integer roots.

| $K$ | `C_max` | Actual $C$ |
|---|---:|---:|
| $2^{92}+1$ | 606,476,851,843 | 587,728,482,328 |
| $10^{30}$ | 4,438,941,063,339 | 4,256,998,918,972 |

[examples.jsonl](examples.jsonl) contains the two complete outputs. These counts are implementation checks. The proof for every larger input uses the argument of Sections 6–9.
