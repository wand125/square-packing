# Interval certificates for the deficiency bound

For every integer $K$ from 2 through $2^{92}$ the verifier proves the numerical conditions in [Sections 2–5](../PAPER.md). The geometric argument turns them into a packing of $K^2-C$ unit squares in side length strictly below $K$, with $C^8<25^8K^3$. The upper endpoint is exactly 4,951,760,157,141,521,099,596,496,896.

## Replay

Run in `finite/` after unpacking the [computational supplement](../README.md). Only the file `intervals.csv` and one checker are needed to check the interval proof.

```sh
python3 -IS check.py
```

The second implementation requires C++17 and GMP with its C++ bindings. For example, with a compiler and `libgmp-dev` installed on Ubuntu, run

```sh
c++ -O3 -std=c++17 check.cpp -lgmpxx -lgmp -o check-cover
./check-cover < intervals.csv
```

The two implementations independently compute the floor sums and contact tests. The Python verifier sums the deficits of the four ends. The C++ verifier builds the total from the central grid, both strips and their ends and subtracts it from $K^2$. Both rely on the same geometric arguments.

| Check | Expected output |
|---|---:|
| First covered integer after the small grids | 33 |
| Last covered integer | $2^{92}$ |
| Consecutive nonempty intervals | 2,778 |
| Accepted intermediate blocks, one end per band | 4,039,288 |
| Sum of the 2,778 endpoint deficits | 36,893,768,240,716 |
| Left endpoint of the largest $C/l^{3/8}$ | 13,354,663,937 |

The full Python summary is in [result.json](result.json). The C++ output gives `worst_lo` instead of the full interval. A failed inequality or a disagreement in any individual count must fail the replay. Checking only the totals is insufficient. The ranges `--from-bit 6 --to-bit 78`, `--from-bit 79 --to-bit 87` and `--from-bit 88 --to-bit 92` partition the full arithmetic replay. Each invocation also checks continuity of the complete file. For C++ supply the two numbers as positional arguments.

## Interval file

The file `intervals.csv` is an ASCII CSV with one header and 33 signed integer columns. Avoid importing it with software that rounds large integers. All quantities in one row refer to the right endpoint `hi` unless stated otherwise.

| Fields | Interpretation |
|---|---|
| `lo,hi,C,profile` | Inclusive integer interval, deficit, choice of end type and rounding |
| `h,b` | Scale and number of squares per band row |
| `v,A,alpha,B,beta,gap,phi,cap,omega` | Nine parameters in units of $10^{-4}$ |
| `m,I,J,left,right,bottom,top,bridge,steps` | Nine output fields, first with suffix `_V` for the vertical band, then `_H` for the horizontal one |

For a split end, $t=1/v$, $D_l=Ah^3$, $D_r=Bh^3$, $F=\mathtt{gap}\,h^3$, $G=\mathtt{cap}\,h^2$. The two outer trapezoids use starting half-angle tangents $\alpha/h,\beta/h$, the bottom and top use $\omega/h$ and the middle uses $\phi/h$. The five counts in the row refer to these five trapezoids. `steps` counts accepted transitions in (10). Plain columns are allowed in the three trapezoids inside the gap. No reserve is used inside any of these five trapezoids. The primary block counts $mI,(m+1)J$ are separate.

- Profile $-2$ uses $m=2$ and places plain columns across the entire end. Its count is in `left`. The remaining output fields are zero.
- Profile $-1$ uses the single-block choice of Section 5. `I` gives the tilted-column limit $P$ of (11), `left` counts the initial rows and `right` counts **all** of (11) and the additional top rows. There is no separate $mI$ term.
- Profiles 0 through 13 use the zero-slack first cut and shifted height rounding of Section 5. Profile 14 uses the initial reserve and nearest-integer rounding. The verifier uses the actual parameters in each row and does not import the generator's profiles.

For each band the central rows number $R=S-2m$. To transfer a record to $K$ remove `hi` minus $K$ rows, shorten both grid dimensions by the same amount and keep the original end coordinates, including the original $\chi$ in the left isometry. Place the opposite end by a half-turn in the **shorter** rectangle. The inequalities require `lo` greater than $b$, enough central rows and $0<C<2\,\mathtt{lo}-1$. The strict coefficient is tested by integer exponentiation at `lo`.

## Constructing the file without a packing database

```sh
python3 -BS generate.py 13354663937
python3 -BS generate.py > regenerated.csv
cmp intervals.csv regenerated.csv
python3 -BS comparisons.py > points.csv
cmp comparisons.csv points.csv
```

[The fixed rules](rules.py) together with [the generator](generate.py) suffice. For $2^{a-1}<K\le2^a$, start with the interval of width $2^{a-q}$ containing $K$ whose upper endpoint is a multiple of that width.

| $a$ | 6–15 | 16–27 | 28–30 | 31–32 | 33 | 34–37 | 38 | 39–41 | 42–46 | 47–92 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $q$ | 5 | 4 | 5 | 6 | 8 | 9 | 8 | 7 | 6 | 5 |

At the right endpoint $k$ try `candidates(a)` in order. Use the first profile for which both ends pass and (12) holds at the left endpoint. If no candidate works, bisect the interval and repeat. To obtain a single packing, follow only the half containing $K$.

For split ends, `PROFILES` contains 15 constant tuples. Let $u=10^4$ and let $r,d$ be the first two integers of a tuple. Compute

$$
 v_0=\left\lfloor\sqrt[4]{r^8k/u^4}\right\rfloor,\quad
 v=v_0/u,\quad y=\lfloor\sqrt{v_0u}\rfloor,\quad
 h=\lfloor y/u\rfloor,\qquad b=\left\lfloor\sqrt{\frac{k(y+d)^2}{2u^2}}\right\rfloor.
$$

The remaining eight integers set the margins and slopes. `recipe` scales them from $y/u$ to $h$, including a right-hand adjustment based on $\lfloor u\sqrt{1-b/(v^3+3v)}\rfloor$. All rounding is specified by integer operations. The optional [pointwise comparisons](comparisons.csv) use $K$ itself and select the smallest deficit among valid profiles. The reference calculation compares a quadratic in $K^{1/5}$ by clearing a single square root after taking fifth powers.

## Direct checks at five large inputs

The [nested coordinate certificates](COORDINATES.md) verify both endpoints of the first split interval, both endpoints of the interval nearest to the bound, and the pointwise result at $10^{11}$. These use a separate verifier that reads neither the interval file nor any construction code.

## Tests

```sh
python3 -BS test.py --cpp ./check-cover
python3 -IS geometry.py
```

Omit `--cpp ./check-cover` to run the Python tests alone. [test.py](test.py) compares 2,000 floor sums with direct sums, checks boundaries and the two published formulas, regenerates selected records, and requires rejection of 126 altered records and eight damaged files.

[geometry.py](geometry.py) constructs rectangles and runs the [integer geometry checker](../small/check.py) on both endpoints of six intervals. Two are actual grid and single-block records. Four are reduced split cases designed to test the two rounding modes, the five fills and the reversed orientation in the gap. The reduced cases **do not** contribute to (12). Their purpose is to make an explicit geometric check practical. Replacing the fixed $\chi$ in the left isometry by the increased value after transfer must lead to a detected overlap in all four reduced cases. [Expected results](geometry-result.json) include the 12 individual counts.
