# Rescaling the band-end inequalities

[ranges.py](ranges.py) checks the primary dimensions in [Sections 8 and 9](../PAPER.md) using rational intervals. Here $t=1/h$ denotes the reciprocal scale. The strip half-angle tangent is denoted by $p$. The input ranges are

$$
 0\le t\le1/1764,\qquad 4.18\le\beta=b/h^5\le5.11,\qquad
 1.9\le U=S h^2/b^2\le2 .
$$

The upper bound for $U$ follows from the ceiling defining $b$. The lower bound uses $S\ge K-b$ and $K>2(b-1)^2/h^2$, giving $U>2(1-1/b)^2-h^2/b$. The [other checker](check.py) verifies the range of $\beta$ from the rounding of $n$ and $b$.

To include the limit $t=0$, cancel common powers before using interval arithmetic. Use a fresh value in $[0,1]$ for each rounding remainder. Reusing the same interval variable in code makes no assumption of equality between its occurrences. The program adds endpoints for sums, takes the smallest and largest of four endpoint products for multiplication and requires every denominator interval to avoid zero. All reported intervals in [ranges-result.json](ranges-result.json) are rounded outwards after the exact checks.

## The strip and the primary blocks

Let $j=t^5/\beta=1/b$ and $p=j(1+j^2)$. Define the scaled strip quantities

$$
 \sigma_0=\frac{2(1+j^2)}{1+p^2},\qquad
 Z_0=\frac{2(1+j^2)}{1-p^2},\qquad
 d_g=\frac{2(1+j^2)^2}{1-p^2}.
$$

Then $\sigma=j\sigma_0$, $z=j Z_0$, $1/\gamma-1=j^2d_g$ and $b-W=j^3\sigma_0$. The scaled differences `ds`, `dz` and `dd` are $(2-\sigma_0)/j^4$, $(Z_0-2)/j^2$ and $(d_g-2)/j^2$, with the powers cancelled. For $\ell$ equal to $S$ or $S-j^3\sigma_0$, (5) gives

$$
 \frac{D_0-1}{t^2}
  =\frac12\left(Ud_g+\frac{S-\ell}{t^2}
                -\frac{t^{18}}{\beta^4}\frac{2-\sigma_0}{j^4}
                +\frac{t^8}{\beta^2}\sigma_0 Z_0\right)=d_0 .
$$

In (6) write $q=Qt^4$, $u=Qt^2$, $T=\theta t^2$, $z=Zt^5$ and $A=.625$. Here $Q=2/(1+t^4)$ and $Z=Z_0/\beta$. The denominator of the ceiling in (6) is $t^4(Q+t^6D)$ with $D=d_g/\beta^2+tZQ\theta$. Set $M=mt^4$, $B=d_0+Q-t^3Za-ZA$. For a remainder $r\in[0,1]$,

$$
 \frac{M-1/2}{t^2}
 =\frac{Qt^2/2+B-t^4D/2}{Q+t^6D}+rt^2,\qquad
 \frac{m-\chi-1}{t^2}=d_0-\frac{Mt^4d_g}{\beta^2} .
$$

These are `height_error` and `offset` in the result. In particular the program avoids subtracting two independently rounded intervals for $m$ and $\chi$, which would lose the small difference. The two primary contact errors are at most $t^4(Q+t^6D)$ and $t^4(Q+t^6D+2Zt)$, respectively.

## The gap and the cut errors

Set $k_0=\kappa/t^3=Q^2d/Z$, $\tau_0=\theta-tk_0$ and $D_g=Q(\tau_0-1)$. The denominator $a+u\tau$ in (8) is $1+t^4D_g$. The gap slope obeys

$$
 \frac{\zeta/t^3-2\beta}{t^4}=
 \frac{-Q(Q^2+Q+2)+t^3aQ^2Z\theta-2Z_0D_g
        -2t^6\,(Z_0-2)/(j^2\beta^2)}{Z(1+t^4D_g)} .
$$

The identity uses $Q-2=-Qt^4$. The code also bounds the scaled widths and lengths directly in (8). In particular `width_gap` is $\chi_m/h^3$, before or after the displacement in (21). All displacements between 0 and 2 are included.

For the two applications of (13), denote $(m-\chi-1)/t^2$ by $D_\chi$. If $r_1,r_2\in[0,1]$ are the remainders in the floors of $I$ and $J$ in (6), the two signed errors $e_1/t^2$ are

$$
 \begin{aligned}
 -D_\chi+Z(A-2-r_1t^3+Mt^2 k_0)-Qt^2+t^5 ZQ,\\
 -D_\chi+\frac{t^8}{\beta^2}\frac{Z_0-2}{j^2}
     -Z\left((b-W+r_2)t^3+A+(M+t^4)t\tau_0\right).
 \end{aligned}
$$

Their absolute values are below 2.658 and 2.300 respectively. The paper uses 22 and 20.625 in (24), which suffice for the combined estimate. This certificate checks the indicated arithmetic implications on whole intervals. The coordinate interpretation, cancellations and inductive argument remain part of the written proof.
