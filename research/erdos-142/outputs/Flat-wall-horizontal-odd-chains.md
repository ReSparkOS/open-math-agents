# Horizontal obstructions at every odd period

**PROVED ON PAPER.** Keep the old polygons and the two odd sheets of the flat-wall tile at $\varepsilon=10^{-9}$. There is an explicitly specified set of physical points of area greater than **0.0137051** such that inserting **any one** as a zero tag makes every real-valued midpoint height impossible. Every candidate lies over the original open strip and fails its existing zero-tag score. This result makes no ordering assumption about height values. The obstruction needs only old points and the low part of the odd sheet with tag $10$. [Original physical predicates](FlatCornerData.lean)

## An odd chain with a closed height certificate

**PROVED ON PAPER.** Fix $m=2k+1$ with $k\ge2$, and take the physical sites
$$P_j=(x+j/m,y),\qquad 0\le j\le k+1,$$
all inside the unit square. Use the $k$ ordinary neighbor rows centered at $P_1,\ldots,P_k$. At $P_0$ use endpoints $P_k,P_{k+1}$, and at $P_{k+1}$ use endpoints $P_0,P_1$. These last two pairs have horizontal carries $+1$ and $-1$ respectively. Add all $k+2$ inequalities with unit weights. The interior second differences telescope to $H_0-H_1-H_k+H_{k+1}$, which the two endpoint rows cancel exactly. The required squared endpoint distances sum to
$$k\frac4{m^2}+\frac2{m^2}=\frac2m>0.$$
This is a contradiction for every real-valued height. The same certificate works for every odd period; it is also a direct explanation of the earlier four-site certificate at period five.

## Where the partners lie

**PROVED ON PAPER.** Write the proposed physical zero site as $P_0=(1/2-\rho,1/3+u)$. For each odd $m\ge5$ take the open parallelogram
$$\frac1{m+2}<\rho<\frac1m,\qquad
       \rho-\frac18+\frac{\varepsilon}{2}<u<\rho-\frac1{2m}.$$
At this site the deficit abscissa and level are $a=2\rho$, $n=1/4+2(u-\rho)$. In particular $\varepsilon<n<1/4-1/m$, $a<1/2$, and $a+n<7/12$. Its level is below the score cutoff: since $C=7/12-\varepsilon$, $\rho<1/5$, and $1/(4(C-\rho))<1$, we have
$$n<1/4-\rho<\tfrac14(C-2\rho)/(C-\rho)\le(1+\varepsilon)R(\rho)(C-2\rho)/(C-\rho).$$
Here the middle roof $R(\rho)\ge1/4$. Thus this is a genuine possible location for an additional zero tag outside the established score.

**PROVED ON PAPER.** The $k+1$ other sites have first coordinates ranging from $1/2-\rho+1/m>1/2$ to $1-\rho+1/(2m)<1$, and their ordinary sums are below $4/3$. Delete from the parameter parallelogram the points at which any of these site sums belongs to either closed interval
$$[13/12,13/12+\varepsilon],\qquad [29/24,29/24+\varepsilon/2].$$
Every partner now lies in the fixed tile. To see this, its ordinate satisfies $5/24<y<13/30$ and its abscissa $x'$ exceeds $1/2$. A sum $s<13/12$ puts it in the lower old part, including the clearance $x'-1/2+s-7/12>3/67$. For $13/12+\varepsilon<s<29/24$ it is upper-right old, since $y<1/2-2\varepsilon$. For $29/24+\varepsilon/2<s<4/3$ we have $x'>3/4$, and its odd base has $a'=2-2x'\in(0,1/2)$ and $\varepsilon<n'=2s-29/12<1/4$, precisely in the unguarded low odd strip. The two open tests are also independently checked as rational real inequalities. [Symbolic geometry checker](../work/phase29_patterns_odd_chains.py)

**LEAN-CHECKED.** The all-period chain contradiction, membership of the physical partners, the candidate's failure of the existing score, and exclusion for every permitted phase compile in Lean 4.33.1. The proof allows every real-valued height and any ambient set containing the fixed tile and the proposed point. [Formal theorem](FlatHorizontalOddChains.lean) · [Kernel transcript](../work/phase29_patterns_odd_lean.log)

## Certified physical area

**PROVED ON PAPER.** The coordinate map $(\rho,u)\mapsto P_0$ has absolute determinant one. The $\rho$ intervals for distinct odd $m$ are disjoint. At fixed $\rho$ the $u$ interval loses at most $3\varepsilon/2$ for each of its $(m+1)/2$ partners. A lower bound for this period's remaining area is therefore
$$\frac{2}{m(m+2)}
\left(\frac18-\frac1{2m}-\frac{\varepsilon}2-\frac{3(m+1)\varepsilon}4\right).$$
At zero trim, summing the uncut parallelograms over all odd $m\ge5$ gives $227/360-\pi^2/16$. This identity follows from telescoping the widths and evaluating the odd reciprocal-square sum. The positive-trim certificate uses finite integer arithmetic only.

**COMPUTED.** Sum the displayed lower bound over the 499,999 odd denominators $5\le m\le1{,}000{,}001$, rounding each term *down* to a multiple of $10^{-20}$. The exact result is **0.01370514622368633562**. The area retained using only denominators through 501 already exceeds 0.01345775. The previous period-three and period-five regions together have area less than 0.00585; even assigning both their entire areas to this family leaves over 0.00785 of additional individually forbidden area. This final subtraction compares the two explicitly measured earlier regions. [Period-three area](FlatZeroCycleArea.lean) · [Period-five area](FlatFiveArea.lean) [Exact verifier](../work/phase29_patterns_odd_chains.py) · [Transcript](../work/phase29_patterns_odd_chains.log)

    python work/phase29_patterns_odd_chains.py
