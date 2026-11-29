# Independent audit of the planar construction with cutoff 5/4

**PROVED ON PAPER + COMPUTED.** For the original wedge specified below, the exact planar area is \(22358868192889/76500000000000\). Its excess over \(7/24\) is \(46368192889/76500000000000\). The height has bounded range for fixed parameters, so the height cap on a planar grid of side \(q\) has order \(q^2\). The construction uses the mixed-row and height assembly of the [three-lift proof](Three-lift-planar-lower-bound.md). The independent standard-library verifier reconstructs the polygons, all pairwise sumsets, the new areas, and the rank constants. [Runnable verifier](../work/phase9_widen_five_fourths.py)

## Regions and the strict carry bounds

**PROVED ON PAPER.** Use the open EHPS tile at trim \(10^{-6}\), retaining its part \(P\) with ordinary sum below \(c=5/4\). For a new site \(q=(v+i)/2\), the doubled coordinate \(v\in(0,1)^2\) satisfies \(3/2<v_x+v_y<11/6\). Write

\[
a=1-v_x,\qquad b=1-v_y,\qquad n=v_x+v_y-3/2.
\]

Then \(a+b+n=1/2\), \(0<n<1/3\), and both coordinates of \(v\) lie in \((1/2,1)\). Both tags \(i=(1,0),(0,1)\) retain the region \(n>1/60000\). The original third tag \(i=(0,0)\) requires \(a>1/100\) and \(n>1/3-3a/20\).

The open interval matters at this cutoff. In an all-new row each coordinate of the integral vector \(v_q+v_{q'}-2v_r\) lies **strictly** between \(-1\) and \(1\), so it vanishes. The parity of the modular equation forces the two endpoints to have equal tags in each coordinate. Thus \(\|v\|^2/2\) gives the ordinary squared endpoint distance as its exact gain.

For a row \(p+q=2r\) with old \(p\) and new \(q,r\), an odd-tag endpoint gives \(s_p\equiv c+n_r-n_q/2\pmod1\). Decreasing this representative by one gives less than \(7/12\), and increasing it by one gives more than \(25/12\). The actual representative must therefore be the displayed one, and the old cutoff forces \(n_q>2n_r\). If the tag is \((0,0)\), the two ordinary coordinates of \(p\) are \(1/2-a_r+a_q/2\) and \(1/2-b_r+b_q/2\). They lie in \((0,3/4)\), and their sum is less than \(13/12<7/6\). Only the old first polygon can contribute, requiring \(p_x>1/2\) and hence \(a_q>2a_r\).

Two old endpoints cannot have a new middle. A coordinate wrap would force the combined ordinary endpoint sum above \(1+3/2=2c\). Without a coordinate wrap, two right-hand old polygons cannot contribute since both first coordinates exceed \(1/2\); two left-hand points cannot contribute since both second coordinates exceed \(1/2\). A mixed left/right pair has total ordinary sum greater than \(7/6+2/3=11/6\). The verifier also checks this by direct rational polygon intersections. [Published tile definition](https://arxiv.org/html/2406.12290v1#S4)

## Convex height and margins

**PROVED ON PAPER.** Set \(C=21/20\), \(k=10000\), \(f=n/(C-a)\) and \(R=(C-a)f^k\). This perspective is convex by weighted Jensen applied to \(t^k\) on the nonnegative reals. In an odd return \(f_q/f_r\ge2(C-1/2)/C=22/21\). In a third-tag return, since \(a_r<a_q/2\), putting \(a=a_q\) gives

\[
\frac{f_q}{f_r}\ge\frac{(1-9a/20)(C-a/2)}{C-a}.
\]

The numerator minus its denominator is \(11a/400+9a^2/40\). Since \(a>1/100\), this gives \(f_q/f_r>1+1/4000\). Thus the first three binomial terms give a uniform return bound

\[
\frac{R_q}{R_r}
\ \ge\ \frac{11}{21}(1+1/4000)^{10000}
\ \ge\ \frac{233189}{67200}>\frac52 .
\]

The lower cutoff on \(n\) keeps \(R\) uniformly positive. With \(M\) bounding the nonnegative old height, put \(K=2M+3\), take \(R_*=(C-1/2)(1/(60000C))^k\), and use \(K+5(K+5)R/R_*+\|v\|^2/2\) on the new points. The return bound pays at least three units on mixed rows with new middle. The offset pays at least three when a new endpoint has an old middle. The given old height handles all-old rows, and ordinary convexity plus the parity calculation handles all-new rows.

## Areas and a previously checked enlargement

**COMPUTED.** The old area is \(2124994750009/9000000000000\). Each odd tag covers doubled-base area \(266646667/2400000000\); the original third tag covers \(49847/20400000\). The physical area is the old area plus one fourth of the sum of these three areas. At this cutoff the left upper EHPS polygon stays on the same side of its switch at \(5/4+10^{-6}/2\); the verifier clips it directly.

**PROVED ON PAPER + COMPUTED.** One checked enlargement of this specific wedge keeps its old line below \(a=1/8\) and uses \(n>1/3-a/6\) above it. There the numerator difference for the return ratio is \(a(a/4-1/40)\ge1/1280\), which retains the same rank margin. The third tag's doubled area becomes \(38017/14400000\). The resulting planar area is \(657724351721/2250000000000\), exceeding the original wedge by \(77/1566720\). The computations for both variants are included in the same runnable file. [Rational area and margin checks](../work/phase9_widen_five_fourths.py)
