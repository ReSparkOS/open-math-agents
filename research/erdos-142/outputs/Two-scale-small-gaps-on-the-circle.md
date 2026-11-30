# A circle height with two different small-gap scales

**PROVED ON PAPER.** The constant in the measurable-tile small-gap theorem cannot be uniform even at fixed density, bounded height and nonnegative gaps. There are open subsets \(S_M\) of the circle, each of measure \(\theta=1/16\), with continuous heights in \([0,1/8]\), for which
\[
 \lim_{u\downarrow0}\frac{F_M(u)}{\sqrt u}
        =\frac{\sqrt2\,\theta}{\sqrt{1+M^2}}\longrightarrow0 .
\]
Here \(F_M\) is the unconditional mass of occupied rows with height gap at most \(u\). At a different range of scales the same one-dimensional example has a two-dimensional law. Along any sequence with \(u\to0\) and \(M\sqrt{u}\to\infty\),
\[
             F_M(u)\sim \frac{\pi\theta}{2}\,u .
\]
These claims describe how a varying tile escapes a uniform exponent estimate at a chosen scale. The construction itself reproduces the area and score of a product of two intervals and gives no improvement to the integer lower bound.

## The construction and its two limits

**PROVED ON PAPER.** Write \(I=(0,1/4)\). For each positive multiple \(M\) of four take
\[
 S_M=\{x\in I:\{Mx\}\in I\},\qquad h_M(x)=x^2+\{Mx\}^2 .
\]
It consists of \(M/4\) intervals of length \(1/(4M)\). Every occupied modular row maps to an ordinary row in both copies of \(I\), since the whole interval has length less than \(1/2\). For a circle step \(w\), write \(\|w\|\) for its distance to the nearest integer. On occupied rows exactly
\[
                g_M=2(\|w\|^2+\|Mw\|^2).
\]
In particular all its gaps are nonnegative. Put \(a=\sqrt{u/2}\). On the allowable steps
\(D_M(a)=\{w:\|w\|^2+\|Mw\|^2\le a^2\}\), the measure of middles with both endpoints still in \(S_M\) lies between \(\theta-8a\) and \(\theta\). Indeed only points within distance \(a\) of a boundary of \(I\) in either coordinate can be lost. Each coordinate is uniformly distributed for unconditioned \(x\). Thus
\[
                F_M(2a^2)=(\theta+O(a))\,|D_M(a)|
\]
with an absolute uniform error in the parenthesized factor.

If \(a<1/(2M)\), there is no wrap in the small representative of \(Mw\). The allowed steps are exactly the interval \(|w|\le a/\sqrt{1+M^2}\), giving the first limit.

To see the second, use a representative \(-1/2\le w<1/2\) and
\(f_a(w)=\sqrt{(a^2-w^2)_+}\), with \(a<1/4\). Outside the support of \(f_a\) the extra solutions \(\|Mw\|=0\) form a null set. Partition the circle into intervals of length \(1/M\). Within each interval, the measure of \(\|Mw\|\le b\) is exactly \(2b/M\) for every constant \(0\le b\le1/2\). Bounding the slowly changing threshold \(f_a\) by its local extrema shows
\[
  \left||D_M(a)|-\int_{-1/2}^{1/2}2f_a(w)\,dw\right|
       \le 2\,\mathrm{Var}(f_a)/M=4a/M .
\]
The integral is \(\pi a^2\). The relative error tends to zero when \(Ma\to\infty\).

## Where low gaps occur at a sharp exponent

**PROVED ON PAPER.** For any positive-measure set \(S\) and finite-valued measurable height in a \(d\)-torus, write \(G_e(t,u)\) for the measure of middles supporting an occupied row at step \(te\) with gap at most \(u\). In every unit direction \(e\) there are common constants \(r,c>0\), independent of the direction, with
\[
                       \int_0^r G_e(t,u)\,dt \ge c\sqrt u\qquad(0<u\le1).
\]
Use the [measurable-tile proof](Small-gaps-on-arbitrary-measurable-tiles.md) with the ambient start uniform in the same bounded-height class, and the scalar index step uniform on \([r/(2m),r/m]\) along \(e\). Translation continuity is uniform in direction. The change of variables is now in (ambient middle, scalar step), with Jacobian \(j\). The bound on the sum of \(1/j\) over \([a,2a]\) is unchanged. This argument counts arclength along each direction, including irrational ones.

If \(d\ge2\) and the global row law also satisfies \(F(u)\le K u^{d/2}\), a fixed annulus \(b\sqrt u\le\|w\|\le B\sqrt u\) carries mass at least \(c' u^{d/2}\) for all sufficiently small \(u\). To see this, average the directional inequality over directions. The part \(t<b\sqrt u\) costs at most \(b\sqrt u\) per direction. On \(t>B\sqrt u\), polar integration bounds the remaining *unweighted* directional integral by \(K'B^{1-d}\sqrt u\), since \(t^{d-1}\ge(B\sqrt u)^{d-1}\). Choose \(b\) small and \(B\) large, then restore the polar weight on the middle annulus, where \(t^{d-1}\ge (b\sqrt u)^{d-1}\). This locates a definite portion of near-equalities at the curvature scale on each sharp fixed tile, averaged over directions.

**COMPUTED.** The exact rational check compares the simultaneous coordinate constraint with an independent interval-intersection formula. This square constraint sandwiches the disk constraint between the squares of radii \(2a/3\) and \(a\). [Checker](../work/phase36_two_scale.py) · [Transcript](../work/phase36_two_scale.log)

