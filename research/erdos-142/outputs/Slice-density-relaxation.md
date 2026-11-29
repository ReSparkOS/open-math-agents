# What all directional slice-length bounds can prove

**PROVED ON PAPER.** In the unit two-torus, requiring every affine circle in every primitive integer direction to meet a measurable set in length at most \(1/2\) has area supremum exactly \(1/2\). This remains true if every single slice is required to have length **strictly** less than \(1/2\). In particular no inequalities imposed only when some slice has length \(1/2\) lower this supremum.

An explicit example \(F\) has area \(1/3>7/24\), while every such slice has length at most \(4/9\). Nevertheless every measurable set \(A\) admitting a real height with strict midpoint gain at distinct endpoints satisfies

\[
|A\cap F|\ \le\ \frac{47}{162}=\frac7{24}-\frac1{648}.
\]

The second bound uses reflected overlap in the full plane. The first concerns tests on slice length. Tests on the one-dimensional midpoint configurations inside individual slices carry additional information.

## The slice calculation

**PROVED ON PAPER.** For \(0<p<1/2\) and positive integer \(N\) use the fundamental square \(0\le x,y<1\) and set

\[
F_{N,p}=\{(x,y):\{x+Ny^2\}<p\},
\qquad F=F_{144,1/3}.
\]

Each horizontal slice has length \(p\), giving area \(p\). On a primitive affine circle with integer direction \((u,v)\), \(v\ne0\), parametrization by \(y\) gives \(|v|\) sheets of equal weight. On each sheet the \(x\)-coordinate differs from \((u/v)y+b\) by an integer, with an intercept \(b\) depending on the sheet. Thus it suffices to bound an integral of \(1_{[0,p)}(\{Ny^2+\lambda y+b\})\) over \(0\le y<1\) uniformly in real \(\lambda,b\).

The zero-mean periodic function \(g(s)=1_{[0,p)}(\{s\})-p\) has a primitive of oscillation \(p(1-p)\). On an interval where the phase \(\phi(y)=Ny^2+\lambda y+b\) has \(|\phi'|\ge K>0\) and constant sign, substitute \(s=\phi(y)\). The new weight \(1/|\phi'|\) is monotone and at most \(1/K\). If a periodic zero-mean integrand has primitive oscillation \(D\), its integral against any nonnegative monotone weight of maximum \(M\) is at most \(DM\) in absolute value. Indeed the unweighted integral from either endpoint to any interior position has magnitude at most \(D\); integration by parts from the smaller-weight endpoint, or a decomposition into indicators of nested intervals, gives the bound. This applies to intervals with arbitrary endpoint phases.

There are at most two such tails. The remaining interval \(|\phi'|<K\) has length at most \(K/N\). Consequently every slice has length at most

\[
p+\frac K N+\frac{2p(1-p)}K.
\]

Taking \(K=\sqrt{2Np(1-p)}\) makes this strictly less than \(1/2\) whenever \(N>8p(1-p)/(1/2-p)^2\). Taking \(p\uparrow1/2\) proves the lower bound on the supremum, with the upper bound following by integrating horizontal slices. For \(N=144,p=1/3\), \(K=8\) yields \(4/9\).

**COMPUTED + PROVED ON PAPER.** The three points \((1/6,j/3)\), \(j=0,1,2\), all belong to \(F\), since \(144(j/3)^2=16j^2\). Each is a midpoint of the other two modulo 1, excluding a strict height at a point of maximal height. The reflected-overlap estimate below gives an obstruction on positive area.

## A transverse obstruction

**PROVED ON PAPER.** For any measurable positive-area height-admissible \(B\subset\mathbb T^2\), there is \(t\in\mathbb T^2\) with \(|B\cap(t-B)|=0\). Here is a direct proof, extending the [circle reflection argument](Circle-reflection-obstruction.md). If the continuous overlap had positive minimum \(c\), approximate \(B\) in measure by a finite union of axis-parallel boxes \(U\), with error \(\eta<\min(c/16,|B|/8)\). For a fine translated square grid of order \(q\), choose a phase having at most \(2\eta q^2\) membership errors by averaging. The sample counts of \(U\) and of \(U\cap(t-U)\) differ from \(q^2\) times their areas by \(O_U(q)\), uniformly in \(t\), by counting rectangles. The sampled \(B\) is nonempty. Reflection at any one of its points permutes the sampled grid; at least \((c-6\eta)q^2-O_U(q)>4\) reflected endpoint choices survive. At most four can be fixed points of a torus reflection. A highest sampled point now contradicts its strict midpoint inequality.

It follows that for any measurable footprint \(G\), every admissible \(A\) obeys

\[
|G\setminus A|\ \ge\ \tfrac12\min_t|G\cap(t-G)|.
\]

Indeed, apply the preceding argument to \(B=A\cap G\), taking any \(t\) when \(|B|=0\). At the zero-overlap reflection every point in \(G\cap(t-G)\) outside a null set must be missing from \(A\) on one side of that pair.

**PROVED ON PAPER.** Write \(I=[0,p)\) and \(L(s)=|I\cap(s-I)|\). This periodic triangular function has mean \(p^2\); a primitive of \(L-p^2\) has oscillation \(D=p^2(1-p)^2\). Indeed \(L\) rises from zero to \(p\) and falls to zero over \([0,2p]\), and the area of its portion above its mean is \((p-p^2)^2\). For a fixed reflection parameter \((a,b)\), the full overlap of \(F_{N,p}\) is the integral over \(y\) of

\[
L\big(a+N[y^2+\{b-y\}^2]\big).
\]

Split at \(y=\{b\}\). Each piece has a quadratic phase with second derivative \(4N\). Across both pieces, the total length where the derivative has magnitude below \(K\) is at most \(K/N\), and the deficit on that region is at most \(p^2K/N\). Each of the at most four remaining tails contributes deficit at most \(D/K\) by the same monotone-weight calculation. Therefore, uniformly in the reflection,

\[
|F_{N,p}\cap((a,b)-F_{N,p})|
\ \ge\ p^2-\frac{p^2K}{N}-\frac{4p^2(1-p)^2}{K}.
\]

At \(N=144,p=1/3,K=16\) the lower bound is \(7/81\). Consequently \(|A\cap F|\le1/3-7/162=47/162\). This is a bound on the specified footprint, not the unrestricted planar optimum.

**COMPUTED.** The [exact arithmetic certificate](../work/phase7_slice_density_referee.py) checks the three-site cycle, the triangular-kernel integrals and all displayed numerical bounds using rational arithmetic.

~~~sh
python work/phase7_slice_density_referee.py
~~~
