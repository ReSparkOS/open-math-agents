# Above the flat shoulder

**COMPUTED.** The flat tile with \(L=7/12\) admits a small extension above \(H=3/8\). At the original positive trim it gains at least \(1.267973\cdot10^{-6}\) in area after the required change to its zero sheet. Retaining just the two new odd tags gains at least \(0.663680\cdot10^{-6}\). The fixed-coordinates extension does not reach the nearby \(L=18/31\) benchmark. [Baseline and benchmark](Constant-wall-guard-free-corner.md) · [212 checks and area calculation](../work/phase28_high_sliver.py) · [Output](../work/phase28_high_sliver.log)

**PROVED ON PAPER.** The first uniform increment \(1/1024\) already creates mixed modular rows that contradict the existing height assignment. For every uniform increase \(1/1024\le T\le(\delta-\xi)/2\), the full added band costs more than it gains, even if each conflicting row can be resolved by deleting whichever of an old point and a low odd point is cheaper. This obstruction also holds for freely chosen heights on the additions while the retained baseline points keep their original heights. The argument below gives an upper bound for more selective extensions with the baseline heights and sites fixed.

## The forced mixed rows

Write \(L=7/12,\ h=1/4,\ H=3/8,\ \epsilon=10^{-9},\ \xi=2\epsilon,\ \delta=3/67\). A base coordinate \((b,m)\) has doubled physical representative \(w=(1-b,1-L+b+m)\). A tag \((i,j)\) selects \((w+(i,j))/2\). Put \(U=L-H=5/24\) and \(\beta=1/4-\delta\). Raising the original cap admits nominal candidates with \(m=H+t\) and
\[
    0<t<(\delta-\xi)/2,\qquad U+\xi-\delta+t<b<U-t.
\]
At each such midpoint, fix \(0<y<t-\epsilon/2\) and choose
\[
    \delta-y < x < \min(1/12+y,\,1/4-b).
\]
The old lower point is \(p=(1/2+x,L+y-1/2-x)\). The opposite point is the original tag \(01\) at base \(a=2(b+x)\), \(n=2(t-y)\). The inequalities give \(0<a<1/2,\ \epsilon<n<\delta<h,\ a+n<1/2+\delta<L\), and every old lower inequality holds. Direct substitution gives \(p+\mathrm{lift}_{01}(a,n)=w\), creating a proper modular row for any tag chosen at the midpoint. The \(x,y\) region is nonempty whenever \(t>\epsilon/2\) and \(b<\beta+t-\epsilon/2\).

For example, in the first \(1/1024\) increment choose \(b=3/16,\ m=1539/4096\). The old point is \((35/64,451/12288)\), the low point is \((17/64,5795/6144)\), and their sum is \((13/16,12041/12288)\). These are interior inequalities, yielding an open family. [Exact coordinates and constants](../work/phase28_high_barrier.py) · [Output](../work/phase28_high_barrier.log)

## Why adjusting heights only on the additions fails

The flat height on a new-type baseline point is \(G=A_0+D J+E\), with \(0\le E\le1\), \(J=(C-a)(n/(C-a))^k\), \(C=L-\epsilon\), and the fixed power \(k\ge20\). Its construction ensures \(D J\ge 2(A_0+5)>1\) and puts \(A_0\) above all old heights. At any proposed high tag and given \(b,t\), both points of that same tag at levels \(n_x=H-3t/2\), \(n_y=H-t/4\) belong to the original tile. Indeed \(b\) is on the original plateau and even the zero tag qualifies there, since \(b\ge b_0=U+\xi-\delta\) and
\[
 (1+\epsilon)H\,\frac{C-b_0}{C-b_0/2}<H-3(\delta-\xi)/4.
\]
The original height \(G(y)>G(x)\) since both the rank and squared energy increase with level on this vertical line. The new point has \(y\) as its ordinary midpoint with \(x\), so admissibility forces its height above \(G(y)\).

On the conflicting mixed row, \(n_y>1/3,\ n<\delta,\ a>b\). Hence \(J(y)/J(a,n)\ge [(C-1/2)/(3\delta C)]^k>2\). Thus \(G(y)\) exceeds both mixed-endpoint heights, even after the possible energy difference of one. This gives opposite strict requirements on the high midpoint. The two vertical witnesses always have levels exceeding \(1/3\), so they survive the old/low deletion experiment below. The proof uses the known baseline heights. It leaves arbitrary reassignments on the whole tile open. [Original height](FlatCornerTile.lean)

## What removing earlier endpoints must cost

For a fixed included high midpoint, \(p\mapsto w-p\) pairs a measurable region of old sites with a disjoint region of low \(01\) sites. It preserves physical area. Hitting every pair therefore costs at least the area of the old region, even with arbitrary measurable choices of which endpoint to discard. For the full added band, choose a sequence of included high midpoints approaching \(t=T\) and \(b=U+\xi-\delta+T\). Integration in \(x,y\), whose Jacobian to \(p\) is one, gives the necessary lower bound
\[
      (T-\epsilon/2)\min(1/12-\delta,\,1/24-\xi-T).
\]
The full band can gain at most \(3(\delta-\xi-T)T/4\) from three tags, before any zero-sheet losses. For \(1/1024\le T\le(\delta-\xi)/2\), dividing the cost by \(T\) and replacing \(1-\epsilon/(2T)\) with \(1-512\epsilon\) still leaves a strict margin over the gross gain. The comparison consists of four rational endpoint checks on affine expressions. Beyond this \(T\), the nominal wedge is exhausted. This price applies to a uniform extension and to removals restricted to old or low \(01\) points. [Cost verifier](../work/phase28_high_barrier.py)

With the original sites and heights fixed, the possible added base area is at most
\[
 \delta\epsilon/2+(U-\beta+\epsilon/2)^2/4.
\]
Indeed above \(t=\epsilon/2\) the surviving width is at most \((U-\beta+\epsilon/2-2t)_+\). Since \(U-\beta=5/1608\), even multiplying this bound by \(3/4\) gives physical area below \(1.82\cdot10^{-6}\). Together with the original area bound \(0.297131806386\) this lies below the nearby certified \(0.297134758996\). The same upper bound holds if only the baseline zero sheet is trimmed below level \(1/3\), because none of the witnesses used in the argument are lost.

The same matching gives an upper bound for **any measurable selection of high additions** paid for by arbitrary old and low \(01\) deletions. Let \(D\) be their total removed physical area, \(u=U-b\), and \(g=U-\beta\). The subregion \(0<y<t-\epsilon/2\) above yields the necessary condition
\[
 D\ \ge (t-\epsilon/2)_+\min\{1/12-\delta,(u-g)_+\}.
\]
Partition \(0<t,\ t<u<\delta-\xi-t\) into squares of side \(1/10000\). Round each square's minimum necessary deletion cost down to a multiple of \(10^{-8}\). For each successive price \(d\), count all squares of price at most \(d\). Three tags give a gross addition bounded by three quarters of their combined base area. Maximizing this upper bound minus \(d\) gives **\(14919/200000000=0.000074595\)**, below the material gain target \(0.0001\). This permits disconnected selections, arbitrary choices of tags, and mixtures of old and low deletions. High original witnesses retain their heights throughout. [Exact cell enumeration](../work/phase28_high_barrier.py) · [Output](../work/phase28_high_barrier.log)

## A surviving triangular addition

Retain the upper triangle \(0<t,\ \beta+t<b<U-t\). In base coordinates its additional area is \(\Delta=(U-\beta)^2/4=25/10342656\). Let \(V\) be the resulting roof (old roof below \(H\), new triangle above it), and recompute the zero condition as \((1+\epsilon)V(a/2)(C-a)<n(C-a/2)\). All three high tags qualify since \(V(b/2)(1+\epsilon)<H\) throughout \([\beta,U]\).

**COMPUTED.** The physical verification uses the earlier exact counterexample systems, restricting the test for a mixed zero endpoint to points actually satisfying its zero condition. The 211 systems exclude the old, mixed, and all-new failures. A separate 212th check excludes failure of the lower guard throughout the raised strip. This preserves the original bounded-height method and its two-dimensional squared-distance exponent.

The zero sheet may lose points elsewhere. Its loss in base area is at most
\[
 (1+\epsilon)\int_0^{1/2}[V(a/2)-V_0(a/2)]
                   \frac{C-a}{C-a/2}\,da ,
\]
where \(V_0\) is the original roof. The roof difference is a triangular function. On its two linear pieces the integral is a rational expression plus a logarithm, bounded outward with rational arithmetic. Subtracting this loss from two or three copies of \(\Delta\) and applying the physical Jacobian \(1/4\) gives the gains reported above. These are computationally certified increments for the fixed flat tile. [Verifier](../work/phase28_high_sliver.py) · [Log](../work/phase28_high_sliver.log)
