# Restoring a missing lift forces a height inversion among the retained points

**LEAN-CHECKED.** For the joint tile at \(L=153/265\), every point \(p\) in the open old zero-sheet crop or one-bit notch has a retained twin \(z\) in the *same* explicit old trapezoid. If \(p\) is restored, the modular midpoint inequalities force
\[
 h(p)=h(z),\qquad 2h(m)+\|p-q\|_2^2\le h(z)+h(q)
\]
for some retained old point \(q\) and retained upper point \(m\), with \(p_x<q_x\). These statements use the actual finite area witness. In particular, no reassignment of the restored point's own height works if every retained upper height still dominates the retained old heights. This closes the proposed top-tier restoration throughout both deleted open regions. [Lean theorem forced_inversion](JointCornerTwin.lean)

## The twin and a proper midpoint row

If \(p\) is the 00 or 01 lift of \(w\), take \(z\) to be the 10 lift of \(w\). The first coordinate of \(z\) exceeds \(3/4\) because the old strip has \(1-w_x<1/2\). The two crop inequalities give \(z_x<877/1060\). The old strip lower bound on \(n(w)\) and \(w_y<1\) put \(z\) strictly inside the finite trapezoid
\[
 3/4<z_x<877/1060,\qquad
 z_x+z_y>128400000000053/106000000000000,\qquad z_y<1/2 .
\]
Since \(2p=2z\) modulo one in both coordinates, the rows \((z,p,z)\) and \((p,z,p)\) force opposite weak inequalities and hence equality. The existing height definition covers repeated endpoints, for which the chord is zero. The same trapezoid also supplies distinct endpoints: choose any sufficiently small positive \(t\) and use \(z\pm(0,t)\) around \(p\). Their squared chord is \(4t^2>0\). This proper-row obstruction includes both outer cut lines and even drops the old score-floor condition on the 00 point. It applies if repeated-endpoint rows are omitted. [Lean theorem proper_old_pair](JointCornerTwin.lean)

For the lower inequality, the [restoration certificate](JointCornerRestoration.lean) supplies an ordinary row \(p+q=2m\), with \(q\) in the first old trapezoid and \(m\) in the actual upper 00 sheet. Substitution of the tie gives the displayed result. In particular either \(h(q)\) or \(h(z)\) must exceed \(h(m)\). The two inequalities alone permit this inversion. For example, assigning \(h(q)=h(z)=h(p)=3,\ h(m)=0\) satisfies both, since the squared chord in the unit square is at most two. This assignment tests only those rows. The existence of an admissible global reordering of all retained heights remains open.

## Retained endpoints of two different types

**LEAN-CHECKED.** One fixed polygon point \(x=(31/50,9/20)\) works for every removed 01 point \(p\), including its outer notch boundary. Take \(b=(1+2p_x-31/50,\ 2p_y-1-9/20)\). Then \(x+b=2p+(1,-1)\) and \(x_x<b_x\). The fixed \(x\) lies in old affine cell 2, and every \(b\) lies in the retained one-bit affine cell 9, counting from zero. This gives the stronger bound \(2h(p)+\|x-b\|_2^2\le h(x)+h(b)\) on the whole notch. [Lean mixed-row certificate](JointCornerNotchMixed.lean)

**PROVED ON PAPER AND COMPUTED.** There is an open part of the 00 crop for which *no* polygon-old plus one-bit return exists. Write \(X=L/2\), \(e=10^{-12}\) and \(p=(X+d,1/2-u)\). The rectangle
\[
 1/2000<d<1/100,\qquad e/4<u<e/2
\]
has area \(19/8000000000000000\). It is wholly inside the old zero sheet and the vertical crop. Its top and score lower edge are separated by the physical width
\[
 T+d-(1+e)H(T+d-e/2)/(H+d-e),\qquad T=L-1/2,\quad H=(3L-1)/2.
\]
The width at the left endpoint exceeds \(e/2\) and its derivative stays positive across the rectangle.

A tag-10 endpoint has horizontal coordinate between \(3/4\) and \(1\), and vertical coordinate below \(1/2\). When paired with a point from either right-hand old polygon, its horizontal sum must wrap, so the old point has \(x>2p_x=L+2d\). The unwrapped vertical sum requires its \(y>1/2-2u\). This contradicts the first polygon's cutoff \(x+y<L+1/2\) because \(d>u\), and the second polygon's cutoff \(y<1/2-2e\) because \(u<e\). A left-hand old point has \(x<1/2\) and cannot reach either required horizontal sum with a tag-10 endpoint. For tag-01, both right-hand old possibilities fail by the horizontal ranges. A left-hand old point has \(1/2<y<2(3-L)/2-(3/2-e)<0.924\) by its diagonal and slant cutoffs. Its sum with a tag-01 vertical coordinate is then strictly between the two possible required values \(2p_y\) and \(1+2p_y\).

A standard-library rational replay verifies strict separating axes for all 24 combinations of the three closed old polygons, two complete closed one-bit bounding rectangles and four possible carries. It also checks the zero-sheet width and subrectangle area. The two-one-bit proper row above still applies at every point of this rectangle. [Exact replay](../work/phase37_mixed_counterexample.py)
