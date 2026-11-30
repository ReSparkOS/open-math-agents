# A bounded convex height gives coefficient 2.6400629450354889

**LEAN-CHECKED.** For all sufficiently large \(N\), there is a finite set of ordinary integers \(S\subseteq\{1,\ldots,N\}\) such that \(a+z=2b\) with \(a,b,z\in S\) implies \(a=b=z\), and
\[
 |S|\ \ge\ N\,2^{-2.6400629450354889\sqrt{\log_2 N}} .
\]
The previous construction gave \(2.6437811269672267\). Both are lower bounds with power \(1/2\). The asymptotic order asked for in Erdős #142 remains open. [Literal integer theorem](HorizonSeamHeadline.lean) · [Previous construction](Rising-seam-integer-lower-bound.md)

**LEAN-CHECKED.** The first layer uses the ridge parameters \(L=11/19,\ \delta=149981/1900000\), a triangular notch of parameter \(7481/190000\) and a cut of depth \(21/380\). Its area floor is \(0.2962808230370959\). In the physical plane retain its points satisfying \(y>t(x-c)\). In doubled coordinates add the patch
\[
 X>1/2,\qquad 2X+Y<2b,\qquad 10^{-8}<Y<t(1+X-2c),
\]
where \(b=62995820000019/76000000000000,\ c=191/300,\ t=13/50\). Lift \((X,Y)\) to \(((X+i)/2,(Y+j)/2)\) with \((i,j)=(0,0),(1,1)\) everywhere, and \((0,1)\) wherever \(Y>(741/1000)(2b-1-X)\). The area of the full witness is at least \(0.298854860472607\). [Inner geometry](HorizonCornerHeadline.lean) · [Inner area](HorizonCornerMass.lean) · [Outer area](HorizonSeamMass.lean) · [Disjointness](HorizonSeamReturn.lean)

**LEAN-CHECKED.** Write \(d=X-17/100\). The new rank is the convex function \(J=d(Y/d)^{10000}\). When a progression has a new middle and exactly one new endpoint, \(Y/d\) grows from the middle to the new endpoint by a factor of at least \(10009/10000\). The bounded range of \(d\) makes this enough for \(J\) to double. When all three points belong to the patch, the decoded middle is an ordinary midpoint, and convexity gives \(2J_m\le J_x+J_z\). Two retained old endpoints cannot have a new middle. These facts extend the old height across the new patch. The power 10000 and all height bounds are fixed independently of \(N\). [Height and tags](HorizonSeamCommon.lean) · [All mixed rows](HorizonSeamReturn.lean) · [Pairs of old endpoints](HorizonSeamOldSum.lean) · [General transfer](ConvexPatchTransfer.lean)

**COMPUTED.** Independent exact rational arithmetic encloses the area coefficient strictly between \(2.6400629450354888\) and \(2.6400629450354889\). To check that numerical step with standard Python, run `python work/phase37_horizon_clean.py --coefficient`. To rebuild the full theorem, use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and run `bash /path/to/work/phase19_check_shifted_cut.sh phase37_horizon_clean.py` from that Lake project. The check starts from an empty directory for project modules and tests a separate statement written directly over the integer interval. [Audit driver](../work/phase37_horizon_clean.py) · [Independent scope](../work/phase37_horizon_interval_scope.lean) · [Lean coefficient](HorizonSeamCoefficient.lean)

