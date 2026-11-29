# The quadratic height cost of shrinking the EHPS trim

**PROVED ON PAPER.** Let $T_\delta$ be the interiors of the three published EHPS polygons at geometric trim $\delta$. Suppose $h_\delta$ satisfies the unit squared-distance inequality on $T_\delta$. On each of the two upper polygons assume only that it is a polynomial of degree at most two in the ordinary coordinates. The polynomials may depend on $\delta$ and may initially be specified independently. The height on the lower polygon is arbitrary. Then

$$\liminf_{\delta\downarrow0}\delta^2\operatorname{osc}_{T_\delta}(h_\delta)\ \ge\ \tfrac1{48}.$$

The published height supplies $O(\delta^{-2})$ oscillation, so the power two is necessary in this class. At $\delta=0$ the two open upper polygons themselves admit no such pair of quadratic pieces. This result concerns the cost of shrinking the trim. At each positive fixed trim, the usual planar cap exponent in the block order is still one. [EHPS polygons and construction](https://arxiv.org/html/2406.12290v1#S4) · [Fixed-trim transfer](EHPS-follow-up-and-lift.md)

## Two midpoint rows give the lower bound

**PROVED ON PAPER.** Write $R$ for the upper polygon with first coordinate above $1/2$ and $L$ for the one below it. Both lie in the strip $7/6+\delta<s<17/12$, $s=x_1+x_2$. In the unit square, $R$ also requires $x_1>1/2,\ x_2<1/2$. The extra inequalities for $L$ are $x_1<1/2,\ x_2>1/2$ and $2x_1+x_2>3/2+\delta$. Throughout take $0\le\delta\le1/60$.

Set $t=(1/2,-1/2)$. There is an open neighborhood of $(5/12,11/12)$ lying in $L$ whose translate by $t$ lies in $R$. Points $u,u+t$ have the same double, so repeated-endpoint rows in both directions force equal heights. The two polynomials therefore satisfy the polynomial identity $h_L(u)=h_R(u+t)$. Write $h_R(u)=u^TQu+a^Tu+b$ with $Q$ symmetric. Ordinary rows in an interior ball in $R$ force $Q\succeq2I$. [Polynomial gluing argument](Polynomial-height-barrier.md)

The following two boundary configurations use ordinary midpoints. Let

$$X=(1,1/6+\delta),\quad Y=(2/3+\delta,1/2),\quad Z=2Y-X,\quad W=(1/3-\delta,5/6+3\delta),\quad V=(Y+W)/2.$$

Use $(X,Y,Z)$ in $(R,R,L)$ and $(Y,V,W)$ in $(R,L,L)$. These configurations lie in the closures of the respective **strictly feasible** branches. For the first branch, endpoints $(98,24)/100,(47,73)/100$ and their midpoint lie strictly inside their assigned polygons even at $\delta=1/60$. For the second, use $(70,49)/100,(29,95)/100$. Interpolating toward these triples proves that both limiting inequalities hold by continuity of the polynomials on their individual pieces. The polygon tests are affine in $\delta$ and are checked at both ends of the interval. [Exact arithmetic](../work/phase8_curvature_blowup.py)

Replace $L$-values by the polynomial $h_R$ evaluated at the translate by $t$, and add the two inequalities. The linear and constant terms cancel. The result is $\operatorname{tr}(KQ)\ge E$, where $E=\lVert X-Z\rVert^2+\lVert Y-W\rVert^2=10/9-2\delta+21\delta^2$. In the orthonormal basis $(1,1)/\sqrt2,(1,-1)/\sqrt2$, the signed matrix of quadratic moments is

$$K=\begin{pmatrix}
\delta^2/4 & -\delta/6-5\delta^2/4\\
-\delta/6-5\delta^2/4 & -1/9+\delta+41\delta^2/4
\end{pmatrix}.$$

At zero trim $K\preceq0$ while $E=10/9>0$, proving the impossibility. At positive trim the diagonal entries have opposite signs. The negative eigenvalue tends to $-1/9$ and $\det K/\delta^2\to-1/18$, hence $\lambda_+(K)/\delta^2\to1/2$. For $D=Q-2I\succeq0$, the negative eigenvalue contributes at most zero to $\operatorname{tr}(KD)$. Consequently

$$\lambda_{\max}(D)\ge\frac{E-2\operatorname{tr}K}{\lambda_+(K)},\qquad \liminf_{\delta\downarrow0}\delta^2\lambda_{\max}(D)\ge\tfrac83.$$

The right polygon contains the open disk centered at $(107/120+\delta/2,2/5)$ with radius $r=(1/4-\delta)/(2\sqrt2)$. The strip boundaries are exactly this distant. All horizontal and vertical walls are at least $1/10$ away. On a diameter in a top eigenvector direction, the mean of the two endpoint heights exceeds the center height by $r^2\lambda_{\max}(Q)$, taking limits from inside. Since $r^2\to1/128$, this proves the oscillation bound.

**COMPUTED.** At trim $1/60$ the inequalities already require $\lambda_{\max}(Q-2I)>7202$. If $Q=A\mathbf1\mathbf1^T+6\operatorname{diag}(1,0)$ as for the published height, the two rows give $A\ge26/(9\delta^2)-8/\delta-6$ for positive trim up to $1/60$. The checker verifies the geometry, moment identities, limits and finite bound in pure rational arithmetic. Run `python work/phase8_curvature_blowup.py`. [Checker](../work/phase8_curvature_blowup.py)

## Exact synthesis for fixed cells

**PROVED ON PAPER.** For open rational polyhedral cells and unknown heights $x^TQx+a_i^Tx+b_i$ with a common symmetric matrix, finding *all* admissible coefficient choices is a semidefinite feasibility problem. On every nonempty full-dimensional cell the ordinary midpoint inequality forces $Q\succeq2I$. A chamber triple and carry give an open endpoint polytope with closure $Gu\ge e$, $u=(x,z)$, and a residual $R(u)=u^TMu+\ell^Tu+s$. Here $M,\ell,s$ depend affinely on the height coefficients and $M\succeq0$. Ignore branches without strict interior. For each other branch impose the existence of a multiplier $\lambda\ge0$ with

$$\begin{pmatrix}M & (\ell-G^T\lambda)/2\\(\ell-G^T\lambda)^T/2 & s+e^T\lambda\end{pmatrix}\succeq0.$$

This condition says $R(u)-\lambda^T(Gu-e)$ is nonnegative everywhere. It implies the desired bound on the branch. Conversely minimize $R$ on the compact closure. At a minimizer the gradient is a nonnegative combination of the inward normals of the tight constraints. For those weights, the corrected quadratic is convex and stationary at this minimizer, where its value equals the branch minimum. It is therefore globally nonnegative whenever the branch passes. Global nonnegativity of a quadratic is equivalent to positivity of its augmented matrix, by homogenizing and taking limits at last coordinate zero. No strict curvature or SDP duality assumption is needed.

For implementation, $u^TMu=(x-z)^T(Q-2I)(x-z)/2$. Write $(v_x,v_z)=(\ell-G^T\lambda)/2$. Nonnegativity on $x=z$ forces $v_x+v_z=0$, reducing the matrix size from $2d+1$ to $d+1$, with upper block $(Q-2I)/2$, final column $v_x$ and unchanged lower-right entry. The implementation encodes these cones by all principal minors over the reals, which also covers singular solutions. Real algebraic coefficient witnesses suffice when the data are rational. A rational coefficient witness is separately checkable with the fixed-height verifier. [Exact synthesis implementation](../work/phase8_height_sdp.py) · [Fixed-height verifier](Continuum-quadratic-certificate.md)

**COMPUTED.** With `z3-solver` installed, `python work/phase8_height_sdp.py --isotropic --solve` independently rules out $Q=2I$ on $T_{1/60}$, allowing arbitrary affine corrections. The solver discards 143 empty branches, handles three local branches by the curvature identity and checks the remaining 16. An external geometry can be given with `--tile`, a trace ceiling with `--trace-at-most`, and `--smt` writes the exact feasibility problem. These tests do not bound unrestricted measurable heights or heights with additional polynomial pieces.
