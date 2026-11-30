# Joint variation of the capped ridge

**LEAN-CHECKED.** The union of the retained ridge and three new sheets has area at least $0.2971430496001119$. The fixed parameters are $L=153/265$, shoulder displacement $\delta=35/702$, odd-sheet notch $h=1/365$, and zero-sheet crop width $D=9/848$. The trims are positive, $e=10^{-12}$ and $\eta=10^{-8}$. The upper bracket for the corresponding integer lower-bound coefficient is $2.6463336594379143$. The area theorem and the proof that the retained ridge inherits a bounded admissible height are in [JointCornerMass](../outputs/JointCornerMass.lean) and [JointRidgeTile](../outputs/JointRidgeTile.lean).

### What varies

Set $A=(1+L)/2$, $X=L/2$, $T=L-1/2$, and $H=(3L-1)/2$. The zero-tag sector starts at physical abscissa $X+D$. Remove from the low 01 sheet $P_5$ the region where $2x+y<\min_{P_5}(2x+y)+h$. The new layer in doubled coordinates $s=x-A$, $v=x+y-1-A$ has

$$
       \eta<v<s<D,\qquad s+v<R .
$$

Use tags 00, 01 and 10. Minimization over the polygon vertices gives $\min_{P_0}(2x+y)=1/2+L+\delta$ and $\min_{P_5}(2x+y)=7/4-L/2+e/2$. The resulting support bound on the sum of these two polygons is

$$
       R=\min_{P_0}(2x+y)+\min_{P_5}(2x+y)+h-1-2A
         =\delta-T/2+e/2+h .
$$

**COMPUTED.** Two exact tests check the remaining configurations. The new physical area is $3(D-\eta)^2/8-3(D-R/2)^2/4$. The odd-sheet notch costs $h^2/2$. The Lean mass witness comprises 18 affine trapezoids, six cropped reciprocal sectors and the three polygonal lifts. Its ridge parameters lie in the widened kernel-checked rectangle $577/1000\le L\le7/12$, $11/250\le\delta\le1/20$, with $0<e\le10^{-8}$.

### Optimizing the two inner parameters

**PROVED ON PAPER.** At zero trim, in the parameter region considered here, the two roof branches at physical abscissa $X+s$ are $L-a$ and $H$, where $a=1-L-2s$. For $0<s<D<\delta$ the lost zero-sheet cross-section is $s(T+s)/(H+s)$. Its integrated loss is

$$
  J(D)=D^2/2+(T-H)\bigl(D-H\log(1+D/H)\bigr).
$$

Write $r=\delta-T/2$. The net correction to the old area is

$$
       3D^2/8-3(D-(r+h)/2)^2/4-h^2/2-J(D).
$$

This expression is strictly concave in $(D,h)$ on $0<D<\delta$ and $(r+h)/2<D<r+h$. Indeed $J''(D)>0$ and the remaining Hessian has diagonal $-3/4,-11/8$ and off-diagonal $3/4$. Thus an interior stationary point is the unique optimizer of the two inner parameters in this region. It satisfies

$$
  59D^2+(15H+44T-24r)D-24rH=0,\qquad h=(6D-3r)/11 .
$$

**COMPUTED.** The numerical outer search puts a stationary point near $L=0.57735715$, $\delta=0.04985763$, with limiting area $0.2971430496820$. The certified positive-trim witness comes within $8.2\cdot10^{-11}$ of that measured value. Global optimality over $(L,\delta)$ remains open.

### Replay

The fraction-arithmetic test encloses curved sectors by rational secants and checks polygon sums. The second solver uses the same explicit set and its actual quadratic boundary inequalities. Logarithmic integrals use a positive rational series. Run the following from the research directory, with SciPy available for the optional numerical optimization and Z3 for the independent exact test.

```text
python work/phase36_joint_ridge.py --optimize --mode hulls
python work/phase36_joint_ridge.py --mode exact
python work/phase36_joint_widen.py outputs outputs
python work/phase36_joint_mass.py
```

The widened old ridge proof changes the original parameter bounds and the estimate $L-2e-1/2\ge769/10000$. The following driver regenerates and compiles its three modules in an empty directory. Run it from the pinned Lake project with the compiled predecessor modules available.

```text
bash /path/to/work/phase36_joint_stage.sh /path/to/project-dependency-oleans
```
