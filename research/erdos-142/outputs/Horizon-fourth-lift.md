# Why the fourth lift fails on the entire Horizon patch

**LEAN-CHECKED.** Keep the 00 heights of the finite Horizon witness and the existing upper bound on heights of the retained old points. At **every** base point of the open seam, putting a point on the 10 sheet makes even the weak midpoint inequality impossible. This includes the vertical line omitted by the finite trapezoids. The new point can be given any real height. See the theorem [HorizonFourthTen.no_extension](HorizonFourthTen.lean).

Let $(X,Y)$ be the candidate base and write $T(x)=t(1+x-2c)$, with $b=62995820000019/76000000000000$, $c=191/300$, $t=13/50$. The two roofs $T(x)$ and $2(b-x)$ meet at $x_*=197089060000057/257640000000000$. The lift labeled $ij$ sends $w$ to $(w+(i,j))/2$.

**First row.** Choose $x$ just below $\min(X,x_*)$ and $y$ just below $T(x)$. The base inequalities allow the choices

$$
  1/2<x<X,\qquad Y<y<T(x),\qquad T(x)-y<(T(X)-Y)/2 .
$$

Indeed $T(\min(X,x_*))>Y$. If $X>x_*$, this follows from $Y<2(b-X)<2(b-x_*)$. The 00 lift of $m=(x,y)$ lies inside the first physical trapezoid. Its partner

$$
  o=(x+(1-X)/2,\ y-Y/2)
$$

belongs to the third original trapezoid. Its first coordinate is between $1/2+(1-b)/2>11/19$ and $(1+x_*)/2<1$. Its second coordinate is positive, and their sum is below $(1+x_*)/2+T(x_*)<41/38$. The surplus above the final deletion line equals $(T(X)-Y)/2-(T(x)-y)>0$. Thus the old point $o$ and the new 10 candidate have the occupied 00 lift of $m$ as a modular midpoint.

**Second row.** Take $u=(X-d,Y)$, $v=(X+d,Y)$ for small $d>0$ with $X-d>x$. Choose $d$ to avoid the single vertical cut at $x_*$. Both 00 lifts are then inside the actual finite witness, and the candidate 10 point is their modular midpoint.

For each of $z=u,v$, the existing positive score $J(z)=(z_1-17/100)(z_2/(z_1-17/100))^{10000}$ is strictly smaller than $J(m)$. This follows from $z_1>x$ and $z_2<y$. With old cap $B$, the current 00 height at a base $z$ is $U(z)=2\max(0,B)+2+sJ(z)^2+(z_1^2+z_2^2)/2$, with the positive scale $s$ used by the witness. The energy term lies in $[0,1]$. Therefore $H(o)+U(z)<2U(m)$ for each of $u,v$. Weak Jensen on the first row needs $H(10(X,Y))\ge 2U(m)-H(o)$. On the second it needs $H(10(X,Y))\le (U(u)+U(v))/2$, which is strictly smaller.

The two rows only use the retained old trapezoid and the 00 sheet. Changing the 01 gate therefore preserves this obstruction whenever those points and their height constraints remain. Choosing a different 00 height or removing a needed old partner is outside the theorem.

