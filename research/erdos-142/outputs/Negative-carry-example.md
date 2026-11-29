# A negative sum carry on an admissible open 3D tile

**PROVED ON PAPER.** A modular midpoint can have negative sum carry on a positive-volume tile satisfying the three-dimensional EHPS height inequality. With $s(u)=u_1+u_2+u_3$, $g(v)=(v\bmod \tfrac12)^2$ and $\varepsilon=1/6$, take the height

$$h(u)=792s(u)^2+8\bigl(g(u_1)+g(u_2)\bigr).$$

Let the tile consist of the three open cubes of $\ell^\infty$-radius $1/240$ about

$$p=(1,1,1)/48,\qquad m=(47,23,23)/48,\qquad q=(45,45,45)/48.$$

They have disjoint interiors and each stays in one chamber of both folds. Their total volume is $1/576000$. Every $x$ in the first cube and $z$ in the third has a midpoint $y=(x+z+(1,0,0))/2$ in the middle cube. All those rows have $s(x)+s(z)-2s(y)=-1$. At the centers the primary gain $s(p)^2+s(q)^2-2s(m)^2$ is $13/32$.

**PROVED ON PAPER.** For any modular row in the union, $x+z-2y$ is an integer vector. Replacing each point by its cube center changes each coordinate of this vector by less than $4/240<1/48$. The center differences are multiples of $1/48$, so the center difference must equal the integer carry exactly. Checking the 18 choices of middle cube and unordered pair of endpoint cubes leaves the three ordinary within-cube rows and just one mixed choice, $(p,m,q)$ with carry $(-1,0,0)$. This enumeration also covers coincident endpoints.

On a within-cube row write $(a,b,c)=x-z$, $s=a+b+c$ and $t=a+b$. Since the row stays in one fold chamber, its residual has the identity

$$2\big(h(x)+h(z)-2h(y)-\|x-z\|^2\big)=786s^2+(2s+t)^2+3(a-b)^2\ge0.$$

On the mixed row each coordinate sum changes from its center value by less than $1/80$. The center sums are $1/16,31/16,45/16$. Throughout this whole branch the primary gain is at least

$$\left(\tfrac1{16}-\tfrac1{80}\right)^2+\left(\tfrac{45}{16}-\tfrac1{80}\right)^2-2\left(\tfrac{31}{16}+\tfrac1{80}\right)^2=\tfrac{19}{80}.$$

Since $0\le g\le1/4$, the two folded terms contribute at least $-8$ including their coefficient. The ordinary squared representative distance is at most $3$. Thus this branch has unit-gain residual at least $792\cdot19/80-8-3=1771/10$. All rows satisfy the required inequality.

**COMPUTED.** Run `python work/phase8_negative_carry.py` to replay the center enumeration, quadratic identity, interval bound and volume with exact rational arithmetic. The example shows that excluding all negative sum carries discards valid configurations for this specific height. Its density lies far below the record threshold. Its bounded fixed height gives the usual cap exponent $2/3$ in the order of a three-dimensional block. [Certificate](../work/phase8_negative_carry.py) · [Cap exponent](EHPS-follow-up-and-lift.md)
