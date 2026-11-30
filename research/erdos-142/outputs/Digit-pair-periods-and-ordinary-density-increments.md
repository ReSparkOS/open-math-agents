# Digit-pair periods and density increments on ordinary progressions

**PROVED ON PAPER.** Write the integers in \([0,3^n)\) in ternary and denote addition of their digit vectors in \(\mathbb F_3^n\) by \(⊕\). Let \(A\) be a nonempty set with no nonconstant ordinary three-term arithmetic progression, \(m=|A|\), and \(\alpha=m/3^n\). For a shift \(h\) supported on two digit positions \(i,j\), define

$$\epsilon_h=m^{-1}|\{x\in A:x⊕h\notin A\}|,\qquad
\xi_h=h_j e_i-h_i e_j,\qquad q_h=\min(2\epsilon_h,1/3).$$

Choose shifts \(h_1,\ldots,h_r\) with linearly independent \(\xi_{h_i}\). Write \(U\) for the union of their supports and \(g\) for the longest consecutive run of digit positions outside \(U\), taking \(g=0\) when it is empty. There is an ordinary arithmetic progression in \([0,3^n)\) of length \(3^g\) on which \(A\) has density at least

$$\alpha\exp\!\left(\sum_{i=1}^r D(q_{h_i}\Vert 1/3)\right),\qquad
D(q\Vert p)=q\log(q/p)+(1-q)\log((1-q)/(1-p)).$$

We use natural logarithms and \(0\log0=0\). In particular \(g\ge\lceil(n-|U|)/(|U|+1)\rceil\). If every chosen \(\epsilon_{h_i}\le e<1/6\), then \(\alpha\le\exp[-rD(2e\Vert 1/3)]\). Thus \(r\ge c\sqrt n\) such directions suffice for a square-root logarithmic density upper bound in this class. There is no hypothesis on the sum of the errors. An input may have few or no such directions, and this criterion leaves the unrestricted Erdős problem open.

## From missing neighbors to an ordinary progression

**PROVED ON PAPER.** Put \(G_h=\{x:\xi_h\cdot(x-\mathbf1)=0\}\). Every cycle \(\{x,x⊕h,x⊕2h\}\) inside \(G_h\) has one site with both varying digits equal to \(1\). At each varying position its other two digits are \(0\) and \(2\), so the three *integers* form a progression. Any nonempty intersection of \(A\) with this cycle therefore has one or two sites, and precisely one has its successor outside \(A\). This gives

$$|A\cap G_h|\le 2m\epsilon_h.$$

For a uniformly sampled ambient site \(X\), the indicators \(I_i=1_{G_{h_i}}(X)\) are independent with probability \(p=1/3\), by surjectivity of the map with rows \(\xi_{h_i}\). For a uniformly sampled member of \(A\), let \(p_i=\mathbb E_A I_i\). Take \(q_i=q_{h_i}\). The weight

$$W(X)=\prod_i (q_i/p)^{I_i}((1-q_i)/(1-p))^{1-I_i}$$

has ambient expectation \(1\). For \(0<q_i<p\) we have \(p_i\le q_i\). The expected logarithm of the \(i\)th factor is an affine decreasing function of \(p_i\), so it is at least \(D(q_i\Vert p)\). For \(q_i=p\) the factor is identically \(1\). For \(q_i=0\) one has \(p_i=0\), and its value on \(A\) is \(1/(1-p)\). Jensen's inequality gives \(\mathbb E_A W\ge\exp(\sum_i D(q_i\Vert p))\).

The weight depends only on the digits in \(U\). The ratio of its two expectations is at most the largest ratio of the \(A\)-density in a fibre of these digits to \(\alpha\). Fix such a fibre and average over the digits outside the longest free run. One choice of these remaining digits preserves its density. If the run starts at position \(j\), the integers left are precisely \(s+3^j[0,3^g)\) for an integer \(s\). For \(g=0\) take a singleton.

## A sharp compatibility threshold

**PROVED ON PAPER.** If two digit-pair shifts \(h,k\) have overlapping supports and \(h\ne\pm k\), then \(\epsilon_h+\epsilon_k\ge1/4\). In particular directions with individual error strictly below \(1/8\), counted up to sign, have disjoint supports and qualify as independent directions in the theorem.

On each coset of \(H=\langle h,k\rangle\), the form \(\xi_h\) takes every value. For supports meeting in one place this follows from \(\xi_h\cdot k\ne0\) at that place. For coincident supports it follows from linear independence of \(h,k\). Thus the coset contains a whole three-point cycle in \(G_h\). Its intersection \(B\) with \(A\) has at most eight sites.

Every nonempty proper subset of this nine-site coset has total directed boundary at least two in the positive \(h,k\) directions. If both directional boundaries are nonzero this follows by integrality. If the \(h\)-boundary vanishes, \(B\) is a union of whole \(h\)-cycles and translating by \(k\) sends each cycle to another, giving a positive multiple of three for the \(k\)-boundary. The same reasoning applies upon interchanging \(h,k\). The total is therefore at least \(|B|/4\). Sum over the cosets. Replacing a shift by its negative preserves its boundary size.

For equality take the plane \(x+y+z=0\) in \(\mathbb F_3^3\), remove \((1,1,1)\), and encode the remaining eight sites as \(x+9y+81z\) with digits \(0,1,2\). An ordinary progression in this embedding must be coordinatewise, since reduction modulo \(9\) makes each digit residual in \([-4,4]\) vanish in succession. Every nonzero direction in the plane varies at least two coordinates. The middle of an aligned line must therefore equal \(1\) on at least two coordinates, and its third coordinate is forced to be \(1\) by the plane equation. Removal of that point gives an ordinary cap. The shifts \((1,-1,0)\) and \((0,1,-1)\) have one missing successor each. These eight points have \(\epsilon_h=\epsilon_k=1/8\).

## Why a second case is needed

**PROVED ON PAPER.** Every \(A\subseteq[0,3^n)\) of size \(m\ge2000(n+1)\) contains \(S\) of size at least \(3m/4\) for which \(\epsilon_h(S)>1/6\) for *every* nonzero carryless shift. In particular one can retain a constant fraction of an extremal ordinary cap and lose every favorable direction in the increment theorem.

Keep each member of \(A\) independently with probability \(q=4/5\). Put \(C_h(S)=|\{x\in S:x⊕h\in S\}|\) and \(X_h=C_h(S)-(5/6)|S|\). For \(h\ne0\) each pair in \(C_h\) has distinct endpoints, so \(\mathbb E X_h\le(q^2-5q/6)m=-2m/75\). Inserting one site creates between zero and two directed pairs and raises \(|S|\) by one. Thus \(X_h\) changes in absolute value by at most \(7/6\). The bounded-differences inequality gives \(\Pr(X_h\ge0)\le\exp(-32m/30625)\). Likewise \(\Pr(|S|<3m/4)\le\exp(-m/200)\). The sum of the latter probability and \((3^n-1)\exp(-32m/30625)\) is less than one under the stated size bound, using \(\log3<2\) and \(64000/30625>2\). One sample has all the claimed properties. A proof aiming at the unrestricted upper bound through this increment must use additional information, for example a property of maximizers or another increment when every direction has large error.

**PROVED ON PAPER.** The same sample can have large error simultaneously on *every* ordinary progression and every further digit fibre carrying at least \(10000(n+1)\) retained sites. For the precise test, index any increasing progression of length \(\ell\) in \([0,3^n)\) by \(0,\ldots,\ell-1\), pad its index set with empty sites to the next ternary power, and fix any subset of the index digits. In the resulting subset \(S'\) of the padded group, \(|S'|\ge10000(n+1)\) implies \(C_h(S')<(5/6)|S'|\) for every nonzero carryless \(h\).

There are at most \(N^3\) distinct indexed progressions for \(N=3^n\), by counting start, step and length and using step one for singletons. There are at most \(4^n\) digit fibres per progression and \(3^n\) shifts to try. Each restricted original set has independent retention on its \(m'\) sites. Restrictions with \(m'<10000(n+1)\) cannot meet the threshold, and every other test fails with probability at most \(\exp[-320000(n+1)/30625]\). Their union has probability at most \(324^n\exp[-320000(n+1)/30625]\). Its sum with the two preceding global failure bounds is below one since \(\log 324=4\log3+\log4<10\) and \(320000/30625>10\). This applies to an adaptively chosen ordinary progression because all tests hold for one sample.

**COMPUTED.** The checker verifies the sharp eight-site example, enumerates boundaries on the nine-site model and checks the exponential gain using integer arithmetic on a punctured product example. [Exact checker](../work/phase39_dual_period_increment.py) · [Transcript](../work/phase39_dual_period_increment.log)
