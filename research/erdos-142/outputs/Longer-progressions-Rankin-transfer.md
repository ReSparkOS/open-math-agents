# A planar height in the outer step of Rankin's construction

**PROVED ON PAPER.** For every fixed $k\in\{5,6,7,8\}$, a measurable planar block of area at least $\theta$ with $0<\theta<1$ with a bounded measurable EHPS midpoint height gives

$$
 \limsup_{N\to\infty}
 \frac{\log_2(N/r_k(N))}{(\log_2N)^{1/3}}
 \ \le\ C(\theta):=6\left(\tfrac12\log_2(1/\theta)\right)^{1/3}.
$$

Here $r_k(N)$ counts an ordinary subset of the integer interval $[1,N]$ with no nonconstant arithmetic progression of length $k$. The EHPS block gives $C(7/24)=5.76881417\ldots$ by a limit over its trim. The project's fixed witness gives $C(0.2989257505675837)=5.73018986\ldots$. The general longer-progression improvement using a planar block was announced by Hunter in 2024. Below is an explicit transfer that uses only the bounded height and its row inequality. It gives no matching upper bound and does not compare with an unspecified constant in Hunter's separate large-$k$ construction.

## The finite transfer

**PROVED ON PAPER.** Write $\mathbb T=\mathbb R/\mathbb Z$, and interpret torus distances by nearest lattice point. Suppose that $T\subset\mathbb T^2$ has Haar area at least $\theta$. Assume $0\le H\le B$ on $T$. On each ordinary torus three-term row of difference $v$ inside $T$, it suffices to have

$$
 H(x_0)-2H(x_1)+H(x_2)\ \ge\ \|2v\|_{\mathbb T^2}^2.
$$

EHPS give the stronger squared ordinary distance between the representatives of the two endpoints. More generally, assume for some fixed row length $s\le k$, real vector $(a_j)_{0\le j<s}$ of sum zero, and nonempty finite $E\subset\mathbb N_{>0}$ that on every torus $s$-term row of difference $v$ in $T$,

$$
 \textstyle\sum_{j<s} a_j H(x_j)\ \ge\ \min_{e\in E}\|ev\|_{\mathbb T^2}^2.
 \tag{1}
$$

Take $\ell=\operatorname{lcm}(E)$ and $A_+=\sum_j\max(a_j,0)>0$. For even $d\ge2$, integer $q\ge2$ with $q^d>\ell N$, and $M=q^2$, one has

$$
 \frac{r_k(N)}N
 \ \ge\ c_{\theta,B,\ell,A_+}\,d^{-4}\theta^{d/2}
       \frac{r_{k,2}(M)}{M} \qquad (k\ge4,\ s\le k).
 \tag{2}
$$

In this statement $r_{k,2}(M)$ forbids every nonconstant length-$k$ sequence in $[1,M]$ given by a polynomial of degree at most two. Its values may repeat. The exact forbidden object is important for the radius argument.

**Proof.** Put $b=d/2$, $\eta=\theta/(16d)$. Drop from $T$ sites where a scalar coordinate of $\ell x\bmod1$, represented in $[0,1)$, lies outside $(\eta,1-\eta)$. The removed area is at most $4\eta$, since multiplication by $\ell$ preserves Haar measure. The remaining product $U$ of $b$ copies has measure at least $\theta^b(1-1/(4d))^b\ge(7/8)\theta^b$. Take the fixed slope

$$
 \beta=(q^{-1},q^{-2},\ldots,q^{-d})\in\mathbb T^d.
$$

For every $1\le m<q^d$, $\|m\beta\|_\infty\ge1/q$. Indeed the first coordinate denominator $q^j$ failing to divide $m$ gives a nonzero residue modulo $q$ divided by $q$. Primality of $q$ is unnecessary.

Choose an independent Haar translate $\alpha\in\mathbb T^d$. For $x=j\beta+\alpha\in U$, write
$$
 F(x)=\textstyle\sum_{i=1}^{b}H(x^{(i)}),\qquad
 V(x)=\{\ell x\}\in[0,1)^d,\qquad R(x)=\|V(x)\|_2^2 .
$$
Let $w=\min(1,\eta^2/(4\ell^2 A_+))$ and $S\subset[1,M]$ attain $r_{k,2}(M)$. Impose two further tests with independent uniform real offsets $\lambda\in[-1,bB]$, $u\in[-2,d]$:

$$
 0<F(x)-\lambda<w,\qquad
 R(x)-u\in\bigcup_{a\in S}
                 (a/M,\ a/M+1/(16M)).
$$

Given any $x\in U$, the first offset succeeds with probability $w/(bB+1)$. The second has probability $|S|/(16M(d+2))$ since its intervals are disjoint and entirely within the available offset range. Applying linearity of expectation to $j=1,\dots,N$ gives the claimed density for some offsets, since $w\gg_{\theta,\ell,A_+}d^{-2}$.

For **every** choice of offsets, the selected integers are $k$-AP-free. Suppose a row has positive integer step $D$. Apply (1) to the first $s$ sites in each planar block and sum. The first test and the zero sum of the $a_j$ give a pooled upper bound $A_+ w$. Every summand on the right of (1) is nonnegative. In each block some $e\in E$ therefore gives distance at most $\sqrt{A_+w}$, so $\ell D\beta$ admits a coordinatewise signed representative $v$ with $\|v\|_\infty\le\ell\sqrt{A_+ w}\le\eta/2$. This is one fixed step for the entire row. Every coordinate of every $V(x_j)$ lies in $(\eta,1-\eta)$, so adding $v$ cannot cross a modular seam. Thus $V(x_j)=V(x_0)+jv$ for $0\le j<k$. Consequently $R_j=R(x_j)$ is a real quadratic sequence.

For the shell labels write $M(R_j-u)=a_j'+e_j$, $a_j'\in S,\ 0<e_j<1/16$. Each entry of the third finite difference $\Delta^3 a'$ is an integer of absolute value at most $8/16<1$. All are zero. The labels therefore agree with a polynomial of degree at most two by the elementary finite-difference interpolation formula. They must be constant by the choice of $S$. Now all $R_j$ lie in one interval of width $1/(16M)$. But the first three obey

$$
 2\|v\|_2^2=R_0-2R_1+R_2<2/(16M).
$$

Since $1\le \ell D<q^d$, the radix lemma gives $\|v\|_\infty\ge1/q$. This contradicts $M=q^2$ and proves (2).

## Coefficients and scope

**PROVED ON PAPER.** At length four the shell-label set can contain at most one integer: for distinct labels $x,y$, the values $(x,y,y,x)$ occur at $j=0,1,2,3$ in the nonconstant quadratic $y+(x-y)(j-1)(j-2)/2$. Thus the degree-two label construction gives no extra choice of shells for $k=4$. O'Bryant explicitly allows repeated polynomial values (p. 3).

**PROVED ON PAPER.** For $5\le k\le8$, O'Bryant's Proposition 1 with $D=2$ gives $r_{k,2}(M)/M\gg_k(\log_2 M)^{1/4}2^{-4\sqrt{\log_2 M}}$. Write $a=\tfrac12\log_2(1/\theta)$, $L=\log_2 N$. Choose $d$ the nearest even integer to $2a^{-2/3}L^{1/3}$ and $q=1+\lfloor(\ell N)^{1/d}\rfloor$. Then $\log_2 M=2L/d+O(1/d)+o(1)$. The two main costs in (2) sum to $ad+4\sqrt{2L/d}$, whose minimum is $6a^{1/3}L^{1/3}$. Rounding $d$ changes the optimum by $O(1)$, by Taylor's theorem at its stationary point. For a *fixed* block, (2) even gives the lower bound $r_k(N)\gg_{T,k}N(\log_2N)^{-7/6}2^{-C(\theta)(\log_2N)^{1/3}}$. For the EHPS family, apply (2) separately to each fixed trim and then take the supremum of available areas to get the stated limsup. This does not require uniform height caps over the trims.

| Input | Ratio to O'Bryant's coefficient 6 | Coefficient |
|---|---:|---:|
| Classical carry-free area $1/4$ | $1$ | $6$ |
| Hunter's explicit public announcement | $0.99$ | $5.94$ |
| EHPS area tending to $7/24$, by (2) | $0.961469028859\ldots$ | $5.768814173154\ldots$ |
| Fixed project witness with $\theta=0.2989257505675837$, by (2) | $0.955031643449\ldots$ | $5.730189860699\ldots$ |

**PROVED ON PAPER.** In particular the bound with explicit coefficient $5.730190$ and no prefactor holds for all sufficiently large $N$ simultaneously for $5\le k\le8$. The outermost step handles degree-one rows of integers. The cap of radius labels must exclude degree-two progressions and cannot be replaced freely by a cap for ordinary three-term progressions. The project and EHPS area improvements apply to the same outer step and must not be multiplied. For board 0311's four-row hypothesis, (1) holds with $E=\{1,2,3\}$, $\ell=6$, $A_+=2$. It applies to $k=5,6,7,8$ verbatim. Similarly a longer row inequality of the precise form (1) suffices whenever $s\le k$. Merely lacking a genuinely longer progression in one fixed finite grid supplies no bounded continuum height of this kind. No need for a polynomial field formula for $H$ along rows: it is $R$, computed *after* rectification, that must be quadratic.

**Local input.** The project floor is the exact rational $2989257505675837/10^{16}$. The area calculation is in [HorizonGateMass.lean](../outputs/HorizonGateMass.lean). The height conclusion is provided by [ConvexPatchTransfer.admissible](../outputs/ConvexPatchTransfer.lean) on [HorizonGateHeadline.geometry](../outputs/HorizonGateHeadline.lean), with the preceding stage composed as in [IteratedConvexPatch.lean](../outputs/IteratedConvexPatch.lean). The existing Lean result for integer three-term sets cannot by itself imply (2). The longer-row transfer here is a paper proof.

## What the original sources establish

- **PROVED IN THE CITED PAPER.** O'Bryant's Corollary 1, p. 2, gives the interval $r_k$ bound with $n=\lceil\log_2 k\rceil$, exponent coefficient $n2^{(n-1)/2}$ and prefactor $(\log_2 N)^{1/(2n)}$. Theorem 1, p. 3, handles degree up to $D$ with $n=\lceil\log_2(k/D)\rceil$ and coefficient $n2^{(n-1)/2}D^{(n-1)/n}$ in the range used here. Propositions 1–2, p. 11, give the terminal coefficient $\sqrt{8D}$ and the degree-doubling recurrence with multiplier $2^{-dD}$ and inner length a constant times $N^{2/d}/\sqrt d$. Equation (2) replaces the outer recurrence at leading exponential scale; its polynomial loss and inner length differ. [O'Bryant, *Sets of integers that do not contain long arithmetic progressions*](https://arxiv.org/pdf/0811.3057).
- **PUBLISHED STATEMENT AND AUTHOR ANNOUNCEMENT, L6.** Hunter's §5.2 gives a uniform relative improvement $1-\eta$ for some absolute $\eta>0$ and all $k\ge3$, using the planar block in the final bootstrapping stage. On July 25, 2024, his reply to Elkin on Kalai's post specifies $0.99$ times O'Bryant's leading coefficient at unchanged exponent $1/\lceil\log_2 k\rceil$. The reply separately describes an $O(c_k/k^{1/5})$ method and an alternative proof for $k\ge7$; neither the comment nor §5.2 supplies its numerical coefficient at $7$ or $8$. These sources establish prior announcement of the method and prevent an inference of mathematical priority from the explicit comparison. The 2024 British Combinatorial Conference abstract independently records the Rankin improvement without constants. [Hunter, §5.2](https://arxiv.org/html/2401.16106v3#S5.SS2) · [Hunter's own July 25 reply](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/) · [Conference abstracts, p. 34](https://webspace.maths.qmul.ac.uk/felix.fischer/bcc/abstracts.pdf#page=34).
- **PROVED IN THE CITED PAPER, L1.** Hambardzumyan, Pitassi, Sherif, Shirley and Shraibman's Theorem 1 is a number-on-forehead communication result for ExactlyN. Corollary 2 yields corner-free subsets of $[N]^{k-1}$. Open Problem 4 explicitly asks for an interval $k$-AP-free construction improving with every increase in $k$. Its $c_k$ from Theorem 1 therefore supplies no competing coefficient for (2). [Theorem 1 and Corollary 2](https://arxiv.org/html/2309.06554v1#S1.SS3) · [Open Problem 4](https://arxiv.org/html/2309.06554v1#S5).
- **PROVED IN THE CITED PAPER.** EHPS Proposition 2.2 proves the ordinary squared-chord bound on measurable blocks with area tending to $7/24$. Its integer Theorem 1.1 concerns $r_3$. [EHPS, Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2).
- **PROVED IN THE CITED PAPER, L4.** Fox and Hunter's Theorems 1–2 give a superexponential three-color van der Waerden lower bound and, for $r\ge(\log k)^{3/\varepsilon}$, $w(k;r)\ge r^{(1-\varepsilon)k\log k}$ for sufficiently large $k$. After Theorem 2 the authors specify the needed input for a constant-factor exponent gain when $r\le k^{O(1)}$: density $1/r$ inside intervals of length $r^{(1+\Omega(1))k\log k}$ with no $k$-AP. Their Theorem 5 is the reduction. A fixed-$k$ transfer does not prove this joint growing-$k,r$ assertion. [Fox–Hunter, Theorems 1–2 and the stated bottleneck](https://arxiv.org/html/2606.02541v1#S1) · [Theorem 5](https://arxiv.org/html/2606.02541v1#S5).

**PROVED ON PAPER.** For each *fixed* $5\le k\le8$, the elementary random-translate covering argument described by Fox–Hunter does give
$$
 \liminf_{r\to\infty}\frac{\log_2 w(k;r)}{(\log_2 r)^3}
 \ \ge\ 1/C(\theta)^3=\frac1{108\log_2(1/\theta)}.
$$
Indeed $O(\alpha^{-1}\log N)$ integer translates of a $k$-AP-free interval set of density $\alpha$ cover $[1,N]$ for a suitable choice of translates. Assign each site its first covering translate. The $\log N$ factor changes $\log_2 r$ by $O(\log\log N)$. With the project witness this coefficient is $0.005314873893\ldots$, compared with $0.005208832011\ldots$ for the EHPS area by the same argument. This is a direct fixed-$k$ consequence and leaves the bottleneck in Theorem 2 open.

**COMPUTED, exact rational inequalities.** Run [phase55_rankin_constants.py](../work/phase55_rankin_constants.py) with Python 3. It bounds the positive logarithm series with a rational geometric tail and verifies 5.7688141731546 < C(7/24) < 5.7688141731548 and 5.7301898606992 < C(θ_W) < 5.7301898606995. The program checks the numerical enclosures; the proof of (2) is above.
