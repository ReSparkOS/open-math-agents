# A square-root transition for adaptive progressions in near-extremal integer caps

**PROVED ON PAPER.** Write $\alpha_*=r_3(N)/N$ and $L=\log(1/\alpha_*)$. For every sufficiently large $N$ there is an ordinary progression-free $A\subset[0,N)$ with density $\alpha$ satisfying all three conclusions below. Constants are absolute.

1. $0\le\log(1/\alpha)-L=O(\sqrt L)$.
2. Every ordinary progression $P\subset[0,N)$ of length at least
   \[
      m_0=\sqrt{N/\alpha_*}\exp(O(\sqrt L))
   \]
   has density $(1+O(1/\log N))\alpha$. One value of $m_0$ works simultaneously for all positions and common differences, including choices made after seeing $A$.
3. There is an ordinary progression of length between $\lfloor\sqrt N/100\rfloor$ and $2\lfloor\sqrt N/100\rfloor$ with density at least $3\alpha/2$. One can recover such a progression from $A$ alone by checking the indicated lengths and directions.

Thus the same sets admit and exclude a fixed multiplicative increment at lengths with the same exponent $1/2$ in $N$. The subpower gap between the two lengths is genuine in the conclusions. The earlier $N^{2/3+o(1)}$ construction retains a constant fraction of the maximum cardinality. Here the allowable cardinality loss is $\exp(O(\sqrt L))$, and the leading logarithmic inverse density is preserved. [Earlier near-maximizer result](Independent-interval-schedules-on-near-extremal-caps.md)

### One rotation controls every tested direction

Let $2N<p<4N$ be prime. Write $|h|_p=\min_{k\in\mathbb Z}|h-kp|$. For $s\ne0$ define
\[
 U(s)=\frac p4\sum_{h=1}^{p-1}\frac1{|h|_p\,|sh|_p}.
\]
For any arc $I$ of $q$ consecutive residues modulo $p$ and any run $x,x+s,\ldots,x+(m-1)s$, its number of visits to $I$ differs from $mq/p$ by at most $U(s)$. Expand both interval indicators in the finite Fourier basis. A nonzero-frequency geometric sum has modulus at most $1/|\sin(\pi h/p)|\le p/(2|h|_p)$, giving the bound by Fourier inversion. The mean of $U(s)$ over $s\ne0$ is exactly $pH_{(p-1)/2}^2/(p-1)$, where $H_j$ is a harmonic number. In particular for any list of $K$ nonzero directions one can choose $a\ne0$ such that every listed $s$ has $U(as)\le O(K\log^2 p)$. This follows by bounding their **sum** at one dilation. Translates and lengths incur no extra factor.

### Cap fibres and parameter choices

We use the established estimates $\log\log N=o(\sqrt L)$ and $L=O(\sqrt{\log N})$. The first follows from the positive logarithmic power of Kelley and Meka. The second and the lower bounds on short caps below follow from the classical Behrend construction. [Kelley–Meka](https://arxiv.org/abs/2302.05537) · [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290)

Choose $M=\lceil\exp(L+K_0\sqrt L)\rceil$ with sufficiently large absolute $K_0$, and $Q=\lfloor N/M\rfloor$. Take a cap $C$ in $[0,\lfloor M/2\rfloor)$, so it also avoids proper modular progressions in $\mathbb Z/M$. Behrend gives $|C|/M\ge\exp(-C_0\sqrt{\log M})$ for an absolute $C_0$. Intersect an integer maximum set in $[0,N)$ with a partition into intervals of length at most $\lfloor Q/2\rfloor$. Translate the largest part into $[0,\lfloor Q/2\rfloor)$, obtaining a modular cap $T\subset\mathbb Z/Q$ with $\beta=|T|/Q\ge\alpha_*/7$ for large $N$. Choosing $K_0>2C_0+2$ gives $\beta|C|\ge\exp(c\sqrt L)\gg(\log N)^4$.

Independently choose a uniform translate $T+v_j$ modulo $Q$ for every $j\in C$. The union $F$ of the physical sites $j+Mu$, with $u$ the ordinary representative of a member of $T+v_j$, lies in $[0,MQ)$. A progression in $F$ must have constant tag modulo $M$; the resulting three quotients form a progression in one translate of $T$. Since $p>2N$, $F$ is also a cap modulo $p$.

Fix $m_0=\lceil\sqrt{NM}(\log(4N))^2\rceil$. Choose $a$ by the rotation lemma for $d=1,\ldots,\lfloor(N-1)/(m_0-1)\rfloor$, and include $M$ as one additional direction. Set
\[
       A=\{x\in[0,N): Ma x\bmod p\in F\}.
\]
This is an ordinary cap since multiplication by $Ma$ is invertible modulo $p$.

### Uniformity simultaneous over all long progressions

Take any ordinary test progression of length $m\ge m_0$. Reverse it if necessary so its step $d$ is positive. Its sites visiting the $j$-th prospective fibre are characterized by $a x\bmod p\in M^{-1}j+[0,Q)$. Hence each fibre receives
\[
 n_j=\frac{mQ}p+O\!\left((N/m_0+1)\log^2p\right)
      =\frac{mQ}p\bigl(1+O((\log N)^{-2})\bigr)
\]
visits, independently of $j$, the starting location and the test length. This uses $Q/p\asymp1/M$. The number $Z_j$ retained from an active fibre has mean $\beta n_j$ and lies in $[0,n_j]$. The variables $Z_j$ are independent across $j\in C$. Normalize by $b_P=\max_{j\in C} n_j$: the sum of the independent $[0,1]$ variables then has mean comparable to $\beta |C|$. The bounded-variable Chernoff inequality at relative tolerance $1/\log N$ gives failure probability $2\exp[-c\beta |C|/(\log N)^2]$. For completeness the usual exponential-moment argument applies because $\exp(s z)\le1+z(\exp(s)-1)$ for $0\le z\le1$, with either sign of $s$. Fewer than $N^3$ tests are possible. Their union, including $[0,N)$, has failure probability tending to zero.

All surviving tests have density $(1+O(1/\log N))\beta |C|Q/p$. The global test supplies the same comparison for $\alpha$. In particular $\alpha\ge c\alpha_*|C|/M\ge \alpha_*\exp(-O(\sqrt L))$, and $\alpha\le\alpha_*$ since $A$ is a cap. These calculations establish the first two conclusions.

### Where the adaptive gain reappears

Set $D=\lfloor\sqrt N\rfloor$ and $k=\lfloor D/100\rfloor$. Pigeonholing $0,Ma,\ldots,DMa$ in $D$ equal subintervals of the unit circle gives some $1\le d\le D$ with $|Mad|_p\le p/D$. Every residue class of $[0,N)$ modulo $d$ contains at least $D$ sites. Partition each such class into successive progressions of lengths from $k$ to $2k$. Whenever one meets $A$, its entire image under $x\mapsto Ma x$ lies in $[0,N)$ thickened by $2kp/D$ on each side inside the prime cycle. This is one arc of cardinality at most $N+4kp/D+2$.

The extra direction $M$ in the rotation choice gives $U(Ma)=O((N/m_0+1)\log^2p)=o(N)$. The number of sites from $[0,N)$ visiting this enlarged arc is therefore at most $(N/p+4k/D+o(1))N\le (0.54+o(1))N<2N/3$. The windows meeting $A$ cover all of $A$, so one of them has density at least $3\alpha/2$. This gain uses the actual restricted input and an ordinary integer progression.

The construction reduces an unrestricted upper-bound question, at leading logarithmic scale, to inputs flat on all the long progressions above. It supplies no improved numerical upper bound on $r_3(N)$, and it does not assert that every near-maximizer has the shorter-window increment.

**COMPUTED.** An independent integer/rational replay exhausts all rotations, starts, arc widths and run lengths for four small primes. A separate $N=59$ test checks cap preservation for all 512 independent translations and their exact mean counts on each of 1,087 ordinary windows. Those finite examples test the identities; the asymptotic conclusions follow from the proof. [Checker](../work/phase39_window_rotation.py) · [Transcript](../work/phase39_window_rotation.log)

