# What whole-interval packing can detect about arithmetic progressions

The packing theorem previously proved for Erdős #142 bounds the number of copies of a box inside a progression-free set. Could a sufficiently large set be forced to violate one of those numerical bounds? The following construction answers the question for a single ambient interval, even when the choice of steps can depend on the set.

## The construction

Let $X_A(h_1,\ldots,h_r)$ be the number of integers $b$ for which $b+\sum_{i\in I}h_i$ belongs to $A$ for every subset $I$ of $\{1,\ldots,r\}$. The steps are positive integers and may repeat.

**Theorem.** Write $p=2^{-192}$. For every sufficiently large $N$ there exists $A\subseteq\{0,\ldots,N-1\}$ of size at least $pN/2$ such that, simultaneously for every $r\ge1$ and every choice of steps,

$$
3^r X_A(h_1,\ldots,h_r)\le N.
$$

One may also require $A$ to contain at least $\tfrac12 p^3\lfloor N/3\rfloor$ pairwise disjoint three-term arithmetic progressions.

The original numerical bound has the larger right-hand side $N+\sum h_i$. Even its stronger version above permits fixed positive density. In particular, the whole-interval inequalities alone cannot give the conclusion $r_3(N)=o(N)$ of Roth's theorem. Hypotheses about actual collisions, restrictions to smaller intervals or arithmetic progressions, and the separate variance bound are outside this assertion. The constant was chosen to simplify the proof. [Roth, *On Certain Sets of Integers*](https://doi.org/10.1112/jlms/s1-28.1.104)

## The deterministic step

For a nonempty set $S$ of $R$ step labels let $H(S)$ be its set of distinct subset sums. A subfamily $D$ is independent here when it has $2^{|D|}$ distinct subset sums. Labels distinguish even steps of the same value.

**Compression lemma.** There exist $\varnothing\ne D\subseteq U\subseteq S$, with $d=|D|$, such that $D$ is independent, every step in $U$ belongs to $H(D)-H(D)$, and

$$
16|H(U)|\ge R(d+1).
$$

To see this, remove a largest independent subfamily of the remaining labels, repeating until none remain. At a stage with remainder $U$ and removed family $D$, maximality gives the difference representation. Indeed, a step outside $D$ which lies outside $H(D)-H(D)$ could be added to $D$ while doubling the number of subset sums. A step in $D$ is already a difference with zero. Positivity guarantees $d\ge1$ as long as labels remain.

Deleting $D$ reduces the number of distinct subset sums by at least $2^d-1$. This follows from $H(U)=H(D)+H(U\setminus D)$ and the elementary integer inequality $|V+W|\ge|V|+|W|-1$ for nonempty finite sets. The ranks $d$ do not increase. If the claimed size inequality failed at every stage, the first stage of rank $d$ would have fewer than $R(d+1)/16$ sums. All stages of that rank together could then remove fewer than $R d(d+1)/(16(2^d-1))$ labels. Summing these bounds cannot account for the original $R$ labels, since

$$
\sum_{d\ge1}\frac{d(d+1)}{2^d-1}
\le 2\sum_{d\ge1}\frac{d(d+1)}{2^d}=16.
$$

The [Lean proof of compression](CubeCompression.lean) checks this lemma for arbitrary repeated positive steps. The probabilistic argument below is a written proof.

## Large dimensions

Choose $A$ by including each point independently with probability $p$. Put $R=\lceil(\log_2 N)/8\rceil$. A cube in $A$ of dimension at least $R$ contains one of dimension exactly $R$, by retaining any $R$ of its steps. Apply the compression lemma to the retained labels.

For fixed $1\le d,\ell\le R$, a translated witness with $d$ basis steps and $\ell$ selected steps can be specified by a start, an ordered list of basis values, and an ordered list of $\ell$ differences. There are at most $N^{d+1}(4^d)^\ell$ choices. Indeed, a cube in the interval has all steps less than $N$, and $|H(D)-H(D)|\le4^d$. Retain only descriptions with at least $R(d+1)/16$ distinct sites and with all sites in the interval. Each such witness occurs with probability at most $p^{R(d+1)/16}$. Thus the probability of any cube of dimension at least $R$ is bounded by

$$
\sum_{d=1}^R\sum_{\ell=1}^R N^{d+1}4^{d\ell}p^{R(d+1)/16}
\le R^2\,2^{-6R}.
$$

For the last inequality, use $N\le2^{8R}$ and $p=2^{-192}$. Each summand is at most $2^{-(2d+4)R}$. This estimate allows repeated steps and coincident subset sums.

## Small dimensions

Fix $1\le r<R$ and any steps capable of fitting in the interval. Their cube $H$ has at least $r+1$ sites, since the successive partial sums of positive steps strictly increase. Two translates can intersect only if their starting points differ by a member of $H-H$, which has at most $3^r$ elements by the signed-digit representation.

If $X_A>N/3^r$, greedily select a translate and remove all translates meeting it. This yields at least $t=\lceil N/9^r\rceil$ disjoint translates in $A$. For each specified family of $t$ disjoint translates the probability is at most $p^{(r+1)t}$. There are at most $\binom Nt$ possible families of starting points. Hence

$$
\Pr[X_A>N/3^r]\le (eN p^{r+1}/t)^t\le (e\,9^r p^{r+1})^t\le 2^{-t}.
$$

Here $9^r\le\sqrt{N}$ by the choice of $R$. A union bound over all small dimensions and steps gives a failure probability at most $R N^R 2^{-\sqrt N}$, which tends to zero.

Finally, $|A|$ is binomial with mean $pN$. The number of fully occupied disjoint triples $\{3j,3j+1,3j+2\}$ is binomial with mean $p^3\lfloor N/3\rfloor$. Each exceeds or equals half its mean with probability tending to one, for example by Chebyshev's inequality. Intersect these two events with the large- and small-dimension conclusions to prove the theorem.

The same sets pass the whole-interval counts for all lengths $k\ge3$ simultaneously. A box allowing digits $0,\ldots,k-2$ is a binary cube with each step repeated $k-2$ times. Its count is therefore at most $N/3^{(k-2)r}\le N/k^r$.

## Checking many smaller arithmetic progressions

Fix $0<\eta\le1$. One can require the stronger inequality on every arithmetic progression of length $M\ge N^\eta$ inside the ambient interval. On each such progression we identify its sites, in order, with $\{0,\ldots,M-1\}$ and use $M$ on the right. The density constant can depend on $\eta$.

Indeed, choose $p_\eta=2^{-(192+256/\eta)}$. The restriction of our random set to each fixed progression again has independent entries. In the large-dimension proof applied with $M$ and $R_M=\lceil(\log_2 M)/8\rceil$, the extra exponent in $p_\eta$ supplies a factor at most $2^{-32R_M/\eta}\le M^{-4/\eta}$. The previous bound $R_M^2 2^{-6R_M}$ is at most one. The small-dimension failure probability $R_M M^{R_M}2^{-\sqrt M}$ is also at most $M^{-4/\eta}$ for all large $M$. There are at most $N^3$ choices of progression start, positive step and length, so the total failure probability is at most $2N^3N^{-4}$. The size and disjoint-triple estimates still hold with $p_\eta$. For example, $\eta=1/2$ tests every progression of length at least $\sqrt N$.

There is also a tradeoff at smaller scales. Take $L=\lceil\exp((\log N)^{2/3})\rceil$ and use $\eta_N=\log L/\log N$ in the choice of $p_\eta$. The resulting set can have size at least $N\exp(-C(\log N)^{1/3})$ for an absolute $C$, while passing every normalized count on every progression of length at least $L$. To check uniformity, the large-dimension error for each such progression is still at most $N^{-4}$. The logarithm of the small-dimension error is bounded by $O((\log N)^2)-(\log 2)\sqrt L$, which is less than $-4\log N$ for all sufficiently large $N$. Finally $Np_{\eta_N}^3$ tends to infinity, so the binomial estimates still apply. This size exceeds $N\exp(-c\sqrt{\log N})$ for every fixed $c>0$ and sufficiently large $N$.

At length three the situation changes. Normalize an occupied three-term progression to $\{0,1,2\}$. Its two pairs at step one already violate the original bound $3\cdot2\le3+1$. These results leave open how much the counts enforce between that microscopic scale and the scales covered by the construction.

## An explicit sixteen-site example

On $\{0,\ldots,15\}$ consider $A=\{1,2,4,6,7,9,13,14,15\}$. It has nine points. The true progression-free maximum on the interval is eight. The set nevertheless passes $3^r X_A\le16$ for every dimension and every choice of positive steps. Each step has at most five starting points. Each pair of steps has at most one. A third positive step requires two different starts for the first two steps and therefore gives no cube. The progression $2,4,6$ is visible directly. [Lean proof of the example and the maximum](SixteenPointTest.lean)

## What the exact overlap retains

Fix $k\ge3$ and a positive step $h$. Let $B$ contain all starting points of length-$(k-1)$ runs at step $h$ in $A$. Write $T_{k,h}$ for the number of length-$k$ runs at the same step. Then

$$
\left|\bigcup_{j=0}^{k-1}(B+jh)\right|+(k-1)T_{k,h}= k|B|.
$$

To prove it, add the shifted sets one at a time. When adding $B+jh$ for $1\le j\le k-1$, its intersection with all earlier shifts has size exactly $T_{k,h}$. In fact, if $b+jh=c+ih$ with $i<j$ and $b,c\in B$, then $c=b+(j-i)h$. The two runs cover all the first $k$ positions from $b$, so $b$ starts a length-$k$ run. Conversely, when $b$ starts a length-$k$ run, $b+h\in B$ and the earlier shift at $j-1$ contains $b+jh$.

For $k=3$ each progression accounts for precisely two units of overlap. The identity isolates the information lost by replacing the union with an interval containing it. Obtaining a new upper bound for $r_3(N)$ through this identity would require an independent way to bound the total overlap from below in every sufficiently large set. [Lean proof of the overlap identity](ProgressionOverlap.lean)
