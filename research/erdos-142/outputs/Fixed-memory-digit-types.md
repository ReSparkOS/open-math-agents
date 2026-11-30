# The cost of fixing all local digit counts

**PROVED ON PAPER.** Fix a nonnegative integer $t$. Write every integer in $[0,b^n)$ as an $n$-digit base-$b$ word, including leading zeros, with $n>t$. An order-$t$ type prescribes the initial $t$ digits and the occurrence count of each consecutive $(t+1)$-digit pattern. Let $C$ contain **all** words of one such type. If its integer values have no nonconstant three-term arithmetic progression, then, uniformly over the radix and over the prescribed counts, as $N=b^n\longrightarrow\infty$,

$$
\log\frac{N}{|C|}\ \ge\
\bigl(\sqrt{2(t+1)}-o(1)\bigr)\sqrt{\log N}.
$$

All logarithms are natural. The same conclusion holds for a progression-free union of $\exp(o(\sqrt{\log N}))$ full types. Prescribing just the pattern counts gives the same result: every possible initial context is the prefix of a used pattern, so there are at most $n$ choices. With $t=0$ this covers every single fixed-composition class, including arbitrary nonuniform frequencies. A set defined by one total-height constraint can comprise many types. The theorem leaves open such unions, selection inside a type, and memory increasing with $N$.

## An integer progression invisible to local counts

**PROVED ON PAPER.** Set $L=t+1$. Choose $s\ge L$ such that $Q=b^s$ satisfies $(2Q-1)b^t<(Q-1)^2$. One can take $s=L$ for every $b\ge4$. For $b=2,3$ take $s=L+1$. In both cases $Q\ge4$ and $b^t\le Q/4$, so the required inequality follows from $2Q^2-7Q+4>0$. Put $d=(Q-1)^2$, $m=s(Q-1)$, and $F=(b^m-1)/d$. The binomial theorem yields $Q^{Q-1}\equiv1\bmod d$. The three integers

$$
F,\quad QF,\quad(2Q-1)F
$$

form an ordinary arithmetic progression. Their length-$m$ words are cyclic rotations of one another: multiplication by $Q$ rotates $s$ digits modulo $b^m-1$, and $Q^2\equiv2Q-1\bmod d$. Each word begins with $t$ zeros by the choice of $s$. Appending $t$ zeros to all three words gives a progression whose members begin and end in $0^t$ and have exactly the same linear $L$-pattern counts. These counts record the cyclic windows on the original length-$m$ words.

Every pattern appears at most $K=s(b^{s-L}+1)$ times in the witness. To see this, the $Q-1$ digits of $F$ in base $Q$ are

$$
0,1,\ldots,Q-3,Q-1 .
$$

Indeed, the sum $\sum_{i=0}^{Q-2}i Q^{Q-2-i}$ is $F-1$, by multiplying by $(Q-1)^2$. The ordinary cycle $0,1,\ldots,Q-1$ gives a permutation of all $s$-digit strings at each of the $s$ possible window alignments. At an alignment across the boundary between $i$ and $i+1$, the window consists of the low digits of $i$ followed by the high digits of $i+1$; the low digits determine the carry, so these data recover $i$. Deleting $Q-2$ introduces only one exceptional transition. Each $L$-pattern has $b^{s-L}$ possible completions to length $s$, giving the bound. For fixed $t$, $K$ is bounded uniformly in the radix.

## Inserting the witness into a prescribed type

**PROVED ON PAPER.** Draw one vertex per $t$-digit string and one directed edge per $L$-digit string from its prefix to its suffix. For $t=0$ there is one vertex. A word is a walk and its pattern counts are the edge multiplicities. If all counts of a nonempty type exceed $K$, subtract the common edge counts of the witness. Every edge remains present, the graph remains strongly connected, and the net degrees at every vertex remain the same because the subtracted walk is closed. An Euler trail for the residual multiplicities starts and ends at the prescribed vertices. It visits $0^t$. Splice in each of the three witness walks at this visit. All three resulting paths have the required type. The integer words have a common prefix and suffix around an equal-length insertion, and their middle blocks are in integer progression. The resulting distinct integers are in progression.

Consequently every progression-free full type has some pattern with count at most $K$. At a fixed radix, taking $\lfloor n/L\rfloor$ disjoint windows in a uniformly random word gives a binomial variable of parameter $b^{-L}$ for a specified pattern. A union bound over the $b^L$ possible rare patterns shows that even the union of *all* progression-free types has density at most

$$
b^L\sum_{i=0}^{K}\binom{\lfloor n/L\rfloor}{i}
           b^{-Li}(1-b^{-L})^{\lfloor n/L\rfloor-i},
$$

with the sum ending at $\lfloor n/L\rfloor$ if needed. This decays exponentially in $n$ at fixed $b,t$.

## Entropy and counting when the radix grows

**PROVED ON PAPER.** Write $D=\log(b^n/|C|)$, $k=b^L$, and $q=b^t$. Let $u_v$ count outgoing edges from context $v$. Given the initial context, the ordered list of outgoing digits used at each vertex determines the word. Thus its size is at most the product of row multinomial coefficients. After division by $b^n$, this bounds its density by the product of the probabilities that uniform $b$-symbol multinomials of lengths $u_v$ equal the prescribed rows. Dropping the extra factor $b^{-t}$ weakens this upper bound.

For $t\ge1$, let $\pi_v=u_v/(n-t)$. Sampling a uniform word of $C$ gives relative entropy $D$ against independent uniform digits. For disjoint $t$-digit windows, the sum of the relative entropies of the window laws against uniform is at most $D$, by marginalization and entropy subadditivity. Split window starts $1,\ldots,n-t$ into $t$ residue classes. Convexity of relative entropy for their pooled law gives

$$
D_{\rm KL}(\pi\Vert U_q)\le \frac{tD}{n-t}.
$$

For $t=0$ the only outgoing count is $n$.

We may restrict to sequences on which $D=O(\sqrt{n\log b})$, since the inequality follows on any subsequence with a diverging ratio. Bounded radices were handled above. A fixed initial state and ordered edge lists give $|C|\le n!$. Thus bounded $n$ and $b\to\infty$, or $n\to\infty$ and $b>n^2$, imply $D/\sqrt{n\log b}\to\infty$. It remains to take $n,b\to\infty$ with $b\le n^2$; here $D=o(n)$.

The only remaining scale is $k=n^{1/2+o(1)}$. First, the rare pattern alone gives $D\ge n/(Lk)-O_t(\log n+1)$, by the disjoint-window binomial bound with the fixed rare pattern of this type. This excludes $k\le n^{1/2-\delta}$ along any subsequence for fixed $\delta>0$. For the other direction the entropy inequality gives total variation $o(1)$ between $\pi$ and uniform, by Pinsker's inequality. Hence a $1-o(1)$ fraction of all contexts have $u_v\ge(n-t)/(2q)$. For a row of length $u$, the largest multinomial atom is at most $2^{-\min(u,\lfloor b/2\rfloor)}$. Indeed retain only the first $j=\min(u,\lfloor b/2\rfloor)$ draws; their largest atom is at most $j!/b^j$, and convolution with the remaining draws cannot increase it. Summing over these contexts yields $D\gg\min(n,k)$. This excludes $k\ge n^{1/2+\delta}$. The same reasoning holds with the single context when $t=0$.

On the remaining scale, $qD/(n-t)\to0$ for every fixed $t$, since $q=k^{t/L}$. Write $\phi(w)=w\log w-w+1$, with $\phi(0)=1$. The identity $\sum_v\phi(q\pi_v)=qD_{\rm KL}(\pi\Vert U_q)$ and nonnegativity of every summand imply **uniformly** that $q\pi_v=1+o(1)$. Thus even the particular context carrying the rare pattern has $u_v=(1+o(1))n/q$. The corresponding binomial atom with count at most $K$ costs at least $u_v/b-O_t(\log n)=(1-o(1))n/k-O_t(\log n)$ in negative log probability.

The other rows contribute the usual multinomial concentration cost. For $u\ge b$ the largest atom is attained at balanced integer counts, by exchanging one draw between any pair whose counts differ by at least two. Stirling's bounds at these counts give negative log probability at least

$$
\frac{b}{2}\log(2\pi\lfloor u/b\rfloor)-\frac{1}{2}\log(2\pi u)-\frac1{12u}.
$$

Here the leading exponential term is at most one because the count distribution has entropy at most $\log b$. On the remaining scale $u_v/b=(1+o(1))n/k$, and $\log(n/k)\sim(\log n)/2$. For $t\ge1$, discarding the single rare-pattern row leaves $(1-o(1))q$ others. For $t=0$, condition on the rare count $j\le K$ in the one row. The remaining $n-j$ draws are uniformly multinomial on $b-1$ symbols, and the same Stirling bound applies. In both cases we have independently accounted for the rare-count cost and the remaining factorial cost, yielding

$$
D\ge(1-o(1))\left(\frac n k+\frac k2\log(n/k)\right)-O_t(\log n)
  \ \ge\ (1-o(1))\sqrt{2n\log(n/k)}-O_t(\log n).
$$

Finally $\log(n/k)\sim\log k=L\log b$, proving the assertion. Multiplying the count by the allowed number of full types gives the union version.

**COMPUTED.** A standard-library checker constructs the rotations and inserts them into a type with a prescribed start and end. At $b=2,t=2$ the initial witness has 62 digits and every three-digit pattern occurs at most eight times; at $b=5,t=2$ it has 374 digits and every three-digit pattern occurs at most three times. The verifier checks the ordinary integer equation before and after insertion for ten radix/memory pairs, and exhausts 28 small multinomial maxima. For both radices 2 and 3 it also enumerates every length-one and length-two type of every applicable order. All these short types are progression-free and the largest has two elements. [Exact integer checks](../work/phase17_weighted_markov.py) · [Recorded results](../work/phase17_weighted_markov.log)
