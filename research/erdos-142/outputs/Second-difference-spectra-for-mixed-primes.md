# Centered differences of a progression-free graph over mixed primes

Let \(p,q\) be distinct odd primes. For \(f:\mathbb F_q\to\mathbb F_p\) write
\[
 D_d f(x)=f(x-d)+f(x+d)-2f(x),\qquad
 S(f)=\{D_d f(x):x\in\mathbb F_q,\ d\ne0\}.
\]
The full graph of \(f\) is progression-free exactly when \(0\notin S(f)\). Let \(\sigma(q,p)\) be the minimum \(|S(f)|\) under this condition, taking the minimum as infinity if there is no such map. Let \(R_q\) be the maximum size of a progression-free subset of the cyclic group \(\mathbb F_q\), and \(\beta_q=q/R_q\).

**PROVED ON PAPER.** Along primes \(q\to\infty\), uniformly over primes \(q/2\le p\le2q\) distinct from \(q\),
\[
 \log\sigma(q,p)=(1+o(1))\log\beta_q.
\]
The lower bound works for every output prime. In particular, constructing graphs with a substantially smaller difference spectrum would construct larger progression-free input sets.

## Extracting an actual cap from a small spectrum

Suppose \(0\notin S=S(f)\), \(s=|S|\), and put \(h=\lceil(p-1)/(4s)\rceil\). For a fixed \(v\in S\), at most \(4(h-1)\) nonzero multipliers \(a\) have \(av\) amongst the nonzero residues represented by integers in \([-2(h-1),2(h-1)]\). Since \(4s(h-1)<p-1\), some \(a\) avoids this interval for every \(v\in S\).

For any cyclic interval \(I\) of \(h\) output values, \(f^{-1}(a^{-1}I)\) is a progression-free input set. Indeed, subtract its starting point from each scaled output. A centered discrepancy of the shifted representatives lies in the avoided interval and cannot equal a member of \(aS\). Averaging over all translates of \(I\) finds one preimage of size at least \(qh/p\). Partitioning the output into such intervals, shortening only the last one, gives a deterministic proper coloring of the input progression hypergraph. Consequently, with \(\chi_q\) the least number of progression-free color classes,
\[
 s\ge\frac{p-1}{4p}\frac{q}{R_q},\qquad \chi_q\le4s+1 .
\]
These two conclusions apply to functions on any finite abelian input group with the same definition of a proper centered row and a progression-free class.

For the converse, let \(R=\chi_q\), and choose an ordinary progression-free integer palette of \(R\) labels in \([0,T)\) with \(T\le R\exp(C\sqrt{\log(2R)})\), from Behrend's construction. Assign one label to each color. If \(p>2(T-1)\), a zero discrepancy modulo \(p\) implies ordinary equality. The three progression-free palette labels would have to agree, contradicting the absence of a proper input progression in one class. All discrepancies lie in \([-2(T-1),2(T-1)]\), hence \(\sigma(q,p)\le4T\). [Behrend's construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

Uniform translates of an extremal cyclic cap cover the input with \(R\le\lceil\beta_q\log q\rceil+1\) colors: the expected number of uncovered points after that many translates is less than one. Assign each point the first translate covering it. A cyclic cap has size at most the ordinary integer Roth number \(r_3(q)\), and at least \(r_3(q)/2\) by retaining the denser half of an ordinary extremizer. The latter half has diameter at most \((q-1)/2\) and hence no new modular row. Raghavan's integer upper bound gives \(\log\beta_q\gg(\log q)^{1/6}/\log\log q\); Behrend's lower bound gives \(\log\beta_q=O(\sqrt{\log q})\). Thus \(T=q^{o(1)}\) and \(\log T\le \log\beta_q+O(\log\log q+\sqrt{\log(2\beta_q\log q)})\). The extraction bound supplies the reverse inequality to within an additive constant, proving the headline. The same domain comparison permits replacing \(\beta_q\) there by \(q/r_3(q)\). [Raghavan's integer estimate, v3](https://arxiv.org/abs/2603.27045v3) · [Behrend's lower bound](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

## An elementary finite obstruction

**PROVED ON PAPER.** If \(q\ge5\), \(p\ge7\) and \(p\ne q\), then \(\sigma(q,p)\ge3\). For each fixed nonzero \(d\), the sum of \(D_df(x)\) over \(x\) vanishes, so it cannot be constant and nonzero. Suppose only \(a,b\ne0\) occur globally, and let \(e_d(x)\) be the indicator for \(b\). The identity
\[
 D_{2d}f(x)=D_df(x-d)+2D_df(x)+D_df(x+d)
\]
implies \(L=e_d(x-d)+2e_d(x)+e_d(x+d)\equiv -3a/(b-a)+e_{2d}(x)\pmod p\). Both values for \(e_{2d}\) occur. The integer \(L\) takes values in \([0,4]\), so they are consecutive even as ordinary integers. The pair \(0,1\) is impossible because some \(e_d(x)=1\); the pair \(3,4\) is impossible because some \(e_d(x)=0\). The remaining pairs are \(1,2\) and \(2,3\), and exchanging the names \(a,b\) interchanges the cases. The ordered pair of residues depends only on \(a,b\); choose their names so that \(L=1+e_{2d}(x)\) as integers for every \(x,d\). Writing \(m_d=\sum_x e_d(x)\), this gives \(m_{2d}=4m_d-q\). A complete orbit under doubling forces \(m_d=q/3\), contradicting the prime \(q\ge5\).

## A mixed separable construction and a neighboring impossibility

For \(f(x_1,\ldots,x_d)=\sum_i f_i(x_i)\) the exact criterion is that \(0\notin S_i=S(f_i)\) for every \(i\), and that no choice from \(S_i\cup\{0\}\), with at least one nonzero choice, sums to zero. The component rows can be chosen independently. In particular two inputs require \(S_1\cap(-S_2)=\varnothing\).

**COMPUTED.** There is a full progression-free graph \(\mathbb F_5\times\mathbb F_7\longrightarrow\mathbb F_{11}\) with scalar values containing progressions. Take \(f(x,y)=a_x+8b_y\bmod11\), with
\[
 a=(0,5,0,7,7),\qquad b=(0,1,0,1,1,-1,0).
\]
The two local spectra are \(\{1,2,4,7\}\) and \(\{2,3,5,6,8\}\), with no opposite pair. The scalar image contains the proper progression \(8,0,3\bmod 11\). An independent check evaluates all 1,190 ordered proper input rows.

**COMPUTED.** There is no separable full progression-free scalar graph \(\mathbb F_7^2\to\mathbb F_{11}\). Each local spectrum has at least five elements. At size five there is only one orbit under nonzero output scaling, represented by \(\{-2,-1,1,2,3\}\). Every pair of its dilates has an opposite pair. If either spectrum is larger, their sizes already sum to more than ten. These calculations concern separable functions.

| Input \(q\) | Output \(p\) | Exact minimum spectrum | Optimal spectra up to scaling |
|---|---|---:|---:|
| 5 | 7 | 4 | 2 |
| 5 | 11 | 4 | 2 |
| 5 | 13 | 4 | 1 |
| 5 | 17 | 4 | 1 |
| 7 | 11 | 5 | 1 |
| 7 | 13 | 5 | 1 |
| 11 | 7 | 6 | 1 |
| 11 | 13 | 8 | 1 |

The search enumerates candidate spectra up to scaling and lists the possible cyclic words \(D_1f(x)\) in each one. Each larger \(D_df(x)\) is the sum of \(D_1 f\) along the centered interval of length \(2d-1\), with triangular weights \(1,2,\ldots,d,\ldots,2,1\). This prunes only impossible prefixes. A cyclic word \(\delta\) of sum zero has one antiderivative \(f\) modulo constants: summing once gives slopes, whose additive constant is uniquely chosen to give slope sum zero since \(q\ne p\); summing again gives \(f\). At each accepted leaf the checker evaluates all physical centered rows directly. For all four \(q=5\) entries and the \(7\to11\) result, the independent checker also enumerates the original function tables, normalizing two unequal function values at inputs 0 and 1 to 0 and 1. [Spectrum enumeration](../work/phase32_spectrum_search.py) · [Search transcript](../work/phase32_spectrum_search.log) · [Independent graph referee](../work/phase32_spectrum_referee.py) · [Referee transcript](../work/phase32_spectrum_referee.log)

## Distinct large primes with an arithmetic progression in the labels

**PROVED ON PAPER.** The joint squared-norm scalar graph works over unequal input primes \(q_i\in[p/2,2p]\), with the same rate \(d=(\log_2p)/(8\log_2 3)-O(\log\log p)\). Choose the digit width from \(\max_iq_i\) and replace the half-interval test in coordinate \(i\) by \(\lfloor2x_i/q_i\rfloor\). The output bound and carry argument are unchanged: the half bit lifts the input equality separately modulo its own \(q_i\), the lower three residual digits add without carry, and the squared counter forces every remaining ordinary digit step to vanish. The proof allows distinct \(q_i\)'s whenever these primes are available.

Let \(B\) be the radix and \(R=3^4\). In one coordinate the three inputs \(0,1,B+1\) give no set bits and squared counters \(0,1,2\), once \(B+1<q_i/2\) and \(B/2>1\). With all other coordinates zero, the scalar image contains \(0,R^d,2R^d\). **COMPUTED.** For \(q_1=4294967279,\ q_2=4294967231,\ p=4294967291\) the bound on twice the output plus one is \(2976391089<p\), and these three output values are \(0,6561,13122\). [Full formula and proof](Explicit-logarithmic-scalar-graph.md) · [Mixed-prime checker](../work/phase32_spectrum_referee.py)
