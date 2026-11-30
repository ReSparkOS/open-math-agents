# The exact density for two forbidden three-term progression spacings

**PROVED ON PAPER.** Given two positive integers, let \(\mu\) be the largest upper density of a set of integers containing no three-term arithmetic progression with either prescribed spacing. Divide both spacings by their gcd. If neither normalized spacing is divisible by 3, then \(\mu=2/3\). Otherwise call the normalized spacings \(a,b\), where \(3\mid b\), and write \(s=3-(a\bmod 3)\) and \(M=a+s b\). Then
\[
 \boxed{\displaystyle \mu=\frac{\lfloor 2M/3\rfloor}{M}.}
\]
In both cases a periodic set attains the answer. The same formula holds for upper Banach density, which allows the interval being measured to move. For instance, spacings 2 and \(3k\) with odd \(k\) give \((2k+1)/(3k+2)\). Spacings 3 and 7 give \(8/13\).

## A finite upper certificate

It suffices to work with the normalized spacings. Splitting into residues modulo their original gcd gives the upper bound on each residue. Repeating an optimal normalized occupation word on every residue gives the lower bound. If both normalized spacings are units modulo 3, occupy two residue classes modulo 3. A single forbidden spacing already gives the matching upper density \(2/3\), by partitioning each residue class along that spacing into successive triples.

Henceforth let \(b=3k\) and \(a=3j+r\) with \(r=1\) or \(2\). Let \(h_n\) equal 1 at a hole and 0 at an occupied integer. The local excess
\[
 e_n=h_n+h_{n+a}+h_{n+2a}-1
\]
is nonnegative. Since \(h_{n+3a}-h_n=e_{n+a}-e_n\), summing \(k\) times gives
\[
 (h_{n+ab}-h_n)_+ \le \sum_{t=0}^{k-1}e_{n+(3t+1)a}. \tag{1}
\]

Look at the first \(a\) symbols at spacing \(b\) from \(n\), and let \(H\) be their number of holes. The first \(3j\) symbols show \(H\ge j\). If \(H=j\), list the \(j+1\) occupied runs around the holes, including possible empty end runs. Each has length at most 2. Their total length is \(2j+r\), so the sum of their shortfalls from 2 is \(2-r\).

- If \(r=2\), every run has length 2. The first symbol is occupied, and the two occupied final symbols force a hole at position \(a\), counting from 0.
- If \(r=1\) and \(j>0\), every run has length 2 apart from one run of length 1. When the final run has length 2 there is again a rise from position 0 to position \(a\). When it has length 1, positions 0 and 1 are occupied. At least one of positions \(a,a+1\) is a hole, because position \(a-1\) is occupied. When \(j=0\) and \(a=1\), an occupied first position forces a rise on one of the two following consecutive edges by the same forbidden triple.

In every case
\[
 H+\sum_{u=0}^{s-1}(h_{n+(u+a)b}-h_{n+ub})_+
 \ge j+1,\qquad s=3-r.
\]
Together with (1), this gives the explicit finite certificate
\[
 \boxed{\quad
 \sum_{i=0}^{a-1}h_{n+ib}+
 \sum_{u=0}^{s-1}\sum_{t=0}^{k-1} e_{n+ub+(3t+1)a}
 \ \ge\ j+1.\quad} \tag{2}
\]
Its coefficients are all 1. Sum (2) over an interval of length \(N\). Shifting an interval sum of \(h\) by a fixed integer \(c\ge0\) changes it by at most \(c\). Consequently its hole fraction \(\rho\) satisfies
\[
 a\rho+sk(3\rho-1)\ \ge\ j+1-O_{a,b}(1/N).
\]
Thus \(\rho \ge (j+1+sk)/(a+3sk)-O_{a,b}(1/N)\). The numerator is \(\lceil M/3\rceil\) and the denominator is \(M\). This proves the claimed upper bound uniformly over the starting integer of the interval.

**LEAN-CHECKED.** The theorem TwoSpacingDefect.pointwise proves (2) for every nonnegative integer-valued sequence on the natural numbers satisfying the two local covering inequalities. Its dependencies include both block residue cases and the telescoping estimate (1). The density passage, the extremizing periodic sets and the extension to longer progressions are proved on paper. [Lean source](TwoSpacingDefect.lean) · [Axiom report](../work/phase33_pair_lean.log)

## Two extremizers

Take the period \(M=a+s b\). Since \(b\) is invertible modulo \(M\), work in coordinates multiplied by \(b^{-1}\), where the two steps become \(1\) and \(-s\).

- If \(a\equiv2\pmod3\), we have \(s=1\) and \(M=3t+2\). Use the cyclic binary word \((110)^t10\) with 1 denoting occupation. Its cyclic occupied runs have lengths at most 2, and its weight is \(2t+1\).
- If \(a\equiv1\pmod3\), we have \(s=2\) and \(M=3t+1\). Use \((110)^t0\), of weight \(2t\). Every ordinary three-term progression at step 1 or 2 within the period hits the zero residue class \(2\bmod3\), or the extra final zero. Every progression crossing the seam at either step touches one of the last two positions, both zero. Reversing a step preserves the forbidden progression.

Both give the predicted density in the original coordinates.

## A longer-progression extension

**PROVED ON PAPER.** Replace the forbidden three terms by \(q\) terms, \(q\ge2\). For normalized coprime steps \(a,b\) with \(q\mid b\), let \(r=a\bmod q\), \(s=q-r\) and \(M=a+s b\). The maximum is \(1-\lceil M/q\rceil/M\). For every prime \(q\), this classifies **all** pairs: when neither normalized spacing is divisible by \(q\), occupying \(q-1\) residues modulo \(q\) attains the one-spacing ceiling \((q-1)/q\). For composite \(q\), the latter argument applies when both normalized spacings are coprime to \(q\).

Use \(k=b/q\) and the excess of holes above 1 in a length-\(q\) row at step \(a\). Formula (1) telescopes with \(3\) replaced by \(q\). If \(a=qj+r\) and the first \(a\) symbols at step \(b\) have just \(j\) holes, the total shortfall of their occupied runs from \(q-1\) is \(s-1\). When \(j>0\), the distinct first and last runs of lengths \(u,v\) therefore satisfy \(v\ge r\) and \(u+v\ge q+r-1\). Among the next \(q-v\le s\) positions there must be a hole, and its position measured from the block end matches an occupied position in the initial run. When \(j=0\), the first \(a\) positions are occupied. If no comparison from \(i\) to \(a+i\), \(0\le i<s\), rises to a hole, induction forces all first \(a+s=q\) symbols to be occupied. This contradiction supplies the missing rise. Averaging the resulting certificate yields hole density at least \(\lceil M/q\rceil/M\).

For equality work again with steps \(1,-s\) modulo \(M\). Let \(K=\lceil M/q\rceil\) and take holes \(0,q,\ldots,(K-1)q\) modulo \(M\). Their successive cyclic gaps are at most \(q\), as the last gap is \(r\). Also \(\gcd(q,M)=1\) and \(qK=M+s\). Multiplication by \(q^{-1}\) takes the holes to \([0,K)\) and step \(s\) to \(K\). The \(q\) successive translates of this interval by \(K\) cover the circle of \(M\) residues, since \(qK\ge M\). Every \(q\)-term row at either spacing therefore meets the holes.

**COMPUTED.** The verifier checks the three-term local block inequality on 25,278 admissible binary words and the proposed periodic extremizer on 4,950 spacing pairs. For each of the 21 pairs with spacings at most 7 it independently builds the finite memory graph and checks an integer potential on every directed edge. Along any cycle the potential terms cancel, giving the certified density ceiling. These checks cover 64,742 states and 107,665 directed edges in total. The longer-progression extension was separately tested on 242,746 local words and 158 periodic witnesses across lengths 2 through 8. [Verifier](../work/phase33_pair_extended_verify.py) · [Transcript](../work/phase33_pair_extended_verify.log)


