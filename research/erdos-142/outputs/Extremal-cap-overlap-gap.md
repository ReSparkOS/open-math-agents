# Overlap at three scales in a largest progression-free set

**LEAN-CHECKED.** Suppose \(A\subseteq\{0,\ldots,N-1\}\) has maximum possible size among sets with no nonconstant three-term arithmetic progression. Write \(n=|A|\) and \(C(t)=|\{x\in A:x+t\in A\}|\). Every positive integer \(d\) satisfies
\[
                169\min\{C(d),C(5d),C(25d)\}\le 82n.
\]
For any progression-free \(A\) of size \(n\), the same left side is at most \(78n+4r_3(N)\). The [formal proof](RobustSaturatedOverlaps.lean) and [clean build](../work/phase24_extremal_clean.log) include the ordinary integer interval and no lower cutoff on \(N\) or \(d\).

**PROVED ON PAPER.** A single shift pairs points in a matching, because two incident edges of the same positive length would make a progression. With \(E(t)=n-2C(t)\), counting the failures to form squares and then cubes gives \(8P\ge n-4\sum E-\min E\), where \(P\) counts full translates of \(d\{0,1,5,6,25,26,30,31\}\) and the sum and minimum are over the three shifts. These translates are disjoint. They can all be replaced at once by copies of the 13-point alphabet \(\{0,1,3,7,8,10,18,21,22,25,27,30,31\}\), after dropping the residual points. Every new progression across translates would produce an old one, because the eight-point alphabet realizes every discrepancy \(x+z-2y\) needed by the replacement. Thus \(13P\le r_3(N)\). Combining the two inequalities gives the stated overlap bound.

**LEAN-CHECKED.** A [stronger counting argument](Incomplete-cube-packing-and-three-shifts.md) gives \(25/52\) in place of \(82/169\). The [clean build](../work/phase25_three_shift_clean.log) checks a separate statement written directly in terms of the three overlap counts.

**LEAN-CHECKED.** Eight perfectly paired ternary steps \(d,3d,\ldots,3^7d\) imply \(262n\le256r_3(N)\). The [formal proof and finite witness](TernaryEightExtremizer.lean) builds on [component decomposition](PerfectShiftDecomposition.lean) and [digit substitution](SaturatedDigitSubstitution.lean). The [integer checker](../work/phase24_ternary_digit_substitution.py) reproduces the witness. These estimates constrain the overlap of maximizers. An improvement to the asymptotic upper bound for \(r_3(N)\) would also need an argument that forces a competing overlap profile at sufficiently high density.

## Why this replacement requires at least three directions

**PROVED ON PAPER, with finite cases COMPUTED.** Suppose \(Q=\{0,d,e,d+e\}\) is a four-point integer cap and \(\Delta Q=\{x+z-2y:x,y,z\in Q\}\). Every integer cap \(V\) with \(\Delta V\subseteq\Delta Q\) has at most four points. This rules out this particular use of two directions even if the search allows arbitrary replacement alphabets.

Translate \(V\) to have minimum zero. Every \(v\in V\) lies in \(\Delta V\), hence is divisible by \(\gcd(d,e)\). Normalize the two positive step sizes to coprime \(a<b\). Also \(2\max V\le\max\Delta Q=2(a+b)\). Each \(v\) has a representation \(ia+jb\) with both coefficients in \([-2,2]\), since each binary-coordinate discrepancy lies in that range.

For \(b>6\), write \(2v=ka+lb\) with \(k,l\in[-2,2]\). Then \(b\mid(2i-k)\) and \(|2i-k|\le6\), so \(2i=k,\,2j=l\). Thus every \(v\) has coordinates \(i,j\in[-1,1]\). For any two points \(v,w\), apply the same argument to \(2(v-w)\in\Delta V\), whose coordinates before reduction have magnitude at most four. This forces the two selected \(i\)-coordinates to differ by at most one, and likewise for the \(j\)-coordinates. There are at most four coordinate pairs. For \(b\le6\), the [exact checker](../work/phase24_two_direction_exchange.py) enumerates every five-point candidate in the allowed interval and rejects all of them for each of the ten primitive cap pairs.

