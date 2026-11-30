# Recovering the half-circle in the prime cap

**PROVED ON PAPER.** Every nonempty realization of the tagged prime-cycle cap has a rank-one arithmetic progression of size \(2\lfloor P/4\rfloor+1\) containing the whole cap. The density increase is a factor \(P/(2\lfloor P/4\rfloor+1)=2+O(1/P)\). It holds before any of the random concentration events used for the designated endpoint. [Prime-cycle construction](A-prime-cyclic-cap-with-an-expensive-sifted-correlation.md)

For \(x\in A\), the construction puts the phase \((\lambda x+\tau)/P\) within \(1/(4Q)\) turns of an integer tag divided by \(Q\), on the circle. Multiplying by \(Q\) yields
\[
 \|Q(\lambda x+\tau)/P\|_{\mathbb R/\mathbb Z}<1/4.
\]
For \(P>Q\), the multiplier \(Q\lambda\) is nonzero. This is the desired translate of a one-frequency Bohr set. Its angular radius \(1/4\) is regular for \(P\ge5\). Indeed its cardinality at relative radius \(1+t\) is \(2\lfloor(1+t)P/4\rfloor+1\) for \(|t|\le1/100\). The count stays fixed if \(P|t|<1\), since \(P/4\) is at least \(1/4\) from any integer. Otherwise the absolute change is at most \(P|t|/2+2\le(5/2)P|t|\), within the usual relative regularity tolerance \(100|t|\).

## What the Fourier magnitudes certify

**PROVED ON PAPER.** With \(\widehat\mu_A(k)=|A|^{-1}\sum_{x\in A}e^{-2\pi ikx/P}\), at least one nonzero coefficient has modulus at least \(1/3\). Set \(c(x)=\cos(2\pi Q(\lambda x+\tau)/P)\). On the cap \(0\le c\le1\), and hence
\[
 1=2c^2-\cos(4\pi Q(\lambda x+\tau)/P)
 \le 2c-\cos(4\pi Q(\lambda x+\tau)/P).
\]
Averaging over \(A\) shows that \(2|\widehat\mu_A(Q\lambda)|+|\widehat\mu_A(2Q\lambda)|\ge1\).

Any coefficient of modulus at least \(b>0\) gives an actual density increment, even if its origin is unknown. On the one-frequency symmetric Bohr set of any angular radius at most \(1/6\), its normalized uniform measure has real Fourier coefficient at least \(1/2\). The mean-zero function \(\mu_A*\mu_B-1\) therefore has \(L^1\) norm at least \(b/2\). Its positive part has mean at least \(b/4\). Some translate has relative density at least \(1+b/4\), and the radius can be regularized. The largest nontrivial Fourier magnitude in the tagged example thus certifies a gain of at least \(1/12\).

## Recovery from independent uniform samples of the cap

**PROVED ON PAPER.** Given \(0<\epsilon,\delta<1\), take \(k\ge(2\log P+\log(1/\delta))/\epsilon\) independent uniform samples from \(A\). Search all \(P(P-1)\) translated nonzero-frequency half-arcs and output any one containing all samples. At least one always exists. For each arc with true \(A\)-mass below \(1-\epsilon\), the probability of containing all \(k\) samples is at most \(e^{-\epsilon k}\). A union bound shows that with probability at least \(1-\delta\), the output arc has density at least
\[
 (1-\epsilon)\frac{P}{2\lfloor P/4\rfloor+1}\,\frac{|A|}{P}.
\]
This is a sample bound for finding an effective progression. Multiple half-arcs can be consistent, and the search does not identify which parameters were used by the constructor. It requires neither the radix nor a list of possible tag positions.

Alternatively, measure the empirical Fourier coefficients at all nonzero frequencies and output one of largest empirical modulus. For accuracy \(s>0\), Hoeffding for real and imaginary parts and a union bound give failure probability at most \(4P\exp(-ks^2/4)\) for simultaneous complex error \(s\). The selected true coefficient then has magnitude at least \(1/3-2s\). Both recovery guarantees allow an arbitrary hidden invertible affine change of coordinates. They assume a uniform-sample oracle for \(A\) and make no sublinear running-time assertion.

**Scope.** This half-circle belongs to the rounding rule for these tags. The prescribed smoothed correlation retains its independently proved cost. The argument concerns the density of the original cap and leaves the upper bound for arbitrary integer progression-free sets open.
