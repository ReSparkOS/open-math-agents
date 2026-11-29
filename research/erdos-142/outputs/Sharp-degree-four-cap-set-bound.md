# The degree-four cap-set relaxation has limiting density one third

**PROVED ON PAPER.** Let V=𝔽₃ⁿ have N=3ⁿ sites. Use Boolean equations Xᵢ²=Xᵢ, zero moments on supports containing a line, and positivity of every squared polynomial of degree at most two. The optimum expected cardinality of this relaxation is

    N/3 + O(1).

For N≥27 it lies between N/3 and N/3+4−6/N. In particular the optimal limiting density is exactly **1/3**, even when the feasible functional can assign nonzero variance to cardinality. The lower bound comes from the [explicit feasible moments](Quadratic-squares-and-cap-sets.md). The argument below proves the upper bound. It concerns the relaxation; actual cap sets have a different extremal size.

## A test on affine lines

**PROVED ON PAPER.** Average any feasible moment functional L over the affine group without changing its objective. Write a,b,c,d,e for the moments of a singleton, a distinct pair, a noncollinear triple, an affinely independent four-set, and a legal coplanar four-set, respectively. These are the only nonempty legal orbits through degree four. Indeed, after sending a coplanar triple to 0,(1,0),(0,1), its legal fourth sites are (1,1),(1,2),(2,1). Each makes a parallelogram. Every legal coplanar four-set is an affine image of the same square.

For each affine line ℓ let Φℓ be the sum of its three pair monomials. Expanding L(ΦℓΦₘ) gives the following four entries.

| Relation of ℓ and m | Entry | Count of contributing pair products |
| --- | ---: | --- |
| Equal | 3b | Only the three repeated pairs survive. |
| Distinct parallel | 9e | Every pair of segments on the two lines gives a parallelogram. |
| Intersecting | 4c+e | Four products meet at the common site. The pair omitting it on each line gives one parallelogram. Every other product contains a line. |
| Skew | 9d | Each choice of a pair on each line spans affine dimension three. |

Choose two parallel disjoint affine planes in V and two distinct directions in their common direction space. In the first plane assign weight +1 to all three lines in the first direction and −1 to all three in the second direction. Reverse the weights in the second plane and give all other lines weight zero. These nonzero weights zℓ have zero sum through each site, zero sum in each direction and zero total sum. For fixed ℓ, the sums of the weights on the other parallel lines, the intersecting lines and the skew lines are respectively −zℓ, −3zℓ and 3zℓ. Positivity of the square of Σℓ zℓΦℓ therefore gives the exact inequality

    b − 4c − 4e + 9d ≥ 0.                                     (1)

## A test at an occupied center

**PROVED ON PAPER.** Introduce

    Tₓ = (N−1)⁻¹ Σ_{j≠x} XₓXⱼ,        Wₓ = (N−1)⁻¹ Σ_{v≠0} X_{x−v}X_{x+v}.

The averages over x of Tₓ and of Wₓ both equal Z, the mean of all ordered distinct-pair monomials. In the first expression this follows from the two endpoints, and in the second from the unique midpoint and signed direction. L(TₓWₓ)=0 because each product contains a line. Expanding Tₓ² gives L(Tₓ²)=[b+(N−3)c]/(N−1). When squaring Wₓ, the two directions coincide up to sign with probability 2/(N−1). All other endpoint sets are legal parallelograms. Hence L(Wₓ²)=[2b+(N−3)e]/(N−1).

Now average the nonnegative squares of Tₓ+2Wₓ−3Z. The exact result is

    0 ≤ [9b+(N−3)(c+4e)]/(N−1) − 9L(Z²).                    (2)

For any fixed first ordered pair, classify the second ordered pair in Z². Two coincide with the first as unordered pairs. A common endpoint and a legal triple occur in 4(N−3) choices. For disjoint endpoints, choose the third site outside the first line in N−3 ways. Its plane contains three legal completions to a parallelogram and the other N−9 sites give affinely independent completions. All excluded supports contain a line and have zero moment. Thus

    N(N−1)L(Z²)=2b+4(N−3)c+3(N−3)e+(N−3)(N−9)d.              (3)

Add (N−3)(N−9) times (1) to N(N−1) times (2), and use (3). The affinely independent fourth moment cancels exactly, giving

    3N(N−3)c ≤ (N²−3N+9)b + 9(N−3)e.                        (4)

The fourth moment e is an inner product of two pair monomials, both of squared norm b. Hence e≤b. For b>0, (4) implies c/b≤1/3+3/[N(N−3)]+3/N.

## Recovering the density

**PROVED ON PAPER.** Set Y=N⁻¹ΣₓXₓ. Its nonnegative variance yields Na²≤a+(N−1)b. Cauchy–Schwarz on Xₓ and Tₓ gives b²≤a[b+(N−3)c]/(N−1), since L(XₓTₓ)=b. For a,b>0 these inequalities combine to give

    Na ≤ 1+(N−1)b/a ≤ 2+(N−3)c/b ≤ N/3+4−6/N.

If a=0 the objective is zero. If b=0 the variance bound already gives Na≤1.

**COMPUTED.** The [exact referee](../work/phase12_cap_upper.py) enumerates the line and pair configurations directly, checks the square coefficients and their cancellation, and verifies a nonzero incidence-null line weighting.

    python work/phase12_cap_upper.py
