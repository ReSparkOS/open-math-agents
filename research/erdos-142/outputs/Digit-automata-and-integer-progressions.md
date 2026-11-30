# A two-state radix-five cap and a width bound for dense digit constructions

**PROVED ON PAPER using an exhaustive finite certificate.** Starting at the least significant end, form base-five words from the one-digit token 2 and the four two-digit tokens (0,0), (1,0), (3,0), (4,0). Require the last token to be complete. For every fixed length n, the represented integers form a three-term-progression-free set Aₙ. Its size satisfies a₀=a₁=1 and aₙ=aₙ₋₁+4aₙ₋₂. Its exponential growth per digit is (1+√17)/2. In the same radix, the largest growth attainable by alternating any fixed two ordinary digit alphabets is 2. State-dependent digit choices give a strict improvement within this model.

Appending two zero high digits preserves the accepting state, so the even-length sets are nested. Their union is one progression-free subset of the nonnegative integers. Its counting function at 5^(2t) is exactly a₂ₜ. Indeed deleting any even number of high zeros preserves the automaton state. Between these scales monotonicity gives the power exponent log₅((1+√17)/2). The unrestricted integer constructions of Behrend type have density exp[−O(√log N)] and asymptotically outgrow this example.

## A certificate for all lengths

There are two states, ready (0) and waiting for zero (1). From ready, digit 2 returns to ready and all other digits go to waiting. From waiting, only digit 0 is allowed and it returns to ready. To test three paths at once, read their digit triples and keep an incoming carry c∈{−1,0,1}. If their digits are x,y,z, the quantity x+z−2y+c must be divisible by 5 and the next carry is its quotient. Track a flag recording whether the two endpoint words have differed. Start all paths ready, with carry zero and flag false. After n places the difference of the three represented integers is 5ⁿ times the final carry. A bad row is exactly a reachable terminal state with all paths ready, carry zero, and unequal endpoints.

**COMPUTED.** Up to exchange of endpoints, exactly 13 states are reachable. The table lists the allowed pairs of carry and unequal-endpoint flag, with a star denoting true. A transition is checked with exact divisibility for every allowed triple of next digits.

| States of endpoint, middle, endpoint | Reachable carries and flags |
| --- | --- |
| 000 | 0 |
| 001 | 0*, 1* |
| 010 | −1*, 0* |
| 011 | −1*, 0*, 1* |
| 101 | 0*, 1* |
| 111 | −1*, 0, 1* |

The bad terminal state is absent. Independent ordinary-integer checks at lengths zero through eight give 1,1,5,9,29,65,181,441,1165 sites. The Python checker independently exhausts every pair of nonempty alternating digit alphabets and obtains 4 for the largest product of their sizes. [All-length witness and alternating-alphabet checker](../work/phase34_base5_witness.py) · [Transcript](../work/phase34_base5_witness.log)

**COMPUTED.** Among the 44,521 irreducible two-state deterministic partial transition tables on five digits, 1,615 accept progression-free loop words of every length at state zero. Exactly four attain the largest spectral radius, (1+√17)/2. The exhaustive program searches the full three-path automaton and compares the quadratic spectral radii by integer isolation with exact equality checks. A two-state irreducible machine with other nonempty accepting states cannot exceed this rate. An offending loop triple could be extended by one common path to any accepting state. Reducible machines have only one-state recurrent classes, possibly joined by a transition at one digit position; a reachable class which can lead to acceptance must itself have progression-free loop words. This adds at most a polynomial length factor. [Transition-table census](../work/phase34_cycle_search.cpp) · [Exact counts for radices 2–6](../work/phase34_cycle_search.log)

## How many states does a near-Behrend language need?

**PROVED ON PAPER.** Let a layered branching program read mixed-radix digits in order of significance, from either end. Transitions can depend on the digit position and can be nondeterministic. Let N be the product of the radices. Assume every accepted word represents a distinct ordinary integer in [0,N), using leading zeros, and that the full set A of accepted integers contains no nonconstant three-term progression. Multiple accepting paths for the same word are permitted.

Cut the digits into k consecutive blocks of radix products M₁,…,Mₖ. If there are Wᵢ states at the ith internal cut, then

    |A| ≤ (∏ᵢ Wᵢ) ∏ⱼ r₃(Mⱼ).

To prove this, fix all the internal states. The words admitting this state tuple form a Cartesian product of independent block languages, since paths that meet at the prescribed states concatenate. For a nonempty product each factor must represent a progression-free set in [0,Mⱼ). An ordinary progression in that block would remain an ordinary progression of accepted integers on fixing every other block, because embedding the block is an affine map with a positive integer scale. Sum the resulting bounds over all internal states; multiple paths only weaken the upper bound. In particular this argument permits arbitrary carry logic encoded by the state.

**PROVED ON PAPER using the cited integer upper bound.** Write L=log N using natural logarithms. Assume |A|≥N exp(−C√L) for fixed C, and that the logarithm of the largest individual radix is O(√L). Then at some internal cut

    log Wᵢ ≥ c_C L^(1/10)/(log L)^(1/5)

for all sufficiently large L, with c_C>0. More precisely the same lower bound holds for the mean of the log widths over the internal cuts of the partition below. The result applies to nonstationary machines and variable radices.

Set s=ε L^(3/5)/(log L)^(1/5). Group adjacent digits greedily into blocks of logarithmic size at least s and merge the last underlength block with its predecessor. The maximum digit log is o(s), so each resulting block has logarithmic size in [s,3s] and the number k of blocks is at least L/(3s). Raghavan's Theorem 1.4 gives log(M/r₃(M))≥c (log M/log log M)^(1/6) for large M. The product inequality therefore gives

    (1/k)∑ᵢ log Wᵢ ≥ c′(s/log s)^(1/6) − 3C s/√L.

Each term has scale L^(1/10)/(log L)^(1/5). The first carries a factor of order ε^(1/6) and the second one of order ε. Choosing a sufficiently small fixed ε proves the claim. Any polynomial in log N states is insufficient at the stated density. An external unbounded energy constraint or an arbitrary post-filter is not counted by this model unless the machine actually recognizes it. [Raghavan, *Improved Bounds for 3-Progressions*, Theorem 1.4](https://arxiv.org/html/2603.27045v3) · [Earlier result for fixed digit-pattern counts](Fixed-memory-digit-types.md)

## A benchmark for storing a height

**PROVED ON PAPER.** On digits 0,…,m, consider the exact language ∑xᵢ²=R with n≥9 and m²≤R<(n−7)m². At any cut leaving at least four digits on either side, even a nondeterministic recognizer needs at least m²/2 states. This applies at central radii used by the digit-square construction. The direct running-sum recognizer needs at most nm²+1 nonrejecting states.

Write R=hm²+s, 0≤s<m². On n−8 free positions fix either h or h−1 of the digits equal to m and the rest zero. Both choices are possible in the prescribed range. The residual R′ on the reserved four digits on either side is either s or m²+s. The number of integers j for which j and R′−j both lie in [0,m²] is respectively s+1 or m²−s+1. Choose the larger. By the four-square theorem all these complementary sums are representable on the reserved digits. For each j take one accepting path through its corresponding prefix and suffix. Paths for different j cannot share a state at the cut, since splicing the prefix for j to the suffix for j′ would accept the wrong total. This is a width obstruction for the exact height predicate, not a lower bound on every progression-free subset of one level.

The finite gadget shows that a genuine change of state can eliminate carried progressions and outperform independent alphabets. The width theorem explains why a bounded state space cannot give the desired asymptotic integer density. Neither result closes the gap in Erdős #142.
