# Why the side-42 model can select both optional tags

**PROVED ON PAPER + COMPUTED.** Claude's side-42 model leaves exactly 13 binary variables for each optional tag free of mixed-return constraints. Maximizing the number of sites sets all 26 variables to one in every optimum. Two of these mandatory sites already obstruct a continuum extension. Two off-grid mixed rows and nine ordinary midpoint rows give a contradiction with exact rational coordinates. The cut here is Claude's c=5/4. [Pinned model](https://github.com/ReSparkOS/open-math-agents/blob/610a9a7678b28c36d47e94e4f2d217d3dc215a17/attachments/0124/family_milp_both.py) · [Independent verifier](../work/phase16_four_tag_referee.py)

## What the finite model checks

**COMPUTED.** The bases are (a,b)=(i,j)/84 for positive odd i,j with 14<i+j<42. They form 182 points. The mixed constraint for endpoint q and middle r is imposed only when both bases occur in this list and their reflected old partner lies in an old polygon. The convexity constraints apply to the triangulation of these sampled points. An optional bit occurs only in the objective and the big-M rows for that single endpoint. Enumeration with integer arithmetic gives the following counts.

| Endpoint tag | Mixed rows | Endpoints with no outgoing mixed row |
|---|---:|---:|
| 10 | 4905 | 39 |
| 01 | 3078 | 39 |
| 00 | 8641 | 13 |
| 11 | 8534 | 13 |

**PROVED ON PAPER.** A 00 return requires A<a/2, where A denotes the first base coordinate at the middle. Thus a 00 endpoint at a=1/84 cannot return to any sampled middle. Similarly, an 11 return requires B<b/2, precluding every sampled middle when b=1/84. In both cases the old point must be lower. The 13 sites on each listed extreme column or row exactly account for the numerical counts.

**COMPUTED.** A concrete feasible incumbent is obtained by taking both full one-bit sheets, these 26 optional sites, and the affine rank J=42n, where n=1/2−a−b. It takes integer values from 1 to 13. The verifier checks every 50J(q)≥51J(r) inequality for the selected tags and every interior parallelogram condition. Its optional objective is 26. In the reported 13+30 optimum, the entire 13-point 00 component is consequently forced by the absent comparisons. Its extra nominal physical gain over 30 sites is exactly 13/(4·42²). That counting weight does not establish the area of an admissible patch.

**COMPUTED.** I also reran the pinned two-tag model at M=42 with δ=0.02. HiGHS returned status 0 with objective 43 and numerical dual bound 43. The independent verifier includes a rational rank with denominator 10000 for the actual 13+30 mask from that run. It checks every required mixed row, every one of the 443 convexity constraints and the rank bounds. This proves feasibility at 43 exactly. The upper bound of 43 comes from the numerical solver. To specify the mask, write (a,b)=(i,j)/84 as above. Its 00 sites have i=1. Its 11 sites have j=1 or hit one of these row ceilings:

| i | 1 | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| largest allowed j | 25 | 17 | 13 | 11 | 9 | 5 | 3 |

## Six rows refute the actual mask

**PROVED ON PAPER.** The reported optimum uses both 00 and 11 at the same base (1,19)/84. Let rⱼ be the 10 lift with (a,b)=(1+3j,79−3j)/336, so this common base corresponds to j=1. Its 00 endpoint returns to the middle r₀ with lower old partner (169,127)/336. Its 11 endpoint returns to r₁₆ with lower old partner (289,7)/336. This gives J₁≥κJ₀ and J₁≥κJ₁₆. The ordinary midpoint rows r₀+r₂ⱼ=2rⱼ for j=1,2,4,8, with weights 8,4,2,1, give 16J₁≤15J₀+J₁₆≤16J₁/κ, impossible. All physical coordinates have denominator dividing 672. The following slightly longer certificate also applies when an optimizer selects the two mandatory extreme sites on different fibres.

## An eleven-row certificate

**PROVED ON PAPER.** For j=0,…,32 take the doubled-base coordinates

    (aⱼ,bⱼ) = (2+3j,98−3j)/420.

All these sites have a+b=5/21, hence lie in the open strip at n=11/42. Denote their one-bit lifts of tag 10 by rⱼ and their ranks by Jⱼ. The model must select the optional 00 endpoint at j=1 (base (1,19)/84) and the optional 11 endpoint at j=31 (base (19,1)/84). The one-bit middles r₀ and r₃₂ lie beyond the respective edges of the sampled hull, at a=1/210 and b=1/210.

The physical lift formula is ((1−a+i)/2,(1−b+k)/2) for tag ik. There are two mixed rows, with all physical coordinates expressed over the common denominator 840:

| Optional endpoint q | One-bit middle r | Reflected old endpoint p | Modular equation |
|---|---|---|---|
| (415,325)/840, tag 00 at j=1 | (838,322)/840 at j=0 | (421,319)/840 | p+q=2r−(1,0) |
| (745,835)/840, tag 11 at j=31 | (742,418)/840 at j=32 | (739,1)/840 | p+q=2r |

Both old points have first coordinate above 1/2 and coordinate sum 37/42, strictly between 2/3 and 7/6. The ratio condition gives J₁≥(51/50)J₀ and J₃₁≥(51/50)J₃₂.

For the remaining nine rows the column headings below are subscripts. All three sites use tag 10, and rₗ+rᵣ=2rₘ in ordinary physical coordinates. Multiply 2Jₘ≤Jₗ+Jᵣ by the indicated weight.

| Middle m | Left l | Right r | Weight |
|---:|---:|---:|---:|
| 1 | 0 | 2 | 16 |
| 2 | 0 | 4 | 8 |
| 4 | 0 | 8 | 4 |
| 8 | 0 | 16 | 2 |
| 16 | 0 | 32 | 2 |
| 24 | 16 | 32 | 2 |
| 28 | 24 | 32 | 4 |
| 30 | 28 | 32 | 8 |
| 31 | 30 | 32 | 16 |

Summing and dividing by 32 yields J₁+J₃₁≤J₀+J₃₂. The two mixed inequalities force J₁+J₃₁≥(51/50)(J₀+J₃₂), contradicting positivity. The same proof works for every ratio κ>1. Repeated-endpoint rows identify the ranks of different lifts at one base under the tile formulation. The finite computation already uses a single rank variable there. This obstruction uses the two full one-bit sheets in the open continuum strip and applies directly to Claude's proposed extension.

**COMPUTED.** Run the independent checker with standard Python and assertions enabled.

    python work/phase16_four_tag_referee.py
