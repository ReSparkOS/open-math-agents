# Progression-free visits at an exceptional offset

**PROVED ON PAPER.** Fix any slope b and starting point x in the D-torus, D≥1, and use the physical representatives in [0,1)ᴰ. On this very orbit, take a union of L differences O∖K, with K⊆O⊆[0,1)ᴰ convex. The masks can be chosen after seeing the orbit. Suppose the **entire** set A of visiting indices 0≤n<N is free of ordinary three-term progressions. Put d=D+1 and N≥1. Then

    |A| ≤ L·2ᵈ·(3d)^(4d)·N^[(d−1)/(d+1)].                         (1)

In particular, the output density at any chosen offset is O_D(L N^[−2/(D+2)]). On a k-fold product with C planar charts and J differences per chart one can take L=JCᵏ. The mask specification here is pointwise. An arbitrary exceptional offset need not avoid a Haar-null set, so a description only up to null sets cannot justify this conclusion at that offset. Arbitrary deletion of visiting indices is also outside the assertion.

### Each parity class is in convex position

Choose real lifts of x,b. For n∈A write pₙ=x+nb−zₙ∈[0,1)ᴰ with zₙ integral. Work with one individual difference O∖K. Classify each of its visiting indices by the parities of n and the D coordinates of zₙ. For distinct indices i,j of the same color, n=(i+j)/2 is an integer and pₙ=(pᵢ+pⱼ)/2. Indeed the integer winding (zᵢ+zⱼ)/2 gives exactly that physical representative. This midpoint belongs to O. If it were outside K, all three indices would belong to A. Thus every same-color pair has its physical midpoint in K. In particular, two such indices cannot have identical physical locations.

Within one color every physical site pᵢ is a vertex of the convex hull of the color class. Otherwise express pᵢ as a convex combination of the other sites pⱼ. The same combination of (pᵢ+pⱼ)/2 then equals pᵢ and belongs to K by convexity. This contradicts pᵢ∈O∖K. The lifted sites (i,pᵢ) are also all vertices, since physical projection preserves the stated obstruction to a convex combination. This proof needs no assumptions on the dimension or number of facets of the hole. [Earlier parity midpoint calculation](ConvexBohrMidpoints.lean)

### Lattice volume in every affine rank

The lifted sites lie in a translate of Λ={(n,nb−z): n∈ℤ,z∈ℤᴰ}, of covolume one. A single parity class lies in a translate of 2Λ. Suppose its lifted hull has affine dimension r≥1. Time is nonconstant. Choose a coordinate projection to time and r−1 physical coordinates which is injective on the affine hull, by completing the time functional to a basis of the restricted coordinate functionals. Projection preserves the number of vertices. The image of Λ is a lattice of covolume one, given by the shear on these r coordinates. Thus in the projected parity lattice the normalized r-volume of the hull is at most N/2ʳ. Indeed the containing box has one side of length at most N and the others of length at most one. Here normalized volume means Euclidean volume divided by lattice covolume, with **no factorial**. More precisely, one may multiply N by the volume of the corresponding coordinate projection of O.

For r≥2, Andrews's vertex bound in the explicit form of Averkov et al. gives at most (3r)^(4r)(N/2ʳ)^[(r−1)/(r+1)] vertices. For r=1 there are at most two, and for r=0 at most one. Summing the coarse bound over at most 2ᵈ colors and L differences proves (1). In a full-dimensional class, the parity factor may be retained inside the volume estimate. Summing over colors then costs at most 2^[2d/(d+1)]<4 times (3d)^(4d)(N|O|)^[(d−1)/(d+1)] for that difference's full-dimensional classes. [Averkov et al., *Tight bounds on discrete quantitative Helly numbers*, Theorem 10 and Appendix B](https://arxiv.org/pdf/1602.07839#page=10)

**PROVED ON PAPER.** If b has finite order Q in the torus, there is a stronger fixed-dimensional bound

    |A| ≤ 2L·2^(D+1)·(3D)^(4D)·Q^[(D−1)/(D+1)].                  (2)

Use the convex position of the physical sites directly, dropping the time coordinate. They lie in a translate of ℤᴰ+ℤb, a lattice of covolume 1/Q, and the points in any one original time-and-winding parity class lie in a translate of twice this lattice. In rank r choose r physical coordinates injective on the affine hull. The projected lattice has covolume 1/Q′ for some Q′≤Q, the order of the projected slope. The hull in the projected parity lattice has normalized volume at most Q/2ʳ. Apply the same vertex bound. Physical sites are distinct in each original class, even if the orbit repeats after Q steps. Formula (2) gives density O_D(L N^[−2/(D+1)]) when Q=O(N). It says nothing uniform about near-rational slopes with unbounded denominators.

### A bound using observed hole visits

**PROVED ON PAPER.** For each individual mask and parity, let S be its complete set of lifted visiting sites of that parity, and h the number of nonvertex points of the corresponding parity lattice in conv(S). Every such lattice point projects to an actual visiting time from 0 through N−1, with its correct physical representative, inside O. It must lie in K, since every visiting site of that mask and parity outside K is a vertex. Thus the sum H of these h is at most the total number of visits to the inner holes, counted separately per mask.

The same paper's Theorems 2 and 4 bound the number of vertices of a lattice polytope with h nonvertex lattice points by (3d)^(5d) h^[(d−1)/(d+1)] for h≥1, including polytopes of deficient rank inside the ambient lattice. At h=0 the bound is 2ᵈ, directly by midpoint parity. With T=L2ᵈ and a=(d−1)/(d+1), concavity therefore gives

    |A| ≤ 2ᵈ T + (3d)^(5d) T^(1−a) Hᵃ.

When charts are exactly disjoint and at most J masks are assigned per chart, H≤JN. This formulation can be stronger when the inner holes receive few visits at the chosen offset. [Quantitative Helly inequalities](https://arxiv.org/pdf/1602.07839)

### Dimension dependence

The logarithm of the prefactor in (1) is O(d log d+log L). For example, when d² log d=o(log N) and d log L=o(log N), the fixed-offset density bound still has loss (2/(d+1)−o(1/d))log N. It does not recover the sharp Haar coefficient when d is of order √log N. A homogeneous theorem of the form f₀≤Aᵣ vol^[(r−1)/(r+1)] for **all** r-dimensional lattice polytopes necessarily has Aᵣ≥(r+1)(r!)^[(r−1)/(r+1)], by the unimodular simplex. This precludes a subexponential prefactor in that form. The simplex does not exclude an improved bound restricted to large volumes, counts in special orbit lattices, or estimates with an additive small-volume term. [Sharp Haar-averaged barrier](Thinning-convex-height-windows-at-the-sharp-coefficient.md)
