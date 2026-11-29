# The 75-site section admits exactly 29 points

**COMPUTED.** On (ℤ/5)² × ℤ/3 the largest subset admitting a strict real height on modular midpoint rows with distinct endpoints has 29 sites. Each of its three layers has at most 10 sites by the existing five-square certificate. Forcing 10 sites in all three layers fails. The witness with layer sizes 9, 10 and 10 passes the direct integer-height check. As an area bound this gives 29/75, which is weaker than the [147-site bound](Three-layer-planar-upper-bound.md). [Five-square upper certificate](../work/torus_five_audit.py)

**PROVED ON PAPER.** In odd order a finite feasible set can be peeled one exposed site at a time, where exposed means there are no distinct remaining endpoints with that midpoint. Translate the first exposed site to zero in layer A and label the first other layer touched by the peeling order B. After a common invertible linear coordinate change, write the other two layers as B₀+t and −D−t, where B₀ is one of the affine representatives, and D misses B₀. Put H={x : B₀ and D+2x are disjoint}. Before either other layer loses a site, the only sites of A that can be peeled belong to H, since the others have endpoints in B and C. If the first site removed in B is b+t, then b is exposed in B₀ and A outside H is disjoint from D+2b+3t. The search enumerates each choice and peels the actual three-layer set. The two opposite translations parametrize possible pairs of layers.

**COMPUTED.** For 10-site layers, there are 9 affine classes and 88000 labeled masks. Exactly 6640 labeled masks have an exposed origin. There are 168 disjoint choices of B₀ and D. All 65474 final three-layer tests reject. For 29 points a direct witness has bit masks 10898435, 20045843 and 14202892, with bit index 5x+y. It has 16 height layers.

~~~sh
g++ -O3 -std=c++17 work/phase7_five_layers.cpp -o /tmp/five-layers
/tmp/five-layers 30
/tmp/five-layers 29
python work/phase7_five_witness.py
~~~
