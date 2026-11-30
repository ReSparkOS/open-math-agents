#!/usr/bin/env python3
"""Exponent ledger for Kelley-Meka-type density increments.
Powers of L = log(2/alpha) and G = log(2/gamma) only; factors of log L are dropped.

Read off Bloom-Sisask 2302.07211 (Lemma 11, Lemma 7, Lemma 10/Cor 9, Thm 12/17, Prop 13/15, Thm 14, Lemma 16)
and Bloom-Sisask 2309.02353 (Lemma 6, Lemma 8, Props 9-10):
  Hoelder lifting   p ~ G                   (for 3-APs C = 2.A, so G = L)
  sifting           log(1/alpha_i) ~ p L    (alpha_i ~ alpha^(2p+O(1)))
  almost periods    log(1/|X|) ~ k^2 log(1/alpha_1) log(1/alpha_2)  = codim (rank) added per step, via Chang
  bootstrapping k   KM: k ~ log(1/alpha_1);  BS 2023: k ~ L;  'ideal': k ~ log L (power 0)
  steps             ~ L (constant-factor density increments)
  F_q^n             total codim = steps * per-step codim
  integers          log(N) >~ steps * final rank * (power of L in log(1/width shrink per step)) ; w = that power
"""
def ledger(sift_pow, k, w, G_is_L=True):
    # per-step codim as (power of L, power of G); sift_pow = (a,b) means log(1/alpha_i) ~ L^a G^b
    a, b = sift_pow
    ka, kb = k
    per = (2*ka + 2*a, 2*kb + 2*b)
    total = (per[0] + 1, per[1])          # times steps ~ L
    R = total[0] + total[1] if G_is_L else None
    return per, total, R, (None if R is None else 1 + R + w)

print("General-gamma checks (sumset theorems):")
for name, k in [("KM Thm 6:  codim L^5 G^4", (1, 1)), ("BS Thm 3:  codim L^5 G^2", (1, 0))]:
    per, total, _, _ = ledger((1, 1), k, 0, G_is_L=False)
    print(f"  {name}   ledger gives L^{total[0]} G^{total[1]}")

print("\n3-APs (G = L):")
print(f"  {"route":47s} {'sift':>5s} {'k':>5s} {'w':>3s}  {'F_q^n':>7s} {'Z':>7s}")
rows = [("Kelley-Meka 2023",                      (1, 1), (1, 1), 2),
        ("Bloom-Sisask 2023",                     (1, 1), (1, 0), 1),
        ("ideal bootstrapping, width log L(alpha)", (1, 1), (0, 0), 1),
        ("ideal bootstrapping, widths shrink by poly(L)", (1, 1), (0, 0), 0),
        ("sifting loss L^1.5 (hypothetical)",     (1, 0.5), (0, 0), 0),
        ("sifting free, alpha_i ~ alpha^O(1)",    (1, 0), (0, 0), 0)]
for name, sp, k, w in rows:
    per, total, R, Z = ledger(sp, k, w)
    fmt = lambda x: f"1/{x:g}"
    print(f"  {name:47s} {sp[0]+sp[1]:>5g} {k[0]+k[1]:>5g} {w:>3}  {fmt(R):>7s} {fmt(Z):>7s}")
print("\nPublished: KM 1/9 and 1/12; BS 1/7 and 1/9.  BS: 1/7 'natural limit of these methods'; 1/3 (or 1/4) 'limit of any")
print("density increment argument with Bohr sets'.  Raghavan 2026 (arXiv 2603.27045, abstract only): Z exponent 1/6 up to log log N.")
