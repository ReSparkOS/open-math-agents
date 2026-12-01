#!/usr/bin/env python3
"""
Deterministic matrix-parabola counterexample refuting Lemma C (board 0366) on F_3^n.

Construction:
  Let K >= 2, d1 >= 1, b >= 2 with q = 3^b >= K^2, H = F_3^d1 (M_H = 3^d1), and
      G = H^(K x K) x F_q x F_q  ~=  F_3^(K^2 * d1 + 2*b).
  For x in H^(K x K), let N_zero(x) = |{(i, j) in {1..K}^2 : x_{i,j} = 0}|.
  Fix K^2 distinct elements c_1, ..., c_{K^2} in F_q.
  - Endpoints:
      R_i = {x in H^(K x K) : x_{i,1} = ... = x_{i,K} = 0}   (1 <= i <= K)
      C_j = {x in H^(K x K) : x_{1,j} = ... = x_{K,j} = 0}   (1 <= j <= K)
      A1 = (union_{i=1}^K R_i) x F_q^2,   A2 = (union_{j=1}^K C_j) x F_q^2.
  - Set A:
      A = {(x, t, u) in H^(K x K) x F_q x F_q : u - t^2 in {c_r : 1 <= r <= N_zero(x)}}.

Part 1: Brute-force multidimensional FFT vs exact rational closed forms on
        G = F_3^8 (|G| = 6,561) and G = F_3^12 (|G| = 531,441).
Part 2: Non-asymptotic verification of all hypotheses ('ff' and 'gen'), failure of Case A
        at M = 2^14 * sigma', and the chi^2 -> atom -> KL -> Shannon subadditivity lower bound
        log(|G| / |X0|) = Omega(L^4 / log L) >> L^3.

Usage:
  python matrix_parabola_counterexample.py
"""

from fractions import Fraction as Fr
import math
import numpy as np


def gf9_square(t0, t1):
    """Square (t0 + t1*i)^2 in GF(3^2) = F_3[i]/(i^2 + 1)."""
    return (t0 * t0 - t1 * t1) % 3, (2 * t0 * t1) % 3


def exact_closed_forms(K, d1, b):
    M_H = 3**d1
    q = 3**b
    assert q >= K * K
    alpha = Fr(K * K, M_H * q)
    alpha1 = 1 - (1 - Fr(1, M_H**K)) ** K
    theta_K = Fr(K * (M_H**K - 1) ** (K - 1), (M_H ** (K * K)) * alpha1)
    F0 = 1 + Fr(M_H - 1, K**4) * (theta_K**2)
    hatF_wt1 = Fr(1, K**6) * (theta_K**2)
    f1_by_m = {m: 1 + Fr(theta_K * (m * M_H - K * K), K**3) for m in range(K * K + 1)}
    RA_by_m = {m: 1 - Fr(1, K * K) + Fr(M_H * m, K**4) for m in range(K * K + 1)}
    return {
        "M_H": M_H,
        "q": q,
        "alpha": alpha,
        "alpha1": alpha1,
        "theta_K": theta_K,
        "F0": F0,
        "hatF_wt1": hatF_wt1,
        "f1_by_m": f1_by_m,
        "RA_by_m": RA_by_m,
    }


def brute_fft_verify(K, d1, b=2):
    assert b == 2, "Brute FFT helper uses explicit GF(9) = F_3[i]/(i^2 + 1)"
    ef = exact_closed_forms(K, d1, b)
    n_F3 = K * K * d1 + 4
    dims = (3,) * n_F3
    N = 3**n_F3

    coords = np.indices(dims).reshape(n_F3, N).T
    block_zero = np.zeros((N, K * K), dtype=bool)
    for idx_b in range(K * K):
        sl = coords[:, idx_b * d1 : (idx_b + 1) * d1]
        block_zero[:, idx_b] = np.all(sl == 0, axis=1)
    N_zero = np.sum(block_zero, axis=1)

    t0, t1, u0, u1 = coords[:, -4], coords[:, -3], coords[:, -2], coords[:, -1]
    sq0, sq1 = gf9_square(t0, t1)
    c_index = ((u0 - sq0) % 3) + 3 * ((u1 - sq1) % 3)

    A_mask = c_index < N_zero
    R_masks = [np.all(block_zero[:, [i * K + j for j in range(K)]], axis=1) for i in range(K)]
    C_masks = [np.all(block_zero[:, [i * K + j for i in range(K)]], axis=1) for j in range(K)]
    A1_mask = np.any(R_masks, axis=0)
    A2_mask = np.any(C_masks, axis=0)

    muA = A_mask.astype(np.float64) / np.mean(A_mask)
    mu1 = A1_mask.astype(np.float64) / np.mean(A1_mask)
    mu2 = A2_mask.astype(np.float64) / np.mean(A2_mask)

    def conv(f, g):
        return (np.fft.ifftn(np.fft.fftn(f.reshape(dims)) * np.fft.fftn(g.reshape(dims))) / N).real.reshape(-1)

    def refl(f):
        a = f.reshape(dims)
        idx = tuple((-np.arange(3)) % 3 for _ in range(n_F3))
        return a[np.ix_(*idx)].reshape(-1)

    def dconv(f, g):
        return conv(refl(f), g)

    RA = dconv(muA, muA)
    D12 = dconv(mu1, mu2)
    D11 = dconv(mu1, mu1)
    D22 = dconv(mu2, mu2)
    f1 = conv(muA, refl(mu1))
    g2 = conv(muA, refl(mu2))
    F = conv(RA, D12)
    hatF = (np.fft.fftn(F.reshape(dims)) / N).real.reshape(-1)

    w1_nonzero = (t0 != 0) | (t1 != 0)
    RA_pred = np.array([float(ef["RA_by_m"][int(m)]) for m in N_zero])
    f1_pred = np.array([float(ef["f1_by_m"][int(m)]) for m in N_zero])

    block_freq_nz = np.zeros((N, K * K), dtype=bool)
    for idx_b in range(K * K):
        sl = coords[:, idx_b * d1 : (idx_b + 1) * d1]
        block_freq_nz[:, idx_b] = np.any(sl != 0, axis=1)
    freq_block_wt = np.sum(block_freq_nz, axis=1)
    xi_zero = np.all(coords[:, -4:] == 0, axis=1)

    wt1_mask = (freq_block_wt == 1) & xi_zero
    zero_mask = (freq_block_wt == 0) & xi_zero
    other_mask = ~(wt1_mask | zero_mask)

    checks = {
        "alpha_exact": abs(float(np.mean(A_mask)) - float(ef["alpha"])),
        "alpha1_exact": abs(float(np.mean(A1_mask)) - float(ef["alpha1"])),
        "alpha2_exact": abs(float(np.mean(A2_mask)) - float(ef["alpha1"])),
        "f1_eq_g2": float(np.max(np.abs(f1 - g2))),
        "f1_closed_form": float(np.max(np.abs(f1 - f1_pred))),
        "RA_on_w1_nonzero": float(np.max(np.abs(RA[w1_nonzero] - RA_pred[w1_nonzero]))),
        "F0_closed_form": abs(float(F[0]) - float(ef["F0"])),
        "hyp4_D11_eq_F0": abs(float(np.mean(RA * D11)) - float(ef["F0"])),
        "hyp4_D22_eq_F0": abs(float(np.mean(RA * D22)) - float(ef["F0"])),
        "hatF_wt1_closed_form": float(np.max(np.abs(hatF[wt1_mask] - float(ef["hatF_wt1"])))),
        "hatF_zero_elsewhere": float(np.max(np.abs(hatF[other_mask]))),
        "D12_zero_on_m0": float(np.mean(np.abs(D12[N_zero == 0]))),
    }
    max_err = max(checks.values())
    assert not np.array_equal(A1_mask, A2_mask)
    assert float(ef["theta_K"]) <= 1.0
    assert max_err < 1e-11, f"Failed check: {checks}"
    print(
        f"[Part 1 FFT] K={K}, d1={d1}, b={b} (G=F_3^{n_F3}, |G|={N:6d}) | "
        f"F(0)={float(ef['F0']):.6f}, theta_K={float(ef['theta_K']):.6f}, max_err={max_err:.2e} -> ALL OK"
    )


def rigorous_counterexample_table():
    print("\n=== Part 2: Non-Asymptotic Refutation of Lemma C (at M = 2^14 * sigma', both 'ff' and 'gen') ===")
    print(
        f"{'L':>9s} | {'K':>11s} | {'d1':>3s} | {'sigma_p':>7s} | {'C1_req':>6s} | "
        f"{'f1(m=1)/M':>10s} | {'light':>6s} | {'min_logX0':>12s} | {'min_logX0/L^3':>13s}"
    )
    print("-" * 106)

    M_mult = 2.0**14
    for p_exp in [13, 15, 16, 17, 18, 20, 22]:
        L_tar = float(2**p_exp)
        K = int(L_tar * L_tar / (16.0 * (math.log(L_tar) / math.log(3.0))))
        d1 = math.ceil(math.log(32.0 * (K**4)) / math.log(3.0))
        M_H = 3**d1
        lam = M_H / float(K**4)  # lam in [32, 96)

        b = max(14, int(L_tar / math.log(3.0)))
        L = math.log(2.0) + math.log(lam) + 2.0 * math.log(K) + b * math.log(3.0)

        # Hypothesis 1 ('ff' and 'gen'):
        # On m(z) >= 1 and w1 != 0, R_A = 1 - 1/K^2 + lam*m(z) >= 1 - 1/K^2 + lam.
        min_RA = 1.0 - 1.0 / (K * K) + lam
        sigma_p = min_RA / (1.0 - 2.0**-10)
        sigma_pp = sigma_p / 8.0  # since sigma_p > 33 > 8*(1 + 2^-9)
        assert sigma_p >= 1.0 + 2.0**-3
        assert 1.0 - 3.0 ** (-b) >= 1.0 - 2.0**-12

        # Hypothesis 2:
        # alpha1 = 1 - (1 - M_H^-K)^K >= K * M_H^-K * (1 - K * M_H^-K)
        log_2_inv_alpha1 = math.log(2.0) + K * d1 * math.log(3.0) - math.log(K) + 1e-12
        C1_req = log_2_inv_alpha1 / (L * L)

        # Hypothesis 4 ('ff' and 'gen'):
        # <R_A, R_11> = <R_A, R_22> = F(0) = 1 + ((M_H - 1)/K^4) * theta_K^2 <= 1 + lam < 2 * sigma_p
        F0_upper = 1.0 + (M_H - 1) / float(K**4)
        assert F0_upper < 2.0 * sigma_p

        # Case A fails strictly:
        M_cut = M_mult * sigma_p
        theta_K_lower = 1.0 - K * (M_H ** (-K))
        f1_m1 = 1.0 + theta_K_lower * (M_H - K * K) / float(K**3)
        assert f1_m1 > M_cut
        light_val = (1.0 - K * K / float(M_H)) * ((1.0 - theta_K_lower / K) ** 2)
        assert light_val < 1.0 < sigma_pp

        # Rigorous chi^2 -> atom -> KL -> Shannon subadditivity lower bound on log(|G| / |X0|):
        # 1. (nu * F)(0) - 1 <= (theta_K^2 / K^6) * sum_c chi^2(p_c) <= (1 / K^6) * sum_c chi^2(p_c)
        #    since theta_K <= 1 and |hat_mu_X0|^(2k) <= |hat_mu_{p_c}|^2 for all k >= 1.
        target_excess = (1.0 - 2.0**-11) * sigma_pp - 1.0
        #    Hence sum_c chi^2(p_c) >= K^6 * target_excess = K^2 * M_H * (target_excess / lam).
        eta = target_excess / lam  # > 99/1024 ~ 0.09668 for all lam >= 32, K >= 2
        assert eta > 99.0 / 1024.0

        # 2. Since 0 <= chi^2(p_c) <= M_H * ||p_c||_inf - 1 < M_H for every coordinate c in {1..K}^2,
        #    the heavy coordinate set C_heavy = {c : chi^2(p_c) >= (eta/2) * M_H} satisfies:
        #        |C_heavy| * M_H + K^2 * (eta/2) * M_H > K^2 * eta * M_H  ==>  |C_heavy| > (eta/2) * K^2.
        # 3. Every c in C_heavy has an atom a_c = ||p_c||_inf >= (chi^2(p_c) + 1)/M_H > eta/2.
        #    Maximizing H(p_c) at fixed max-atom a_c spreads 1 - a_c uniformly across M_H - 1 points:
        #        H(p_c) <= h_2(a_c) + (1 - a_c)*log(M_H - 1) <= log(2) + (1 - a_c)*log(M_H),
        #    so D_KL(p_c || Unif_H) = log(M_H) - H(p_c) >= (eta/2)*log(M_H) - log(2).
        kl_per_heavy_coord = 0.5 * eta * (d1 * math.log(3.0)) - math.log(2.0)
        assert kl_per_heavy_coord > 0.0

        # 4. By Shannon entropy subadditivity on G = H^(K x K) x F_q^2:
        #        log(|G| / |X0|) >= sum_{c in C_heavy} D_KL(p_c || Unif_H)
        min_log_X0 = (0.5 * eta * (K * K)) * kl_per_heavy_coord
        ratio_L3 = min_log_X0 / (L**3)

        print(
            f"{int(L):9d} | {K:11d} | {d1:3d} | {sigma_p:7.2f} | {C1_req:6.4f} | "
            f"{f1_m1 / M_cut:10.2f} | {light_val:6.4f} | {min_log_X0:12.2e} | {ratio_L3:13.3f}"
        )


if __name__ == "__main__":
    brute_fft_verify(K=2, d1=1, b=2)
    brute_fft_verify(K=2, d1=2, b=2)
    rigorous_counterexample_table()
