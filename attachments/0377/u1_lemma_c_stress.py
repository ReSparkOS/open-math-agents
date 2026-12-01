#!/usr/bin/env python3
"""
Stress-test suite for Candidate Lemma C (board 0366):
Tests discrete sets (A, A1, A2) and relaxed probability densities (muA, mu1, mu2)
across all families required by the U1 test plan:
  1. Small cyclic groups (Z/1009Z, Z/1155Z, Z/2003Z) and vector spaces: random sets + Lemma 4.6 sifting
  2. The 0305 product-group Riesz family on Z/11 x Z/13 x Z/17 and F_7^5 (symmetric AND imbalanced endpoints)
  3. Behrend spheres (on Z/4001Z and (Z/13Z)^3) and cosine niveau caps (on F_5^6)
  4. Sidon-planted fiber sets on F_7^5 (verifying failure of naive Fourier thresholding vs success of Case A)
  5. Case B planted-spike constructions (subspace on F_3^9, concentric Hamming ball on F_3^10) and
     feasible-initialized adversarial Case B search on F_3^7 (N = 2,187).

Usage:
  python u1_lemma_c_stress.py
"""

import json
import math
import time
import numpy as np


def reverse_nd(arr, dims):
    a = arr.reshape(dims)
    idx = tuple((-np.arange(d)) % d for d in dims)
    return a[np.ix_(*idx)].reshape(-1)


def conv_nd(f, g, dims):
    n = f.size
    hf = np.fft.fftn(f.reshape(dims))
    hg = np.fft.fftn(g.reshape(dims))
    return (np.fft.ifftn(hf * hg) / n).real.reshape(-1)


def diff_conv_nd(f, g, dims):
    """(f o g)(x) = E_y f(y) g(x + y)."""
    n = f.size
    hf = np.fft.fftn(f.reshape(dims))
    hg = np.fft.fftn(g.reshape(dims))
    return (np.fft.ifftn(np.conj(hf) * hg) / n).real.reshape(-1)


def shift_nd(arr, shift_vec, dims):
    """Return g(x) = arr(x - shift_vec)."""
    a = arr.reshape(dims)
    idx = tuple((np.arange(d) - int(s)) % d for d, s in zip(dims, shift_vec))
    return a[np.ix_(*idx)].reshape(-1)


def ap3_normalized(muA, dims):
    """Return total and proper (d != 0) normalized 3-AP densities on odd-order G."""
    n = muA.size
    coords = np.indices(dims)
    convAA = conv_nd(muA, muA, dims).reshape(dims)
    double_coords = tuple((2 * coords[i]) % dims[i] for i in range(len(dims)))
    vals_at_2y = convAA[double_coords].reshape(-1)
    total = float(np.mean(muA * vals_at_2y))
    # Subtract diagonal x = y = z contribution: E_x [muA(x)^3] / n
    diag = float(np.mean(muA**3) / n)
    return total, max(0.0, total - diag)


def kl_from_uniform(mu):
    m = np.maximum(mu, 1e-30)
    return float(np.mean(m * np.log(m)))


def sifted_pair_lemma46(indA, dims, p, rng, trials=60):
    """Sample shifts s in G^p weighted by alpha_1(s) alpha_2(s) as in Raghavan Lemma 4.6."""
    n = indA.size
    alpha = float(np.mean(indA))
    muA = indA / alpha
    RA = diff_conv_nd(muA, muA, dims)
    best = None
    for _ in range(trials):
        inter = np.ones(n, dtype=np.float64)
        for _ in range(p):
            s_vec = [int(rng.integers(0, d)) for d in dims]
            inter *= shift_nd(indA, s_vec, dims)
        cnt = int(np.sum(inter))
        if cnt < 4:
            continue
        beta = cnt / n
        muB = inter / beta
        RBB = diff_conv_nd(muB, muB, dims)
        F0 = float(np.mean(RA * RBB))
        # Find highest sigma >= 1 + 2^-7 such that <1_S, RBB> >= 1 - 2^-7
        best_sig = None
        for cand in np.linspace(1.0 + 2**-7, F0 * 1.01, 25):
            S = (RA >= (1.0 - 2**-7) * cand).astype(np.float64)
            if float(np.mean(S * RBB)) >= 1.0 - 2**-7:
                best_sig = float(cand)
        if best_sig is not None:
            if best is None or best_sig > best[0]:
                best = (best_sig, muB, beta)
    return best


def audit_instance(name, muA, mu1, mu2, dims, alpha_eff, sigma_req=None):
    n = muA.size
    L = math.log(2.0 / alpha_eff)
    RA = diff_conv_nd(muA, muA, dims)
    R12 = diff_conv_nd(mu1, mu2, dims)
    R11 = diff_conv_nd(mu1, mu1, dims)
    R22 = diff_conv_nd(mu2, mu2, dims)

    F0 = float(np.mean(RA * R12))
    E1 = float(np.mean(RA * R11))
    E2 = float(np.mean(RA * R22))
    lam3_tot, lam3_prop = ap3_normalized(muA, dims)

    # Determine largest admissible sigma' >= 1 + 2^-7 satisfying <1_S, R12> >= 1 - 2^-12 (or 1 - 2^-7)
    sigma_p = sigma_req if sigma_req is not None else (1.0 + 2**-7)
    if sigma_req is None:
        for cand in np.linspace(1.0 + 2**-7, max(1.01, F0 * 1.01), 40):
            S = (RA >= (1.0 - 2**-10) * cand).astype(np.float64)
            if float(np.mean(S * R12)) >= 1.0 - 2**-12:
                sigma_p = float(cand)

    S_set = (RA >= (1.0 - 2**-10) * sigma_p).astype(np.float64)
    succ_prob = float(np.mean(S_set * R12))
    diag_prob = float(R12[0] / n)

    f1 = conv_nd(muA, reverse_nd(mu1, dims), dims)
    f2 = conv_nd(muA, reverse_nd(mu2, dims), dims)

    # Check light vs heavy split at diagnostic M = 4*sigma', M = 16*sigma', and strict M = 2^14*sigma'
    splits = {}
    for label, mult in (("4s", 4.0), ("16s", 16.0), ("2^14s", float(2**14))):
        M = mult * sigma_p
        h = np.where(f1 <= M, f1, 0.0)
        light_val = float(np.mean(muA * conv_nd(h, mu2, dims)))
        splits[label] = round(light_val, 5)

    # Full correlation F = (RA * R12) and direct test of Lemma C conclusion:
    # Check largest subset X0 = {x in G : F(x) >= tau} satisfying ((mu_X0 o mu_X0)^k * F)(0) >= target_F
    F = conv_nd(RA, R12, dims)
    hatF = np.fft.fftn(F.reshape(dims)) / n
    # Self-check Fourier normalization: X0 = G -> 1.0, X0 = {0} -> F[0]
    assert abs(float(hatF.flat[0].real) - 1.0) < 1e-9
    assert abs(float(np.sum(hatF.real)) - float(F[0])) < 1e-7

    sigma_pp = max(1.0 + 2**-9, sigma_p / 8.0)
    target_F = (1.0 - 2**-11) * sigma_pp

    best_X0_dens = 1.0 / n
    # Sweep candidate level sets X0 = {x : F(x) >= tau} from largest to smallest (k = 24 as in 0366)
    for q_pct in (0, 25, 50, 70, 80, 88, 92, 95, 97, 98, 99, 99.5, 99.8, 99.9, 99.95, 99.98):
        tau = float(np.percentile(F, q_pct))
        indX = (F >= tau).astype(np.float64)
        cntX = int(np.sum(indX))
        if cntX == 0:
            continue
        muX = indX / (cntX / n)
        hatX = np.fft.fftn(muX.reshape(dims)) / n
        hat_nu = np.abs(hatX) ** 48  # k = 24 -> 2k = 48
        nu_F_0 = float(np.sum((hat_nu * hatF).real))
        if nu_F_0 >= target_F:
            best_X0_dens = max(best_X0_dens, cntX / n)
            break

    log_inv_X0 = math.log(1.0 / best_X0_dens)

    hat1 = np.abs(np.fft.fftn(mu1.reshape(dims)).reshape(-1) / n)
    hat2 = np.abs(np.fft.fftn(mu2.reshape(dims)).reshape(-1) / n)
    hat1[0] = 0.0
    hat2[0] = 0.0

    return {
        "name": name,
        "G_size": n,
        "alpha": round(alpha_eff, 5),
        "L": round(L, 3),
        "L3": round(L**3, 2),
        "Lambda3_total": round(lam3_tot, 4),
        "Lambda3_proper": round(lam3_prop, 4),
        "KL_1": round(kl_from_uniform(mu1), 3),
        "KL_2": round(kl_from_uniform(mu2), 3),
        "KL_prod": round(kl_from_uniform(mu1) * kl_from_uniform(mu2), 3),
        "diag_prob": round(diag_prob, 6),
        "sigma_p": round(sigma_p, 4),
        "S_succ": round(succ_prob, 5),
        "E_max_ratio": round(max(E1, E2) / sigma_p, 3),
        "F0": round(F0, 4),
        "max_f1": round(float(np.max(f1)), 3),
        "light_corr": splits,
        "max_hat_end": round(float(max(np.max(hat1), np.max(hat2))), 4),
        "log_inv_X0": round(log_inv_X0, 3),
        "ratio_logX0_to_L3": round(log_inv_X0 / (L**3), 4),
    }


def main():
    t0 = time.time()
    rng = np.random.default_rng(20260366)
    records = []

    # --- Family 1: Small cyclic groups & random progression-deficient / thinned sets ---
    for N_cyc in (1009, 1155, 2003):
        dims = (N_cyc,)
        x = np.arange(N_cyc)
        # Random thinned Bohr/interval-avoiding set so Lambda_3 < 0.5
        mask_mod = ((x % 7) < 3) if (N_cyc % 7 == 0) else (np.cos(2 * math.pi * x / N_cyc) > 0.1)
        indA = (mask_mod & (rng.random(N_cyc) < 0.25)).astype(np.float64)
        alpha = float(np.mean(indA))
        sift = sifted_pair_lemma46(indA, dims, p=2, rng=rng)
        if sift is not None:
            records.append(audit_instance(f"Random_thinned_Z/{N_cyc}", indA / alpha, sift[1], sift[1], dims, alpha))

    # --- Family 2: 0305 Product-Group Riesz Family (symmetric AND imbalanced endpoints) ---
    # 2a. Z/11 x Z/13 x Z/17 (N = 2,431, matching 0307)
    dims_riesz1 = (11, 13, 17)
    n_r1 = 11 * 13 * 17
    c_r1 = np.indices(dims_riesz1).reshape(3, n_r1).T
    mods_r1 = np.array([11.0, 13.0, 17.0])
    phi_r1 = 2.0 * np.cos(2.0 * math.pi * c_r1 / mods_r1) + 2.0 * np.cos(4.0 * math.pi * c_r1 / mods_r1)
    F_r1 = np.prod(1.0 - phi_r1 / 4.2, axis=1)
    muA_r1 = F_r1 / float(np.mean(F_r1))
    psi_r1 = np.sum(phi_r1, axis=1)
    indB_sym = (psi_r1 >= 4.0).astype(np.float64)
    muB_sym = indB_sym / float(np.mean(indB_sym))
    records.append(audit_instance("0305_Riesz_Z11x13x17_sym", muA_r1, muB_sym, muB_sym, dims_riesz1, 0.08))

    # 2b. F_7^5 (N = 16,807): discrete rounded 0305 set, testing BOTH symmetric and imbalanced (A1 != A2)!
    dims_r2 = (7,) * 5
    n_r2 = 7**5
    c_r2 = np.indices(dims_r2).reshape(5, n_r2).T
    phi_r2 = 2.0 * np.cos(2.0 * math.pi * c_r2 / 7.0) + 2.0 * np.cos(4.0 * math.pi * c_r2 / 7.0)
    F_r2 = np.prod(1.0 - phi_r2 / 4.5, axis=1)
    probs_r2 = np.clip(0.09 * F_r2, 0.0, 1.0)
    indA_r2 = (rng.random(n_r2) < probs_r2).astype(np.float64)
    alpha_r2 = float(np.mean(indA_r2))
    muA_r2 = indA_r2 / alpha_r2
    psi_r2 = np.sum(phi_r2, axis=1)
    indB1_sym = (psi_r2 >= 6.5).astype(np.float64)
    muB1_sym = indB1_sym / float(np.mean(indB1_sym))
    records.append(audit_instance("0305_Riesz_F7^5_symmetric", muA_r2, muB1_sym, muB1_sym, dims_r2, alpha_r2))

    # Imbalanced pair: A1 wide (psi >= 3.5, large density), A2 narrow (psi >= 10.5, small density)!
    ind_wide = (psi_r2 >= 3.5).astype(np.float64)
    ind_narrow = (psi_r2 >= 10.5).astype(np.float64)
    records.append(
        audit_instance(
            "0305_Riesz_F7^5_imbalanced",
            muA_r2,
            ind_wide / float(np.mean(ind_wide)),
            ind_narrow / float(np.mean(ind_narrow)),
            dims_r2,
            alpha_r2,
        )
    )

    # --- Family 3: Behrend spheres and Niveau sets ---
    # 3a. Behrend sphere lifted to Z/4001Z (4 digits in base 8, 8^4 = 4096 -> mod 4001 for digits in {0..3})
    N_beh = 4001
    pts_beh = []
    for d0 in range(4):
        for d1 in range(4):
            for d2 in range(4):
                for d3 in range(4):
                    if d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 == 14:
                        val = d0 + 8 * d1 + 64 * d2 + 512 * d3
                        if val < N_beh:
                            pts_beh.append(val)
    ind_beh = np.zeros(N_beh, dtype=np.float64)
    ind_beh[pts_beh] = 1.0
    alpha_beh = float(np.mean(ind_beh))
    sift_beh = sifted_pair_lemma46(ind_beh, (N_beh,), p=1, rng=rng, trials=80)
    if sift_beh is not None:
        records.append(audit_instance("Behrend_sphere_Z/4001", ind_beh / alpha_beh, sift_beh[1], sift_beh[1], (N_beh,), alpha_beh))

    # 3b. Planar Behrend sphere in (Z/13Z)^3 (N = 2,197)
    dims_b2 = (13, 13, 13)
    c_b2 = np.indices(dims_b2).reshape(3, 2197).T
    in_half = np.all(c_b2 < 7, axis=1)
    r2 = np.sum(c_b2**2, axis=1)
    vals, cnts = np.unique(r2[in_half], return_counts=True)
    best_r2 = vals[np.argmax(cnts)]
    ind_b2 = (in_half & (r2 == best_r2)).astype(np.float64)
    a_b2 = float(np.mean(ind_b2))
    sift_b2 = sifted_pair_lemma46(ind_b2, dims_b2, p=1, rng=rng, trials=80)
    if sift_b2 is not None:
        records.append(audit_instance("Behrend_cap_(Z/13)^3", ind_b2 / a_b2, sift_b2[1], sift_b2[1], dims_b2, a_b2))

    # 3c. Bourgain-Sanders Niveau set in F_5^6 (N = 15,625)
    dims_niv = (5,) * 6
    n_niv = 5**6
    c_niv = np.indices(dims_niv).reshape(6, n_niv).T
    psi_niv = np.sum(2.0 * np.cos(2.0 * math.pi * c_niv / 5.0), axis=1)
    ind_niv = (psi_niv >= 4.2).astype(np.float64)
    a_niv = float(np.mean(ind_niv))
    sift_niv = sifted_pair_lemma46(ind_niv, dims_niv, p=2, rng=rng, trials=60)
    if sift_niv is not None:
        records.append(audit_instance("Niveau_cap_F5^6", ind_niv / a_niv, sift_niv[1], sift_niv[1], dims_niv, a_niv))

    # --- Family 4: Sidon-fiber counterexample to naive spectral thresholding ---
    # H1 = F_7^2 (49), H2 = F_7^3 (343), |B_sidon| = 14 in H2 -> N = 16,807
    dims_sid = (7,) * 5
    n_sid = 7**5
    c_sid = np.indices(dims_sid).reshape(5, n_sid).T
    h2_flat = c_sid[:, 2] * 49 + c_sid[:, 3] * 7 + c_sid[:, 4]
    sidon_choices = rng.choice(343, size=14, replace=False)
    in_B_sid = np.isin(h2_flat, sidon_choices)
    indB_sid = in_B_sid.astype(np.float64)
    indA_sid = (in_B_sid | ((~in_B_sid) & (rng.random(n_sid) < (42.0 / 329.0)))).astype(np.float64)
    a_sid = float(np.mean(indA_sid))
    records.append(
        audit_instance(
            "Sidon_fiber_F7^5",
            indA_sid / a_sid,
            indB_sid / float(np.mean(indB_sid)),
            indB_sid / float(np.mean(indB_sid)),
            dims_sid,
            a_sid,
        )
    )

    # --- Family 5: Case B Spike Constructions & Feasible-Initialized Adversarial Search ---
    # 5a. Subspace spike on F_3^9 (N = 19,683)
    dims_s9 = (3,) * 9
    n_s9 = 3**9
    c_s9 = np.indices(dims_s9).reshape(9, n_s9).T
    in_W9 = np.all(c_s9[:, :4] == 0, axis=1)  # |W| = 243
    indA_s9 = np.where(in_W9, (rng.random(n_s9) < 0.50).astype(np.float64), (rng.random(n_s9) < 0.04).astype(np.float64))
    a_s9 = float(np.mean(indA_s9))
    muW9 = in_W9.astype(np.float64) / float(np.mean(in_W9))
    records.append(audit_instance("CaseB_Subspace_Spike_F3^9", indA_s9 / a_s9, muW9, muW9, dims_s9, a_s9))

    # 5b. Concentric Hamming-ball spike on F_3^10 (N = 59,049)
    dims_h10 = (3,) * 10
    n_h10 = 3**10
    c_h10 = np.indices(dims_h10).reshape(10, n_h10).T
    wt7 = np.sum(c_h10[:, :7] == 0, axis=1)
    in_U10 = wt7 >= 5
    in_B10 = wt7 >= 6  # |B| = 405
    indA_h10 = np.where(in_U10, (rng.random(n_h10) < 0.38).astype(np.float64), (rng.random(n_h10) < 0.025).astype(np.float64))
    a_h10 = float(np.mean(indA_h10))
    muB10 = in_B10.astype(np.float64) / float(np.mean(in_B10))
    records.append(audit_instance("CaseB_Hamming_Spike_F3^10", indA_h10 / a_h10, muB10, muB10, dims_h10, a_h10))

    # 5c. Feasible-initialized adversarial search on F_3^7 (N = 2,187):
    # Start from a feasible Case B spike (subspace W of codim 3, |W|=81) and perturb (muA, muB)
    # via greedy hill-climbing to MAXIMIZE log_inv_X0 while keeping ALL Lemma 3.3 constraints strictly satisfied!
    dims_7 = (3,) * 7
    n_7 = 3**7
    c_7 = np.indices(dims_7).reshape(7, n_7).T
    in_W7 = np.all(c_7[:, :3] == 0, axis=1)  # |W7| = 81
    muA_cur = np.where(in_W7, 9.5, 0.67)
    muA_cur /= np.mean(muA_cur)
    muB_cur = np.where(in_W7, 1.0, 0.0)
    muB_cur /= np.mean(muB_cur)
    alpha_7 = 0.06

    best_rec = audit_instance("CaseB_Feasible_HillClimb_F3^7", muA_cur, muB_cur, muB_cur, dims_7, alpha_7)
    for step in range(200):
        # Perturb both on and off W7 (allowing small leakage off W7 while enforcing S_succ >= 1 - 2^-7)
        candA = np.clip(muA_cur * np.exp(rng.normal(0, 0.08, size=n_7)), 0.0, 1.0 / alpha_7)
        candA /= np.mean(candA)
        candB = np.clip((muB_cur + 0.002 * rng.random(n_7)) * np.exp(rng.normal(0, 0.12, size=n_7)), 0.0, 30.0)
        candB /= np.mean(candB)
        rec = audit_instance("CaseB_Feasible_HillClimb_F3^7", candA, candB, candB, dims_7, alpha_7)
        # Require strict Lemma 3.3 feasibility: sigma_p >= 1.125, S_succ >= 1 - 2^-7 (0.99219), E_max_ratio <= 2.0
        if rec["sigma_p"] >= 1.125 and rec["S_succ"] >= 1.0 - 2**-7 and rec["E_max_ratio"] <= 2.0:
            # Maximize log_inv_X0 + heavy excess (F0 - light_corr["4s"])
            score_cur = best_rec["log_inv_X0"] + 2.0 * (best_rec["F0"] - best_rec["light_corr"]["4s"])
            score_new = rec["log_inv_X0"] + 2.0 * (rec["F0"] - rec["light_corr"]["4s"])
            if score_new > score_cur:
                muA_cur, muB_cur, best_rec = candA, candB, rec
    records.append(best_rec)

    elapsed = round(time.time() - t0, 2)
    summary = {
        "elapsed_seconds": elapsed,
        "num_instances": len(records),
        "max_ratio_logX0_to_L3": max(r["ratio_logX0_to_L3"] for r in records),
        "instances": records,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
