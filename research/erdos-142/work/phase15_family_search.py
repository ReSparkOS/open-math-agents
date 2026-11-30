"""Floating discovery of two-score family parameters. Certification is separate."""

import numpy as np
from scipy.optimize import differential_evolution


def sheet_area(L, h, eta, u, t, lam, steps=320):
    a = (np.arange(steps)+.5)*(L-eta)/steps
    A = np.minimum(a/2, L-h)
    r = h*np.maximum(1/(L+u-A), lam/(t+L-h-A))
    threshold = np.minimum(r*(L+u-a), r*(t+L-a)/(r+lam))
    return np.maximum(0, np.minimum(h, L-a)-np.maximum(eta, threshold)).mean()*(L-eta)/4


def old_area(L):
    # With the maximal band and zero trims the two one-bit sheets exactly
    # replace the EHPS cap throughout the interval 1/6 <= L <= 1/2.
    h = L-1/6
    return 7/24 - (2*L*h-h*h)/4


def lower_odd_margin(L, h, eta, u, t, lam, steps=251):
    D = 2/3-L
    if 2*eta + D >= h:
        return np.inf
    n = np.linspace(2*eta+D, h, steps)
    m = (n-D)/2
    # The sign of the difference is homogeneous in normalization.
    ep = n*np.maximum(1/(L+u), lam/(t+L-n))
    mid = np.maximum(m/(u+m), lam*m/t)
    return np.min((ep-mid)/np.maximum(ep,1e-15))


def unpack(par):
    L, hpart, etap, logu, logt, loglam = par
    h = hpart*(L-1/6)
    return L,h,etap*h,np.exp(logu),np.exp(logt),np.exp(loglam)


def score(par, fixed=False):
    L,h,eta,u,t,lam = unpack(par)
    margin = lower_odd_margin(L,h,eta,u,t,lam)
    if margin < .00001:
        return -.29 + max(.00001-margin, 0)
    area = old_area(L) + ((L-eta)**2-(L-h)**2)/4
    return -(area+sheet_area(L,h,eta,u,t,lam))


if __name__ == "__main__":
    for seed in (1, 8, 25):
        result = differential_evolution(score, [(1/6+.0001,.5),(.75,1),(0,.05),
            (-10,0),(-10,0),(-7,7)], seed=seed, popsize=18, tol=1e-8,
            maxiter=550, workers=1, polish=False)
        pars = unpack(result.x)
        print(seed, -result.fun, pars, lower_odd_margin(*pars, 2001), flush=True)
