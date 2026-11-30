from math import log1p
from phase34_ridge_opt import value
from scipy.optimize import differential_evolution, minimize

def fast(z):
    L,d,h,Df,c,t=z
    T=L-.5;H=(3*L-1)/2;R=d-T/2+h
    D=Df*R; b=(1+L+R)/2
    if not 0<D<d or Df<.5 or Df>1 or R<=0:return 0
    loss=D*D/2+(T-H)*(D-H*log1p(D/H))
    old=value([L,d])+3*D*D/8-3*(D-R/2)**2/4-h*h/2-loss
    k=(2*b-t+2*c*t)/(2+t)
    l=2*b-1
    a=max(.5,2*c-1)
    if not a<l<k<b:return 0
    roof=lambda x:t*(1+x-2*c)
    inner=lambda x:(k-x)*roof((k+x)/2)+(b-k)*roof(k)/2
    x0=(2*l-t*(1-2*c))/(2+t)
    bonus=(l-x0)*roof(l)/2
    return old+(2*inner(a)+inner(l)+bonus)/4-t*(1-c)**2/2

def optimize(limits):
    res=differential_evolution(lambda z:-fast(z),limits,
                               seed=19,maxiter=240,popsize=10,tol=1e-10)
    from fractions import Fraction as F
    print(res.x,'b',(1+res.x[0]+res.x[1]-(res.x[0]-.5)/2+res.x[2])/2,
          'obj',-res.fun,[(str(F(float(y)).limit_denominator(1000))) for y in res.x],flush=True)
    return res
if __name__=='__main__':
    optimize([(.577,7/12),(.044,.05),(.001,.06),(.500000001,.99999999),(.56,.7),(.05,.4)])
    optimize([(.565,.59),(.04,.09),(.001,.06),(.500000001,.99999999),(.56,.7),(.05,.5)])
