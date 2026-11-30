"""Exact scalar checks for arbitrary top masks and two old donor regions."""
from fractions import Fraction as Q

L, shift, e, eta = Q(153,265), Q(35,702), Q(1,10**12), Q(1,10**8)
D, b = Q(9,848), Q(1,365)
H, T = (3*L-1)/2, L-Q(1,2)
h, start, C = 3*L-Q(3,2), T+2*e-shift, L-e
r0 = Q(1,4)-L/2+shift+e/2
R = r0+b

def thickness(z):
    return T+z-(1+e)*H*(T+z-e/2)/(H+z-e)

def slope(z):
    return 1-(1+e)*H*(H-T-e/2)/(H+z-e)**2

def top_volume(d,r):
    return Q(3,8)*(d-eta)**2-Q(3,4)*max(0,d-r/2)**2

def main():
    assert 0 < eta < r0/2 < R/2 < D < R-eta
    assert 0 < H-T-e/2 and e < H
    assert 0 < thickness(0) < e and 0 < slope(0) <= slope(D) < Q(1,3)
    # For 0 <= z <= D: the full coordinate cuts use roof(a)=L-a,
    # roof(a/2)=H. Each individual inequality is affine in z.
    for z in (0,D):
        a=1-L-2*z
        assert 0<a<Q(1,2)
        assert L-a <= H and L-a <= h+a-start
        assert H <= L-a/2 and H <= h+a/2-start
        assert (1+e)*H*(C-a)/(C-a/2) > e
    # Below X the zero-sheet thickness is at most e, including its trim.
    for a in (1-L,Q(1,2)):
        for x in (a,a/2):
            assert L-x <= H and L-x <= h+x-start
        assert 0 < a/4 < C-a/2
    # Hessian of minus the active cap objective is at least I/5.
    diag1,diag2,cross = Q(3,4)-Q(1,5),Q(11,8)-Q(1,5),Q(-3,4)
    assert diag1>0 and diag1*diag2-cross**2>0
    d0=r0/2
    assert top_volume(d0,r0)>thickness(0)*d0+d0*d0/6
    assert top_volume(D,R)>thickness(0)*D+D*D/6+b*b/2+e/4
    gd=Q(3,4)*(D-eta)-Q(3,2)*(D-R/2)-thickness(D)
    gb=Q(3,4)*(D-R/2)-b
    assert gd<0<gb
    gain=Q(5,2)*gd**2
    assert gain < Q(15,10**14)
    print('width partial derivative',gd)
    print('notch partial derivative',gb)
    print('possible extra area at most',gain)
    print('possible extra area < 0.00000000000015')
    print('empty and small upper supports covered')

if __name__ == '__main__':
    main()
