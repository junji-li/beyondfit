"""Independent rational enclosures. No library CDF or floating-point input.
This is a numerical cross-check, external to the Lean kernel."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from math import isqrt

getcontext().prec = 25

def atan_interval(x, n=60):
    total = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    step = (-1)**n*x**(2*n+1)/(2*n+1)
    return min(total,total+step), max(total,total+step)

def root_interval(x):
    unit = 10**45
    a = isqrt(x.numerator*unit**2//x.denominator)
    return F(a,unit), F(a+1,unit)

def normal_integral(x):
    # Integrate the exponential series from zero through nonnegative x.
    # From n onward the ratios are below x²/(2(n+1)), hence below one.
    n = 90
    assert 0 <= x <= 4 and x*x < 2*n
    term, total = x, F(0)
    for j in range(1,n+1):
        total += term
        term *= -x*x*F(2*j-1, 2*j*(2*j+1))
    return min(total,total+term), max(total,total+term)

def show(key, bounds):
    print(key, *(str(Decimal(v.numerator)/Decimal(v.denominator)) for v in bounds))

def main():
    a,b = atan_interval(F(1,5))
    c,d = atan_interval(F(1,239))
    pi = 16*a-4*d, 16*b-4*c
    # Prove both square-root enclosures by integer comparisons.
    L,U = root_interval(2*pi[0])[0], root_interval(2*pi[1])[1]
    assert L**2 <= 2*pi[0] <= 2*pi[1] <= U**2
    def area(x):
        left,right = normal_integral(F(x))
        return left/U, right/L
    tail = area(4)
    beta = 3-6*tail[1], 3-6*tail[0]
    mass = tuple(x+y for x,y in zip(area('1.872'),area(2)))
    M = 64/U, 64/L
    lo = (1-beta[1])*(mass[0]-F('.008')*M[1])/2
    hi = beta[1]+F('.004')*M[1]
    assert 0 <= beta[0] <= beta[1] <= F('.00019002746')
    assert mass[0] >= F('.9466465662') and M[1] <= F('25.53230595')
    assert lo > F('.3711235223') and hi < F('.1023192513')
    assert lo-hi > F('.2688')
    for key,val in [('beta',beta), ('central_mass',mass), ('density_cap',M),
                    ('coarse_lower, signed_upper, gap_lower',(lo,hi,lo-hi))]:
        show(key,val)
    # For iid noise, arctan(s_g / 1.5) has argument sqrt(217)/48.
    x,y = root_interval(F(217))
    iid = F(1,2)-atan_interval(y/48)[1]/pi[0], F(1,2)-atan_interval(x/48)[0]/pi[1]
    show('iid_formula',iid)
    assert F('.40521697') < iid[0] <= iid[1] < F('.40521699')
    print("PASS. Comparisons used fractions; printed decimals rounded.")
if __name__ == '__main__':
    main()
