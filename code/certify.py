"""M03 v1. Exact binary-input arithmetic and outward reporting for the RQ2 rule.
Only observed numbers, tuning inputs and learned contrasts enter this module.
"""
import csv
from fractions import Fraction as F
from functools import lru_cache
from math import inf, isfinite, isqrt, nextafter
import sys

def require(ok):
    if not ok:
        raise ArithmeticError("cannot certify")

def updiv(x, y):
    return -((-x)//y)

def root_interval(r, bits=160):
    """Rational inclusive bounds. Exact for a rational square."""
    p, q = r.numerator, r.denominator
    a,b = isqrt(p),isqrt(q)
    if a*a==p and b*b==q:
        t=F(a,b)
        return t,t
    scale=1 << max(bits, bits+(q.bit_length()-p.bit_length())//2)
    n=isqrt((p*scale*scale)//q)
    return F(n,scale), F(n+1,scale)

@lru_cache(None)
def normalizer(bits):
    # Machin identity, bounding each term and the alternating remainder.
    S=1<<bits
    def atan_inv(n):
        a=b=j=0
        power=n
        while True:
            d=power*(2*j+1)
            if d>S:
                return a-1,b+1
            v=(-1 if j%2 else 1)*S
            a+=v//d
            b+=updiv(v,d)
            power*=n*n
            j+=1
    a,b=atan_inv(5)
    c,d=atan_inv(239)
    return isqrt(2*(16*a-4*d)*S),isqrt(2*(16*b-4*c)*S)+1

def compare_cdf(z, alpha, bits):
    """Compare integral from 0 to z with (1/2-alpha/6)*sqrt(2*pi).
    Bounds are integers in units 2^-bits. z is a nonnegative dyadic.
    """
    S=1<<bits
    v,w=normalizer(bits)
    target=F(1,2)-alpha/6
    zS=z*S
    require(zS.denominator==1 and 0<=z<=40)
    a=b=zS.numerator
    lo=hi=a
    p,q=z.numerator**2,2*z.denominator**2
    for j in range(1,6001):
        u=p*(2*j-1)
        d=q*j*(2*j+1)
        a,b=a*u//d,updiv(b*u,d)
        if j%2: lo,hi=lo-b,hi-a
        else: lo,hi=lo+a,hi+b
        if j*q>2*p and b<=2:
            # From this point each term is no larger than its predecessor.
            lo,hi=lo-b,hi+b
            if hi<target*v: return -1
            if lo>target*w: return 1
            return 0
    raise ArithmeticError("series cap")

@lru_cache(128)
def quantile(alpha):
    require(0<alpha<1)
    bits=256
    if alpha<F(1,1<<80):
        bits=2880
    L,U=F(0),F(40)
    # Gaussian upper tail at 40 < exp(-800) < 2^-1080 for binary64 alpha.
    require(alpha>=F(1,1<<1074))
    for _ in range(119):
        mid=(L+U)/2
        # For ordinary alpha first obtain a uniform upper bracket of 10
        # or below if possible. Increase precision whenever signs overlap.
        direction=compare_cdf(mid,alpha,bits)
        if direction==0:
            direction=compare_cdf(mid,alpha,2880)
        if direction==0: break
        if direction>0: U=mid
        else: L=mid
    require(U-L<F(1,1<<108))
    return L,U

def rounded(q, side=0):
    """Convert exact rational to binary64, moving outward if requested."""
    f=float(q)
    require(isfinite(f))
    if (side<0 and f>q) or (side>0 and f<q):
        f=nextafter(f,inf if side>0 else -inf)
        require(isfinite(f))
    return f

def contrast(y):
    if len(y)==4: return tuple(y)
    A,B,C,D,E,G,J,K,H=y
    return ((A-B-D+E)/4,(2*J-2*K-A+B-D+E)/4,
            (2*C-2*G-A-B+D+E)/4,H-(J+K+C+G)/2+(A+B+D+E)/4)

def ridge(D,x,gamma):
    return max(F(-1),min(F(1),D*x/(D*D+gamma/2)))

def box(y,r):
    return tuple((v-r,v+r) for v in y[:3])

def classify(bounds):
    (ml,mu),(xl,xu),(ql,qu)=bounds
    if mu<=0 or qu<=0 or xl==xu==0: return "infeasible"
    if ml<=0: return "weak_signal"
    if xl<=0<=xu or ql<=0: return "closed_outer_bound"
    return "exact_box_image"

def value(y,a,l,m,x,q):
    """Visible bias and corrected value at delta=0, before any rounding."""
    D,X,Q,H=y
    v=(x-m*a)*(q-m*l)/m
    c=H-x*q/m+a*(q-Q)+l*(x-X)+a*l*(D-m)
    return v,c

def extrema(y,a,l,r):
    """Enclose global extremes over closed box. Never use relaxed points as witnesses."""
    (ml,mu),(xl,xu),(ql,qu)=box(y,r)
    ql=max(F(0),ql)
    entries=[]
    for x in {xl,xu}:
        for q in {ql,qu}:
            for m in {ml,mu}:
                entries.append(value(y,a,l,m,x,q))
            if a*l==0: continue
            sq=x*q/(a*l)
            # Test membership before taking an interval square root.
            if ml*ml<sq<mu*mu:
                D,X,Q,H=y
                for s in root_interval(sq):
                    # At this stationary point x*q/m=m*a*l.
                    entries.append((2*a*l*s-a*q-l*x,
                                    H+a*(q-Q)+l*(x-X)+a*l*(D-2*s)))
    vs,cs=zip(*entries)
    return min(vs),max(vs),min(cs),max(cs)

def feasible_points(y,a,l,r):
    """Use rational points strictly inside uncertain box faces for witnesses."""
    (ml,mu),(xl,xu),(ql,qu)=box(y,r)
    ql=max(F(0),ql)
    # Also try inward binary points so rounded witness displays remain usable.
    def options(L,U):
        pts=[(L+U)/2,L,U]
        for z,s in ((L,1),(U,-1)):
            q=F(rounded(z,s))
            if L<=q<=U: pts.insert(0,q)
        return list(dict.fromkeys(pts))
    for x in options(xl,xu):
        if not x: continue
        for q in options(ql,qu):
            if q<=0: continue
            ms=options(ml,mu)
            if a*l:
                sq=x*q/(a*l)
                if ml*ml<sq<mu*mu:
                    ms.extend(max(ml,min(mu,t)) for t in root_interval(sq))
            for m in ms:
                v,c=value(y,a,l,m,x,q)
                yield (m,x,q,v,c)

def sign(x):
    return (x>0)-(x<0)

def hx(x):
    if x is None: return "NA"
    if x==inf or x==-inf: return "Inf" if x>0 else "-Inf"
    return rounded(x).hex()

def blank(kind):
    return dict(kind=kind, decision=kind, reason={
        "infeasible":"no_signal_in_box_satisfies_model_restrictions",
        "weak_signal":"simultaneous_box_cannot_separate_signal_denominator_from_zero",
        "numeric_failure":"finite_bounds_or_witnesses_could_not_be_computed"}[kind],
        hit="unresolved",possible="unresolved",necessary="unresolved",
        bl=-inf,bu=inf,cl=-inf,cu=inf,ul=-inf,uu=inf,rl=-inf,ru=inf,
        margin_lo=-inf,margin_hi=inf, guard=kind)

def certified(y,a,l,gu,gt,sd,G,alpha,k):
    D,X,Q,H=y
    require(-1<=a<=1 and -1<=l<=1 and sd>=0 and gu>0 and gt>0 and G>=0 and 0<alpha<1)
    # Keep the existing learned contrasts. Also protect against the exact
    # analytical ridge solution (which may differ by a few binary ulps).
    fit=(a,l)
    ideal=(ridge(D,X,gu),ridge(D,Q,gt))
    t=H-a*Q-l*X+D*a*l
    ai,li=ideal
    ti=H-ai*Q-li*X+D*ai*li
    orig=sign(t-k)
    result=dict(t=t,t_low=rounded(min(t,ti),-1),t_high=rounded(max(t,ti),1),orig=orig,
                a_error=abs(a-ai),l_error=abs(l-li))
    if sd:
        zl,zu=quantile(alpha)
        ri,ro=sd*zl,sd*zu
    else: ri=ro=F(0)
    result.update(radius=rounded(ro,1),radius_low=rounded(ri,-1))
    small,large=box(y,ri),box(y,ro)
    for name,(L,U),center in zip("mxq",large,y):
        result[name+"l"]=rounded(L,-1)
        result[name+"u"]=rounded(U,1)
        if sd and (rounded(L)==rounded(center) or rounded(U)==rounded(center)):
            raise ArithmeticError("training radius lost in binary interface")
    kind=classify(large)
    if kind!=classify(small): raise ArithmeticError("box touches unresolved domain boundary")
    if kind in ("weak_signal","infeasible"):
        return result|blank(kind)
    # Both reported and exact-formula weights are held fixed over the box.
    ex=[extrema(y,u,v,ro) for u,v in dict.fromkeys((fit,ideal))]
    vl=min(e[0] for e in ex)
    vu=max(e[1] for e in ex)
    low=min(e[2] for e in ex)
    high=max(e[3] for e in ex)
    result.update(kind=kind,vl=rounded(vl,-1),vu=rounded(vu,1))
    if G==inf:
        bl=cl=ul=rl=-inf
        bu=cu=uu=ru=inf
    else:
        if G and (rounded(vl-G)==rounded(vl) or rounded(vu+G)==rounded(vu)):
            raise ArithmeticError("extrapolation radius lost in binary interface")
        bl,bu,cl,cu=vl-G,vu+G,low-G,high+G
        ru=max(abs(bl),abs(bu))
        rl=-ru
        ul,uu=min(t,ti)-ru,max(t,ti)+ru
    def wire(q,s):
        return q if abs(q)==inf else rounded(q,s)
    for name,p in (("b",(bl,bu)),("c",(cl,cu)),("r",(rl,ru)),("u",(ul,uu)),
                   ("margin_",(cl-k,cu-k))):
        for field,z,s in zip(("l","u"),p,(-1,1)):
            result[name+field if name!="margin_" else name+("lo" if s<0 else "hi")]=wire(z,s)
    # Require the outward binary report itself to clear k. Keep the G1
    # near-tie abstention convention in addition to the rigorous enclosure.
    def side(L,U):
        if L==U==k: return 0
        if L<=k<=U: return None
        endpoint=wire(L,-1) if L>k else wire(U,1)
        margin=F(endpoint)-k
        if abs(margin)<=max(abs(t),abs(k),abs(F(endpoint)))*F(32,1<<52):
            return None
        return sign(margin)
    s=side(cl,cu)
    u=side(ul,uu)
    raw_clear=(orig==sign(ti-k)==sign(F(rounded(t))-k))
    if not raw_clear: s=None
    # Frozen G3 nesting guard, without reusing a point estimate rounded twice.
    if u!=s or not u: u=None
    pts=list(feasible_points(y,a,l,ri))
    require(pts)
    signs={sign(pt[3]) for pt in pts}
    # A zero factor requires x=m*a or q=m*l with the open restrictions.
    (mi,mj),(xi,xj),(qi,qj)=small
    zero=(a!=0 and max(xi,min(a*mi,a*mj))<=min(xj,max(a*mi,a*mj))) or (
          l>0 and max(qi,l*mi)<=min(qj,l*mj))
    result.update(neg=int(-1 in signs),pos=int(1 in signs),
                  zero="yes" if zero else ("no" if vl>0 or vu<0 else "unresolved"))
    inside={}
    for m,x,q,v,c in pts:
        # Test equality by solving for delta exactly. It may be interior.
        shifts=[F(0)]
        if G==inf: shifts.extend((c-k-1,c-k+1))
        else: shifts.extend((-G,G))
        if abs(c-k)<=G: shifts.append(c-k)
        for delta in shifts:
            z=c-delta
            sg=sign(z-k)
            if sg not in inside:
                inside[sg]=(m,x,q,v,delta,v+delta,z,x*q/m+delta)
        if len(inside)==3: break
    hit="unresolved"
    if 0 in inside or (kind=="exact_box_image" and -1 in inside and 1 in inside):
        hit="yes"
    elif cl>k or cu<k:
        hit="no"
    poss=nec="unresolved"
    if not raw_clear:
        pass
    elif not orig:
        poss=nec="not_applicable"
    else:
        if -orig in inside:
            poss="yes"
            witness=inside[-orig]
            for field,z in zip(("m","x","q","B_visible","delta0","B","corrected","h"),witness):
                result["w_"+field]=z
            result["w_exact"]=",".join(str(z) for z in witness)
        elif (orig==1 and cl>=k) or (orig==-1 and cu<=k):
            poss="no"
        if s==-orig: nec="yes"
        elif hit=="yes" or orig in inside or poss=="no": nec="no"
    two=(-1 in inside and 1 in inside)
    if s is None:
        decision="abstain"
        if not raw_clear or cl>k or cu<k: reason="boundary_within_numerical_tolerance"
        elif two: reason="feasible_corrected_values_on_both_sides"
        elif hit=="yes": reason="threshold_is_reachable"
        elif kind=="closed_outer_bound": reason="outer_bound_includes_threshold_without_decisive_witnesses"
        else: reason="boundary_within_numerical_tolerance"
    else:
        decision=("at_threshold" if s==0 else "depart_from_threshold" if not orig
                  else "retain" if s==orig else "reverse")
        reason=dict(at_threshold="all_corrected_values_equal_threshold",
                    depart_from_threshold="original_at_threshold_correction_set_strictly_on_one_side",
                    retain="correction_set_entirely_on_original_side",
                    reverse="correction_set_entirely_on_opposite_side")[decision]
    if kind=="exact_box_image" and orig and raw_clear:
        result["breakdown"]=rounded(max(F(0),low-k if orig>0 else k-high),-1)
        # Inner feasible points bound the minimum adverse margin from above.
        # Report the larger of the two bounds to cover both weight evaluations.
        best=min(orig*(pt[4]-k) for pt in pts)
        if fit!=ideal:
            best_i=min(orig*(value(y,ai,li,*pt[:3])[1]-k) for pt in pts)
            best=max(best,best_i)
        result["breakdown_hi"]=rounded(max(F(0),best),1)
    result.update(side=s,unsigned=u,decision=decision,reason=reason,hit=hit,
                  possible=poss,necessary=nec,guard="outward" if raw_clear else "raw_uncertain")
    # Retain legacy non-assertion of auxiliary flags on unresolved numerical ties.
    if not raw_clear or (s is None and (cl>k or cu<k)):
        result.update(hit="unresolved",possible="unresolved",necessary="unresolved")
        for name in list(result):
            if name.startswith("w_"): del result[name]
        if not raw_clear: result["orig"]=None
    if result["hit"]=="yes" and 0 in inside:
        result["contact"]=",".join(str(z) for z in inside[0])
    return result

NUM=("t t_low t_high orig a_error l_error radius radius_low ml mu xl xu ql qu vl vu "
     "bl bu cl cu rl ru ul uu margin_lo margin_hi side unsigned breakdown breakdown_hi "
     "w_m w_x w_q w_B_visible w_delta0 w_B w_corrected w_h neg pos").split()
TEXT="kind decision reason hit possible necessary guard w_exact zero contact".split()

def run(line):
    z=line.split()
    y=contrast([F(float.fromhex(w)) for w in z[8:]])
    pars=[F(float.fromhex(w)) if w!="Inf" else inf for w in z[:8]]
    try:
        out=certified(y,*pars)
        for name in NUM:
            if name.startswith("w_") and name in out: rounded(out[name])
        return out
    except (ArithmeticError,ValueError) as e:
        return blank("numeric_failure")|{"guard":str(e) or type(e).__name__}

if __name__=="__main__":
    with open(sys.argv[1]) as inp,open(sys.argv[2],"w",newline="") as out:
        writer=csv.writer(out,delimiter="\t",lineterminator="\n")
        writer.writerow(["id"]+NUM+TEXT)
        for i,line in enumerate(inp,1):
            z=run(line)
            writer.writerow([i]+[hx(z.get(n)) for n in NUM]+[z.get(n,"NA") for n in TEXT])

