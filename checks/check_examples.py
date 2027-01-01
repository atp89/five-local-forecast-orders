"""Reproduce the two tables and the exact factorization. Run with Python 3 and SymPy."""
import sympy as s
from itertools import product
from collections import defaultdict

I = s.I
f = (0,4)

def neg(p):
    return -p[0],-p[1]

def length(p):
    return p[0]**2+p[1]**2

def ordered(field):
    """Return dictionaries of phase -> complex amplitude BEFORE taking the real part."""
    H, R = defaultdict(int), defaultdict(int)
    u = {p:(s.sympify(v),s.sympify(t)) for p,(v,t) in field.items()}
    for p,(v,t) in list(u.items()):
        u[neg(p)] = s.conjugate(v),-t
    for p,q in product(u,repeat=2):
        k = p[0]+q[0],p[1]+q[1]
        m = s.Rational(p[1]*q[0]-p[0]*q[1],length(p))
        if not m or (k!=f and k not in u):
            continue
        v, t = m*u[p][0]*u[q][0], u[p][1]+u[q][1]
        if k==f:
            H[s.expand(t)] += v
        if k in u:
            R[s.expand(t-u[k][1])] += v*length(k)*s.conjugate(u[k][0])
    return H,R

def symmetric(D):
    out = defaultdict(int)
    for t,v in D.items():
        out[t] += v/2
        out[-t] += s.conjugate(v)/2
    return {k:s.expand(v) for k,v in out.items() if s.expand(v)!=0}

def sines(terms):
    out = defaultdict(int)
    for k,t in terms:
        out[s.expand(t)] += -I*k
    return symmetric(out)

a,b,c,l,x,y,z,w = s.symbols('a b c ell x y z w',real=True)
A,B = a+b-c,a-b+l
H,R = ordered({(1,-4):(1,a-y), (1,0):(17*I/64,a), (1,4):(1,a+x),
               (3,-4):(1,b-w), (3,0):(-75*I/64,b), (3,4):(1,b+z),
               (4,0):(425*I/144,c), (2,0):(-425*I/8736,l)})
assert symmetric(H)==sines([(1,x),(1,y),(-1,z),(-1,w)])
assert symmetric(R)==sines([(-1,A-y+z),(1,B-y+w),(1,A+x-w),(-1,B+x-z)])
D = (x+y-z-w)/2
U,V = A+(x-y+z-w)/2,B+(x-y+w-z)/2
# Expand 2 sin(D) (cos(U)-cos(V)) by complex exponential multiplication.
product_terms = defaultdict(int)
for sign,angle in [(1,U),(-1,V)]:
    for m,n in product([1,-1],repeat=2):
        product_terms[s.expand(m*D+n*angle)] += sign*m/(2*I)
assert symmetric(R)==dict(product_terms)
w1 = x+y-z
w3 = s.factor((w1**3-x**3-y**3+z**3)/6)
G = s.factor((-w3*(V**2-U**2)/2).subs(w,w1))
assert G.subs({x:2,y:0,z:1,a:0,b:0,c:1,l:0})==s.Rational(1,2)
print("Exact H, R and trigonometric factorization agree. Leading term",G)

F,T,W,t,v = s.symbols("F T W t v",real=True)
H,R = ordered({f:(F+I,0),(1,-3):(1,0),(3,-3):(1,0),
               (1,1):(t+I*T,0),(3,1):(v+I*W,0)})
assert s.expand(s.re(H[0])+8*t/5+8*v/15)==0
assert s.expand(s.re(R[0])+84*(F*t+T)/5-4*(F*v+W)/5)==0
expr = s.re(R[0]).subs({T:s.sqrt(a*a-t*t),W:s.sqrt(b*b-(y-3*t)**2),v:y-3*t})
for j,(aa,bb,yy,ff,lead) in enumerate([
    (1,1,0,1,-96*t/5),(1,1,0,0,24*t**2/5),
    (s.Rational(112,75),s.Rational(5,4),s.Rational(3,4),s.Rational(3,32),405*t**3/32),
    (s.Rational(7,3),1,0,0,-1944*t**4/245)],1):
    g=expr.subs({a:aa,b:bb,y:yy,F:ff})
    assert s.expand(s.series(g-g.subs(t,0),t,0,j+1).removeO()-lead)==0
    print("Order",j,"leading term",lead)
print("PASS")

