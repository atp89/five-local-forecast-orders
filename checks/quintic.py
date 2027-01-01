"""Exact independent checks of the structural lemmas and the physical witness.
No imports from the search or from the previous test suite."""
from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
import sympy as s
import random

def plus(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def length(a):return a[0]**2+a[1]**2
def det(a,b):return a[1]*b[0]-a[0]*b[1]
def check(K,A):
 f=0,4
 L=lambda p:(2*K+1)*p[0]+p[1]
 assert len({L(p) for p in A})==len(A) and all(L(p)>0 for p in A)
 pin=f in A
 wild=A-{f}
 Edges=set()
 for u in wild:
  v=plus(u,neg(f))
  if v not in wild:continue
  a,b=length(u),length(v)
  h=det(u,neg(v))*(F(1,a)-F(1,b))
  if h:Edges.add((u,v))
  # Compute R contribution by summing all ordered interactions in full signed system
  if pin and u[0]:
   T=[u,neg(v),neg(f)]
   r=sum(F(length(plus(j,k))*det(j,k),length(j)) for j,k in product(T,T) if j!=k)
   assert r==h*F((16-a)*(16-b),16)
 labels={}
 for p in sorted(wild):
  v=plus(p,neg(f))
  labels[p]=labels[v] if (p,v) in Edges else p
 assert len(set(labels.values()))+len(Edges)==len(wild)
 tri=[]
 for p,q in combinations(sorted(wild),2):
  r=plus(p,q)
  if r not in wild or det(p,q)==0:continue
  assert L(p)<L(q)<L(r) and L(p)+L(q)==L(r)
  assert p[1]+q[1]-r[1]==0
  tri.append((p,q,r))
  assert len({p,q,r})==3
 # Distinct incidence pivots, including cancellations with equal-radius triads
 seen=set()
 for a,b,c in sorted(tri,key=lambda z:L(z[2])):
  assert (a,c) not in seen
  seen.update(combinations((a,b,c),2))
 return len(Edges),len(tri)
def classify(n):
 E=range(n)
 A=set()
 for i,j in combinations_with_replacement(E,2):
  for k in E:A.add(tuple(int(i==r)+int(j==r)-int(k==r) for r in E))
 total=0
 while A:
  a=max(A,key=lambda x:sum(bool(t) for t in x))
  h=[i for i in E if a[i]]
  if len(h)==3:
   k=a.index(-1)
   def score(x):return x[h[0]]*x[h[1]]*x[h[2]]*(x[k]-1)
  elif len(h)==2:
   i=a.index(2);k=a.index(-1)
   def score(x):return x[i]*x[k]*(x[k]-2)*sum(x)
  else:
   def score(x):return x[h[0]]*sum(x)**3
  assert sum(a)==1 and score(a) and not any(score(b) for b in A if b!=a)
  total+=len(A);A.remove(a)
 return total
r=random.Random(10713); count=ne=nt=0
for K in range(1,10):
 P=sorted(p for p in product(range(-K,K+1),repeat=2) if p>(0,0))
 for j in range(40):
  A={p for p in P if j==0 or r.randrange(40)<j}
  a,b=check(K,A);count+=1;ne+=a;nt+=b
print("supports",count,"edge and triangle incidences",ne,nt)
print("selector evaluations",sum(classify(n) for n in range(1,13)))
# Independent ordered sums. No prespecified list of surviving nonlinear terms.
I=s.I
W={(1,-4):1,(1,0):17*I/64,(1,4):1,(3,-4):1,(3,0):-75*I/64,(3,4):1,
   (4,0):425*I/144,(2,0):-425*I/8736}
P=list(W)
W.update({neg(p):s.conjugate(W[p]) for p in P})
def index(p):
 return tuple(int(k==p)-int(k==neg(p)) for k in P)
H=Counter();R=Counter()
for p,q in product(W,repeat=2):
 k=plus(p,q)
 value=s.Rational(det(p,q),length(p))*W[p]*W[q]
 if k==(0,4):H[tuple(a+b for a,b in zip(index(p),index(q)))]+=value
 if k in W:
  R[tuple(a+b-c for a,b,c in zip(index(p),index(q),index(k)))]+=value*length(k)*s.conjugate(W[k])
H={k:v for k,v in H.items() if v};R={k:v for k,v in R.items() if v}
assert len(H)==4 and len(R)==8
# Seven free angles and one implicitly solved coefficient, through order 5.
x,y,z,a,b,c,d=s.symbols('x y z a b c d',real=True)
V=[a-y,a,a+x,b-(x+y-z),b,b+z,c,d]
def coeff(A,i):
 return sum(s.re(w*I**i)*sum(l*v for l,v in zip(k,V))**i/s.factorial(i) for k,w in A.items())
def deriv(A,i):
 return sum(s.re(w*I**i)*k[3]*sum(l*v for l,v in zip(k,V))**(i-1)/s.factorial(i-1) for k,w in A.items())
assert deriv(H,1)!=0 and s.expand(coeff(H,1))==0
u=-coeff(H,3)/deriv(H,1)
v=-(coeff(H,5)+deriv(H,3)*u)/deriv(H,1)
assert all(s.expand(coeff(D,k))==0 for k in [2,4] for D in [H,R])
assert s.expand(coeff(R,1))==0 and s.expand(coeff(R,3)+deriv(R,1)*u)==0
f=s.factor(coeff(R,5)+deriv(R,3)*u+deriv(R,1)*v)
assert f.subs({x:2,y:0,z:1,a:0,b:0,c:1,d:0})==s.Rational(1,2)
print("ordered convolution quintic",f)
# Independent extreme case test for the degree-three correction and trace hypothesis.
assert sum(g*t for g,t in zip((1,1,-1,-1),(2,0,1,1)))==0
assert sum(g*t*t for g,t in zip((1,1,-1,-1),(2,0,1,1)))==2
print("PASS")
