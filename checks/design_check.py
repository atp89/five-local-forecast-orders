"""An independent Laurent polynomial test of the augmented designs of Section 7.
Python standard library only. Coefficients are pairs of rational numbers.
No list of surviving triangles or trigonometric simplify routine is used.
"""
from fractions import Fraction as F
from collections import defaultdict
from math import comb
from itertools import product

O=(0,0)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def scale(t,a):return (t*a[0],t*a[1])
def neg(a):return scale(-1,a)
def conj(a):return (a[0],-a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(p):return p[0]**2+p[1]**2
def det(p,q):return p[1]*q[0]-p[0]*q[1]
def power(k,j): # coefficient of the kth positive frequency in real-part convention
    if k>j or (j-k)%2:return O
    t=(j-k)//2
    return scale(F(2*(-1)**t*comb(j,t),2**j),[(1,0),(0,-1),(-1,0),(0,1)][j%4])
def delta(poly,index,c):
    if index==O:return
    if index<O:index=neg(index);c=conj(c)
    poly[index]=add(poly.get(index,O),c)
def clean(a):return {k:v for k,v in a.items() if v!=O}
def test(p,q,mutate=False):
    targetH={};targetR={};u={};i=5
    def addmode(a,b,c,phase):
        assert (a,b) not in u
        u[a,b]=(c,phase);u[-a,-b]=(conj(c),neg(phase))
    def gain(i):return F(i*i*(i*i-16),8)
    def mu(i):return -4*i*(F(1,i*i+16)-F(1,i*i))
    height=16*(p+1)
    for j in range(1,p*height+1):
        ind=(0,j//height) if j%height==0 else (j//16,0) if j%16==0 and j<=16*p else O
        addmode(0,j,(1,0),ind)
    cols=[]
    for w in [False,True]:
        for k in range(1,p+1):
            t=(0,k) if w else (k,0)
            h=height*k if w else 16*k
            a=neg(power(k,q)) if w else power(k,p)
            b=power(k,1) if w else O
            targetH[t]=a;targetR[t]=b
            if a==b==O:continue
            g1,g2=gain(i),gain(i+2)
            r=scale(1/(g1-g2),add(b,scale(-g2,a)))
            for l,c in [(i,r),(i+2,add(a,neg(r)))]:
                if c==O:continue
                A=scale(1/mu(l),c)
                if mutate and not cols:A=neg(A)
                addmode(l,0,(1,0),O);addmode(l,4,A,t);addmode(l,h,(1,0),t)
                cols.append((l,h))
            i+=4
    # Anchor triples must be constant under the full two-circle family.
    def locked(a,b):
        return add(u[a][1],u[b][1])==u[add(a,b)][1]
    assert locked((0,4),(0,4))
    for k in range(2,p+1):
        for v in [16,height]:assert locked((0,v),(0,(k-1)*v))
    for l,h in cols:
        for j in range(4,h-4,8):assert locked((0,j),(0,8))
        assert locked((l,0),(0,h)) and locked((l,4),(0,h-4))
    H={};R={};count=0
    # Vertical-vertical interactions have identically zero determinant.
    for a,b in product(u,repeat=2):
        if not (a[0] or b[0]):continue
        k=add(a,b)
        if k not in u:continue
        count+=1
        val=scale(F(det(a,b),norm(a)),mul(u[a][0],u[b][0]))
        ind=add(u[a][1],u[b][1])
        if k==(0,4):delta(H,ind,val)
        delta(R,add(ind,neg(u[k][1])),scale(norm(k),mul(val,conj(u[k][0]))))
    return (clean(H)==clean(targetH) and clean(R)==clean(targetR)),count
n=pairs=0
for p in range(1,9):
    for q in range(1,p+1):
        valid,count=test(p,q)
        assert valid and not test(p,q,True)[0]
        n+=1;pairs+=count
print("PASS",n,"designs and",n,"detected sign reversals")
print("ordered supported non-vertical-only interactions in valid designs",pairs)

