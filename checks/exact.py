"""Independent integer-convolution and incidence tests. Python 3, no dependencies."""
from math import lcm
from collections import Counter
import json
def run(bal):
    seed = 352768
    def rand(n):
        nonlocal seed
        seed=(seed*1664525+1013904223)%2**32
        return seed*n//2**32
    def turn(z,n):
        a,b=z
        return [(a,b),(-b,a),(-a,-b),(b,-a)][n%4]
    def mul(z,w):
        a,b=z
        c,d=w
        return (a*c-b*d,b*c+a*d)
    def conj(z):return z[0],-z[1]
    result=Counter()
    for K in range(4 if bal else 0,11 if bal else 13):
        U=[(a,b) for a in range(K+1) for b in range(-K if a else 1,K+1)]
        grid=[(a,b) for a,b in U if a and b>=4-K]
        L=lcm(16,*(a*a+b*b for a,b in U))
        def step(a,b,i,j):return int(a==i and b>=j and (b-j)%4==0)
        for a,b in grid:
            for i,j in grid:
                assert step(a,b,i,j)-step(a,b-4,i,j)==int((a,b)==(i,j))
                result["step_tests"]+=1
        for r in range(15 if bal else 18):
            result["cases"]+=1
            if bal:
                support=[(a,b) for a,b in U if (b==0 or abs(b)==4 and a<=(1 if r%3==0 else K))] 
                # Preserve U order, including the vertical sites.
                support=[(a,b) for a,b in U if ((a,b) in support if a else b<=3 or b==4 and r%2==0)]
            else:
                support=[(a,b) for a,b in U if (a or b!=4 or r%3!=0) and (r<2 or rand(100)<12+4*r)]
            z={}
            for a,b in support:
                if bal:
                    if not a:
                        u=rand(4)+1,rand(6)-3
                        if b==4:u=(3,2)
                    else:
                        u=(rand(4)+1,0) if b==0 else ((a if r%3==2 else 1),(1 if b>0 else -1)*(1 if r%3==2 else 1+r))
                        u=turn(u,(a*a+3*a)//2+r*a*a)
                else:
                    u=(rand(11)-5,0 if r%4==0 else rand(11)-5)
                    if u==(0,0):u=(1,0)
                z[a,b]=u
                z[-a,-b]=conj(u)
            if (0,4) not in z:result["missing_forced"]+=1
            H=P=0
            edges=[]
            for a,b in grid:
                if (a,b) not in z or (a,b-4) not in z:continue
                A,B=a*a+b*b,a*a+(b-4)**2
                m=-4*a*(L//A-L//B)
                q=mul(z[a,b],conj(z[a,b-4]))
                if b==2:
                    assert m==0
                    result["cancel"]+=1
                    continue
                edges.append((m*q[0],-m*q[1]))
                H+=m*q[0]
                P+=2*m*(16-A)*(16-B)*mul(q,conj(z.get((0,4),(0,0))))[0]
                result["edges"]+=1
            gs=[g for _,g in edges]
            cls="critical" if not any(gs) else "transverse" if sum(gs) else "balanced"
            result[cls]+=1
            if bal:
                assert cls=="balanced"
                h,g=edges[0]
                linear=any(g*b!=a*h for b,a in edges[1:])
                assert linear==(r%3==2) and (len(edges)==2)==(r%3==0)
                if not linear and len(edges)>2:
                    assert any(g1*g2*(g1+g2) for g1 in gs for g2 in gs if g1!=g2) or any(gs.count(a)>=2 and a for a in gs)
                result[["pair","proportional","nonproportional"][r%3]]+=1
            def direct(S,T):
                v={(a,b):u if not a and abs(b)==4 else turn(u,(1 if (a,b)>(0,0) else -1)*S+b*T)
                    for (a,b),u in z.items()}
                force=raw=forced=unforced=0
                for (a,b),x in v.items():
                    scale=L//(a*a+b*b)
                    for (c,d),y in v.items():
                        w=a+c,b+d
                        if w not in v and w!=(0,4):continue
                        coeff=(b*c-a*d)*scale
                        if not coeff:continue
                        q=mul(x,y)
                        if w==(0,4):force+=coeff*q[0]
                        if w not in v:continue
                        t=coeff*mul(q,conj(v[w]))[0]*(w[0]**2+w[1]**2)
                        raw+=t
                        if (not a and abs(b)==4) or (not c and abs(d)==4) or (not w[0] and abs(w[1])==4):forced+=t
                        else:unforced+=t
                        if S==T==0:result["ordered"]+=1
                assert H==force and P==16*forced and raw==forced+unforced
                return raw,unforced
            a,n=direct(0,0)
            b,c=direct(1,0)[0],direct(-1,0)[0]
            assert b+c-2*a==-2*n
            assert (a,n)==direct(0,1)
            result["wrong_sign_detected"]+=int(b+c-2*a!=2*n)
            result["drop_forced_detected"]+=int(P!=0)
    return dict(result)
if __name__=="__main__":
    assert __debug__
    for tag in [False,True]:print(json.dumps(run(tag),sort_keys=True))
