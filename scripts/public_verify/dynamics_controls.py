"""Cross-check D2 on its native word, test what reaches V and vary D3 stationarity.

Fresh finite controls for this review. No production function is imported here.
"""
from itertools import product
from sympy import I, Matrix, Rational as R, diag, eye, exp, kronecker_product as kron
from sympy import diff, simplify, symbols, sqrt, log, pi

def one_pair():
    """Compose the local letters in the order of NativeFullPreparationRecord."""
    bits = tuple(product(range(2), repeat=3))  # A, B, M
    X = Matrix([[0,1],[1,0]])
    Z = diag(1,-1)
    V = ((1+I)*eye(2)+(1-I)*X)/2
    assert (V*V).expand() == X
    assert X*Z != Z*X
    bridge = "am mb am mb".split()
    toffoli = ["bv"]+bridge+["bvd"]+bridge+["av"]
    schedule = ["am","bm"]+toffoli+["az","bm","az","bm"]
    assert len(schedule)==17 and len(set(schedule))==7
    # Global matrices assembled from a controlling and a target bit.
    def controlled(ctrl,targ,U):
        def entry(i,j):
            x,y = bits[i],bits[j]
            if any(x[k]!=y[k] for k in range(3) if k!=targ):
                return 0
            return (U if y[ctrl] else eye(2))[x[targ],y[targ]]
        return Matrix(8,8,entry)
    letters = {}
    for c in set(schedule):
        ctrl,targ = (2,1) if c=="mb" else (int(c[0]=="b"),2)
        U = {"az":Z, "av":V, "bv":V, "bvd":V.H}.get(c,X)
        # Exact Hamiltonian realization for g*t=1. P acts on the target.
        P = (eye(2)-(Z if c=="az" else X))/2
        angle = {"av":-pi/2,"bv":-pi/2,"bvd":pi/2}.get(c,pi)
        assert P == P.H == P**2
        assert (U-eye(2)-(exp(-I*angle)-1)*P).expand().is_zero_matrix
        W = controlled(ctrl,targ,U)
        assert (W.H*W).expand()==eye(8)
        letters[c]=W
    def compose(word):
        result=eye(8)
        for c in word:
            result = (letters[c]*result).expand()
        return result
    assert compose(bridge)==controlled(0,1,X)
    W = compose(schedule)
    assert W==diag(eye(2),X,X,-X)
    assert all(compose(schedule[:i]+schedule[i+1:]) != W for i in range(len(schedule)))
    M0 = diag(1,0)
    def channel(Y):
        joint = W*kron(Y,M0)*W.H
        return Matrix(4,4,lambda i,j: sum(joint[2*i+k,2*j+k] for k in range(2)))
    G = Matrix([[1,0,0,0],[0,1,1,-1],[0,1,1,-1],[0,-1,-1,1]])
    for i,j in product(range(4), repeat=2):
        unit = eye(4)[:,i]*eye(4)[j,:]
        assert channel(unit) == unit*G[i,j]
        if (i==0)!=(j==0):
            assert G[i,j]==0
    rho=channel(Matrix.ones(4)/4)
    pt=Matrix(4,4,lambda i,j:rho[2*(i//2)+j%2,2*(j//2)+i%2])
    w=Matrix([-1,1,1,1])
    assert (w.T*pt*w)[0]==-R(1,2)
    assert pt.eigenvals()=={R(1,4):2,(1+sqrt(3))/4:1,(1-sqrt(3))/4:1}
    n=(sqrt(3)-1)/4
    assert n > R(1,100)+R(1,1000)
    # The generator parameters satisfy g*t=1 for all seven letters.
    r=symbols('r',positive=True)
    for g,t,positive in [(1,1,True),(R(1,100),100,False)]:
        assert g*t==1
        force=diff(-g/r,r).subs(r,1)
        if positive:
            assert force>R(1,40)+R(1,1000)
        else:
            assert force+R(1,1000)<=R(1,40)
    print("D2 17 letters, 16 matrix units. Sector split, N =",n,
          "with both force signs after rescaling durations.")

def finite_variation():
    p,q,t=symbols("p q t",positive=True)
    h=lambda x: -x*log(x)-(1-x)*log(1-x)
    V=p-2*t+2*(q+t)
    assert diff(V,t)==0
    S=h(p-2*t)+h(q+t)
    derivatives=[diff(x,t).subs(t,0) for x in (h(p-2*t),h(q+t),S)]
    for p0,k in ((R(1,4),-2*log(3)),(R(1,3),-2*log(2))):
        q0 = p0**2/(p0**2+(1-p0)**2)
        assert q0 == (R(1,10) if p0==R(1,4) else R(1,5))
        a,b,s=[simplify(d.subs({p:p0,q:q0})) for d in derivatives]
        assert simplify(a-k)==0 and simplify(b+k)==0 and s==0
        # The second base is a test of the formulas, not a second accepted instance.
        assert p0!=R(1,2) and simplify(h(p0)-h(R(1,2)))<0
        print("D3  p =",p0,"q =",q0,"area change =",a,"matter change =",b)
    assert simplify(derivatives[-1].subs({p:R(1,4),q:R(1,5)}))!=0
    Y=Matrix([[1,0]])
    assert Y*Matrix([0,5])==Matrix([0])
    assert (Y.col_join(Matrix([[0,1]]))).det()==1

if __name__=="__main__":
    one_pair()
    finite_variation()

