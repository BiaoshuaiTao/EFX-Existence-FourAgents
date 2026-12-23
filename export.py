"""Write arithmetic hints for the verified Lean reader. No soundness assumption here."""
from pathlib import Path
import sys,json,gzip,time,math,re
from collections import Counter
base=Path(__file__).resolve().parent
exact=base.parent/'exact'
sys.path.insert(0,str(exact))
from kernel import one,read_data
import algebra as alg
from functools import lru_cache
class Output(bytearray):
    def nat(self,a):
        assert isinstance(a,int) and a>=0 and a.bit_length()<=100
        if a>=32:self.more(a>>5)
        self.append(40+(a&31))
    def more(self,a):
        if a>=32:self.more(a>>5)
        self.append(72+(a&31))
    def integer(self,a):
        self.nat(-2*a-1 if a<0 else a*2)
    def many(self,xs,fn):
        self.nat(len(xs))
        for x in xs:fn(x)
    def vec(self,v):
        self.many(v,lambda t:(self.nat(t[0]),self.integer(t[1])))
    def vq(self,q):
        self.vec(q[0]);self.nat(q[1]-1)
    def cell(self,e):
        k,*xs=e
        self.nat(k)
        if k<2:pass
        elif k<4:self.nat(xs[0])
        elif k==4:self.vec(xs[0])
        elif k==5:self.many(xs[0],self.integer)
        elif k==6:self.integer(xs[0]);self.vq(xs[1]);self.vq(xs[2])
        else:raise ValueError(e)
    def init(self,u):
        k,*xs=u;self.nat(k)
        if k==0:self.integer(xs[0])
        elif k==1:self.nat(xs[0])
        elif k==2:self.nat(xs[0]);self.integer(xs[1])
        elif k==3:
            for x in xs:self.nat(x)
        elif k==4:self.many(xs[0],lambda a:(self.integer(a[0]),self.nat(a[1])))
        else:raise ValueError(u)
    def chain(self,xs):
        self.nat(xs[0]);self.many(xs[1:],lambda a:(self.nat(a[0]),self.integer(a[1])))
    def refute(self,data):
        a,b,c=data; self.many(a,self.init);self.many(b,self.chain);self.nat(c)
def numvar(name):
    if name[0]=='f':return 4*int(name[1:])+3
    if name[0]=='n':return 4*int(name[1:])
    assert name[0] in 'vm'
    i,j=map(int,name[1:].split('_'))
    return 4*(j*j+i if i<j else i*i+i+j)+1+int(name[0]=='m')
class Table:
    def __init__(self):
        self.index={};self.cells=[]
        self.put(0);self.put(1)
    def put(self,*e):
        if e not in self.index:
            self.index[e]=len(self.cells);self.cells.append(e)
        return self.index[e]
def make(a,f,lin,steps,end):
    # Original signed literals and real variables have separate namespaces.
    # Here they are put in dependency order in a single table.
    vs={v:k for k,v in f.terms.items()}
    dis={v:k for k,v in f.disjunctions.items()}
    bnames={v:int(k[1:]) for k,v in f.bools.items()}
    @lru_cache(None)
    def real(i):
        if i==0:return 0
        k=vs[i]
        if type(k) is str:return a.put(2,numvar(k))
        c,x,y=k
        return a.put(6,literal(c),ratvec(x),ratvec(y))
    def ratvec(x):
        d=math.lcm(*(k.denominator for j,k in x))
        return tuple(sorted((real(j),int(c*d)) for j,c in x if c)),d
    @lru_cache(None)
    def literal(i):
        if i<0:return -literal(-i)
        if i==1:return 1
        if i in dis:return a.put(5,tuple(sorted(literal(j) for j in dis[i])))
        if i in bnames:return a.put(3,bnames[i])
        return a.put(4,tuple(sorted((real(j),c) for j,c in f.vectors[i])))
    for j in range(1,f.bcount+1):literal(j)
    for j in range(1,f.vcount+1):real(j)
    roots=[literal(f.truth(e)) for e in f.roots]
    if f.roots[-1].op=='!' and f.roots[-1].args[0].op=='&':
        a.targets=tuple(literal(f.truth(x)) for x in f.roots[-1].args[0].args)
    source={}
    def reg(code,*ls):
        source[tuple(sorted(set(ls)-{-1}))]=code
    reg((0,1),1)
    for e in f.roots:
        j=f.truth(e);reg((0,literal(j)),j)
    for j,ls in dis.items():
        u=literal(j)
        reg((1,u),-j,*ls)
        for l in ls:reg((2,u,literal(l)),j,-l)
    for i,key in vs.items():
        if type(key) is str:continue
        c,x,y=key
        for d,u,t in [(c,x,1),(-c,y,0)]:
            for rev in [0,1]:
                v,w={i:1},dict(u)
                if rev:v,w=w,v
                reg((3,real(i),t,rev),-d,f.le(v,w))
    assert f.vcount==len(vs) and f.bcount==len(dis)+len(bnames)+len(f.vectors)+1
    initial=[]
    pos={}
    clauses={}
    m=len(f.clauses);n=m+len(lin)
    used=set([end])
    for path in steps:used.update(path)
    for k in sorted(i for i in used if i<n):
        if k<m:
            ls=f.clauses[k];init=source[ls]
        else:
            q=lin[k-m]
            ls=[l for l,w in q];init=(4,[(literal(l),w) for l,w in q])
        pos[k]=len(initial)
        clauses[k]=frozenset(ls)
        initial.append(init)
    chains=[]
    for k,path in enumerate(steps,n):
        chain=[pos[path[0]]]; cur=set(clauses[path[0]])
        for j in path[1:]:
            w=clauses[j]
            p,=(-x for x in w if -x in cur)
            chain.append((pos[j],literal(p)))
            cur.remove(p);cur.update(w);cur.remove(-p)
        pos[k]=len(initial)+len(chains)
        chains.append(chain)
        clauses[k]=cur
    assert not clauses[end]
    return roots,(initial,chains,pos[end])
def db():
    T,P,_=read_data(exact/'efx4_proof.json.gz')
    streams=json.load(gzip.open(exact/'integer_steps.json.gz'))
    return T,P,streams
def export(start=1,stop=484):
    t0=time.monotonic()
    T,P,streams=db()
    earlier={};c=Counter()
    out=base/'arithmetic';out.mkdir(exist_ok=True)
    for j,r in enumerate(P,1):
        if j>stop:break
        if j>=start:
            a=Table();data=[]
            def test(k,f,extra,lin,steps,end):
                assert not extra
                data.append(make(a,f,lin,steps,end))
            one(T,earlier,r,streams[j-1],test,c)
            b=Output();b.many(a.cells,b.cell)
            b.nat(len(data))
            for roots,trace in data:
                b.many(roots,b.integer);b.refute(trace)
            (out/('%03d.txt'%j)).write_bytes(b)
            print(j,r['name'],len(a.cells),len(data),len(b),round(time.monotonic()-t0,2),flush=True)
        earlier[r['name']]=r
if __name__=='__main__':export(*map(int,sys.argv[1:]))
