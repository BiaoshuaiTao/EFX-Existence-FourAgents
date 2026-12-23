"""Produce data for the verified reader without passing any trust to the exporter."""
import facts
from syntax import *

def catalog(out,T,P):
    sy=Syntax(T)
    b=Pack()
    def names(seq):
        b.many(seq,lambda x:(b.nat(rules.index(T,x[0])),sy.put(b,x[1])))
    def statement(r):
        names(r["inputs"]);sy.put(b,r["requires"])
        names(r["outputs"]);sy.put(b,r["ensures"])
    b.many(P,statement)
    a=Pack();sy.write(a);a.extend(b)
    (out/'claims.txt').write_bytes(a)
    (out/'names.tsv').write_text(''.join('%d\t%s\n'%(i+1,r["name"]) for i,r in enumerate(P)),encoding='ascii')

class Prepare(Check):
    def raw(self,k):
        return self.A.mask(self.A.region(k))
    def parts(self,sets):
        return [self.raw(k) for k in sets]
    def names(self,ks):
        vs=set()
        for k in ks:vs.update(self.T.free[k])
        return [(j,self.raw(self.T.node('s',j))) for j in sorted(vs)]
    def param(self,k):
        op,i,*args=self.T.tab[k]
        if op=="p":return (0,i)
        assert op in ("v","d")
        return (1,i,self.raw(args[0]),int(op=="d"))
    def survey(self,q,extra=()):
        _,n,d,f=self.T.tab[q]
        return self.names((q,*extra)),n,d,f
    def step(self,x):
        s=self.A.s
        op,*args=x
        todo=None
        if op=='call':
            name,rows,pars,xs,ys,req=args
            todo=(1,list(self.earlier).index(name),rows,[self.param(k) for k in pars],self.parts(xs))
        elif op=='pick':
            d,_,i=args
            todo=(2,self.raw(d),i or 0)
        elif op=='min':
            d,_,tests=args
            todo=(3,self.names(k for _,k in tests),self.raw(d),tests)
        elif op=='max':
            d,_,i,k,b=args
            todo=(4,self.names([k]),i,self.raw(d),self.raw(b),k)
        elif op=='inst':
            q,xs=args
            todo=(5,self.survey(q),self.parts(xs))
        elif op in ('choose','best'):
            if op=='choose':
                q,xs=args
                h,score,first=2**22,[],None
            else:
                h,q,xs,score,first=args
            todo=(6,self.survey(q,score),h,score,self.parts(first) if first is not None else None)
        elif op=='compare':todo=(7,args[0],self.parts(args[1]))
        elif op=='enter':
            todo=[8,args[0]]
            s.scopes.append(todo)
        elif op=='exit':todo=(9,)
        else:assert op=='check'
        super().step(x)
        if op=='exit':
            y=s.scopes.pop()
            y.extend([args[0],self.names([y[1],args[0]])])
        if todo is not None:s.steps.append(todo)
    def verify(self):
        out=super().verify()
        self.A.s.witnesses=self.parts(self.r["witnesses"])
        return out

class Document(Recorder):
    def __init__(self,stream):
        super().__init__(stream)
        self.scopes=[]
    def discharge(self,A,bad):
        super().discharge(A,bad)
        _,(ks,l),proof=self.queries[-1]
        assert len(ks)==len(self.a.targets)
        if len(ks)==1:assert self.a.targets[0]==l
        self.steps.append((0,self.a.targets,proof))
    def finish(self,b,ck,j):
        assert not self.scopes
        sy=Syntax(ck.T)
        u=Pack()
        n,m=u.nat,u.mask
        ref=lambda k:sy.put(u,k)
        masks=lambda xs:u.many(xs,m)
        names=lambda vs:u.many(vs,lambda pair:(n(pair[0]),m(pair[1])))
        def writeq(q):
            names(q[0]);n(q[1]);ref(q[2]);ref(q[3])
        def param(x):
            n(x[0]);n(x[1])
            if x[0]:m(x[2]);n(x[3])
        def emit(step):
            op,*x=step;n(op)
            if op==0:u.many(x[0],u.integer);u.refute(x[1])
            elif op==1:n(x[0]);u.many(x[1],n);u.many(x[2],param);masks(x[3])
            elif op==2:m(x[0]);n(x[1])
            elif op==3:names(x[0]);m(x[1]);u.many(x[2],lambda y:(n(y[0]),ref(y[1])))
            elif op==4:names(x[0]);n(x[1]);m(x[2]);m(x[3]);ref(x[4])
            elif op==5:writeq(x[0]);masks(x[1])
            elif op==6:
                writeq(x[0]);n(x[1]);u.many(x[2],ref)
                n(x[3] is not None)
                if x[3] is not None:masks(x[3])
            elif op==7:n(x[0]);masks(x[1])
            elif op==8:names(x[2]);ref(x[0]);ref(x[1])
            else:assert op==9
        u.many(list(self.anchors.values()),lambda g:sy.record(u,g))
        u.many(self.steps,emit)
        masks(self.witnesses)
        sy.write(b)
        b.extend(u)
        print('script',len(sy.parts),len(self.steps),end=' / ')

def generate(start=1,stop=484):
    out=base/'data'
    out.mkdir(exist_ok=True)
    T,P,_=read_data(exact/'efx4_proof.json.gz')
    catalog(out,T,P)
    del T,P
    facts.Check=Prepare
    run(start,stop,Recorder=Document,mode='data')

if __name__=='__main__':generate(*map(int,sys.argv[1:]))
