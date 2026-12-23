from export import *
from kernel import Replay,refinement,Check
import regions,terms,rules
from regions import ids
from fractions import Fraction
from collections import defaultdict

class Pack(Output):
    def mask(self,s):self.many(s,self.nat)
    def basic(self,u):
        tag,*data=u
        self.nat(tag)
        if tag==0:
            for x in data:self.nat(x)
        if tag==1:
            i,s,d,t,e=data
            self.nat(i);self.mask(s);self.nat(d);self.mask(t);self.nat(e)
        if tag==2:
            i,qs,cs=data
            self.nat(i)
            self.many(qs,lambda x:(self.mask(x[0]),self.integer(x[1]),self.nat(x[2])))
            self.many(cs,self.nat)
    def header(self,state):
        self.many(state.a.cells,self.cell)
        self.many(state.splits,lambda x:(self.nat(x[0]),self.nat(x[1])))
        self.many(sorted(state.masks),self.mask)
        self.many(list(state.back.items()),lambda x:(self.basic(x[0]),self.integer(x[1])))
class Arithmetic(regions.Arithmetic):
    def compact(self,u):
        z=super().compact(u)
        self.s.masks.add(tuple(ids(z)))
        return z
    def newcell(self):
        t=len(self.s.facts)
        j=super().newcell()
        self.s.tags[t]=(0,0,j)
        for i in range(self.n):
            for k in range(4):
                self.s.tags[t+1+4*i+k]=(0,1,j,i,k)
        return j
    def bind(self,j,dom):
        slot=len(self.s.slots)
        self.s.slots[j]=slot
        t=len(self.history)
        r=len(self.s.facts)
        super().bind(j,dom)
        for parent in self.history[t:]:
            x,y=ids(self.cut[parent])
            assert x==1+2*len(self.s.splits) and y==x+1
            self.s.splits.append((parent,slot))
            r+=2*(1+4*self.n)
            for w in range(1+2*self.n):
                assert self.s.tags[r] is None
                self.s.tags[r]=(0,2,parent,x,y,w)
                r+=1
        assert r==len(self.s.facts)
    def mask(self,u):return tuple(ids(self.compact(u)))
    def pop(self):
        # Letter names are keyed by physical pieces, which are never re-used.
        # Reuse the first name also in later, disjoint subproofs.
        saved=self.letters
        super().pop()
        self.letters=saved
    def expression(self,k):
        fresh=k not in self.cache
        v=super().expression(k)
        if fresh and self.T.tab[k][0]=='all' and hasattr(self.s,'letter'):
            self.s.letter(self,k,int(v.args[0][1:]))
        return v
    def describe(self,vec):
        if vec[0]==1:
            _,i,s,d,t,e=vec
            return (1,i,self.mask(int(s,16)),d,self.mask(int(t,16)),e)
        _,k,l=vec
        T=self.T
        i,=T.rows[k]|T.rows[l]
        x,y=T.tab[k],T.tab[l]
        if x[0] in ('v','d') and y[0] in ('v','d'):
            return (1,i,self.mask(self.region(x[2])),x[0]=='d',self.mask(self.region(y[2])),y[0]=='d')
        whole=defaultdict(int);lo=defaultdict(int)
        def rec(t,w):
            op,*args=T.tab[t]
            if op=='k':assert args[0]==0;return
            if op in ('v','d'):
                u=self.region(args[1])
                whole[u]+=w
                if op=='d' and u:lo[u]-=w
                return
            assert op in ('+','-','*')
            a,b=args
            if op=='*':
                if T.tab[b][0]!='k':a,b=b,a
                _,z,d=T.tab[b]
                assert d==1;rec(a,w*z);return
            rec(a,w);rec(b,w if op=='+' else -w)
        rec(k,1);rec(l,-1)
        qs=tuple((self.mask(s),w,k) for k,vs in enumerate((whole,lo)) for s,w in vs.items() if w)
        touched=defaultdict(int);extra=set()
        for s,w in whole.items():
            for t in ids(s):touched[t]+=w
        for s,w in lo.items():
            if w:extra.update(ids(s))
        cs=tuple(sorted(extra|{j for j,w in touched.items() if w}))
        return (2,i,qs,cs)
    def assert_fact(self,k):
        super().assert_fact(k)
        self.s.tags[-1]=('f',k)
    def prove(self,goals,note=''):
        self.s.goal=tuple(goals)
        super().prove(goals,note)
        for i,k in enumerate(goals):
            self.s.tags[i-len(goals)]=('f',k)

class Collect(Replay):
    def __init__(self,stream):
        super().__init__(stream,None)
        self.a=Table(); self.masks={()}
        self.slots={};self.splits=[];self.tags=[]
        self.queries=[];self.back={};self.steps=[];self.goal=None
    def add(self,*xs):
        self.tags.extend([None]*len(xs))
        super().add(*xs)
    def pop(self):
        super().pop()
        del self.tags[len(self.facts):]
    def use(self,A,k,lit):pass
    def discharge(self,A,bad):
        length,patches,js,unused,linear,chains,end=self.stream[self.pos]
        assert not unused
        for vec in patches:
            self.add(refinement(A,vec))
            self.tags[-1]=A.describe(vec)
        assert len(self.facts)==len(self.tags)==length
        f=alg.Form().build([self.facts[j] for j in js]+[bad])
        roots,proof=make(self.a,f,linear,chains,end)
        context=[]
        for j,lit in zip(js,roots):
            tag=self.tags[j]
            assert tag is not None
            if tag[0]=='f':
                self.use(A,tag[1],lit);context.append((tag[1],lit))
            else:
                assert self.back.setdefault(tag,lit)==lit
        self.queries.append((context,(self.goal,-roots[-1]),proof))
        self.pos+=1

def run(start=1,stop=484,Recorder=Collect,mode='base'):
    t0=time.monotonic()
    T,P,streams=db()
    earlier={};c=Counter()
    out=base/mode;out.mkdir(exist_ok=True)
    rules.Arithmetic=Arithmetic
    for j,r in enumerate(P,1):
        if j>stop:break
        if j>=start:
            top=len(T.tab)
            h=Recorder(streams[j-1])
            ck=Check(T,earlier,r,c,h)
            ck.verify()
            assert h.pos==len(streams[j-1])
            h.masks.update((i,) for i in range(1+2*len(h.splits)))
            b=Pack()
            b.header(h)
            if hasattr(h,'finish'):h.finish(b,ck,j)
            (out/('%03d.txt'%j)).write_bytes(b)
            print(j,r['name'],len(h.a.cells),len(h.queries),len(h.masks),len(h.back),len(b),round(time.monotonic()-t0,2),flush=True)
            for k in T.tab[top:]:del T.ids[k]
            for f in (T.tab,T.types,T.free,T.bound,T.rows,T.reals):del f[top:]
        earlier[r['name']]=r
if __name__=='__main__':run(*map(int,sys.argv[1:]))
