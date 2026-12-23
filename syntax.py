"""Untrusted exporter of statement expressions for the Lean audit."""
from facts import *

class Syntax:
    def __init__(self,T):
        self.T=T
        self.ids={}
        self.parts=[]
    def ref(self,k):
        if k in self.ids:return self.ids[k]
        T=self.T
        op,*args=T.tab[k]
        a=Pack()
        R=lambda x:a.nat(self.ref(x))
        if op in ("s","b","nil","U"):
            a.nat(("s","b","nil","U").index(op))
            for j in args:a.nat(j)
        elif op in ("union","inter","diff","xor"):
            a.nat(4+("union","inter","diff","xor").index(op))
            for j in args:R(j)
        elif op=="k":
            a.nat(8);a.integer(args[0]);assert args[1]==1,T.tab[k]
        elif op in ("f","t"):a.nat(9);a.nat(op=="t")
        elif op=="p":a.nat(10);a.nat(args[0])
        elif op=="card":a.nat(11);R(args[0])
        elif op in ("v","d"):a.nat(12);a.nat(args[0]);R(args[1]);a.nat(op=="d")
        elif op=="not":a.nat(13);R(args[0])
        elif op in ("*","/"):
            x,y=args
            if op=='*' and T.tab[y][0]!='k':x,y=y,x
            _,i,d=T.tab[y];assert d==1
            if op=='*':a.nat(14);a.integer(i)
            else:a.nat(15);a.nat(i-1)
            R(x)
        elif op in ("+","-","lt","le","eq"):
            a.nat(16)
            a.nat(5 if op=="eq" and T.types[args[0]]=="B" else ("+","-","lt","le","eq").index(op))
            for x in args:R(x)
        elif op in ("and","or"):
            a.nat(17);a.nat(op=="and");a.many(args,R)
        elif op=="if":
            p,x,y=args
            if T.tab[p]==("le",y,x) and T.types[x]=="R":
                a.nat(16);a.nat(6);R(y);R(x)
            else:
                a.nat(18);a.nat(T.types[x]=="B");R(p);R(x);R(y)
        elif op=="all":
            a.nat(19);a.nat(args[0]);R(args[1]);R(args[2])
        else:raise ValueError(op)
        self.ids[k]=len(self.parts)
        self.parts.append(a)
        return self.ids[k]
    def write(self,b):
        b.many(self.parts,b.extend)
    def put(self,b,k):
        b.nat(self.ref(k))
    def record(self,b,pair):
        k,env=pair
        self.put(b,k)
        b.many(env,lambda t:(b.nat(t[0]),b.mask(t[1])))

class Recorder(Collect):
    def __init__(self,stream):
        super().__init__(stream)
        self.anchors={}
        self.forms={}
        self.identities={}
        self.goalcodes=[]
    def key(self,A,k):
        return k,tuple((j,A.mask(sum(A.expand(t) for t in ids(A.names[j])))) for j in sorted(A.T.free[k]))
    def letter(self,A,k,i):
        g=self.key(A,k)
        self.anchors.setdefault(i,g)
        self.identities[g]=i
    def use(self,A,k,lit):
        key=self.key(A,k)
        assert self.forms.setdefault(key,lit)==lit,(k,lit,self.forms[key],A.T.display(k))
    def discharge(self,A,bad):
        super().discharge(A,bad)
        ks,l=self.queries[-1][1]
        if len(ks)==1:self.use(A,ks[0],l)
        else:self.goalcodes.append(([self.key(A,k) for k in ks],l))
    def finish(self,b,ck,j):
        P=Syntax(ck.T)
        u=Pack()
        assert sorted(self.anchors)==list(range(1,len(self.anchors)+1))
        u.many(list(self.anchors.values()),lambda g:P.record(u,g))
        u.many(list(self.identities.items()),lambda x:(P.record(u,x[0]),u.nat(x[1])))
        u.many(list(self.forms.items()),lambda x:(P.record(u,x[0]),u.integer(x[1])))
        u.many(self.goalcodes,lambda x:(u.many(x[0],lambda g:P.record(u,g)),u.integer(x[1])))
        P.write(b)
        b.extend(u)
        print('syntax',len(P.parts),len(self.anchors),len(self.identities),len(self.forms),len(self.goalcodes),end=' / ')

if __name__=='__main__':run(*map(int,sys.argv[1:]),Recorder=Recorder,mode='syntax')
