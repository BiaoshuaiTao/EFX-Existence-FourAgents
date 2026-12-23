import EFX4.Rational

/-! A shared table for auxiliary real variables and Boolean names. Its
interpretation is defined by recursion on the position. The hash table is only
a source of candidate indices. -/
namespace Fair

structure World where
  x : RealEnv
  b : BoolEnv

def litOK (j : Nat) (l : Lit) : Bool := l != 0 && l.natAbs < j
def vecOK (j : Nat) (v : Vec) : Bool := v.all (fun t => t.1 < j)

inductive Cell
  | bad
  | one
  | yes
  | var (k : Nat)
  | letter (k : Nat)
  | test (v : Vec)
  | any (c : Clause)
  | cond (l : Lit) (p q : VQ)
  deriving DecidableEq, Inhabited, Hashable, Repr

def Cell.valid (j : Nat) : Cell → Bool
  | .test v => vecOK j v
  | .any c => c.all (litOK j)
  | .cond l p q => litOK j l && vecOK j p.num && vecOK j q.num
  | _ => true

open Classical in
noncomputable def Cell.interp (e a : World) : Cell → ℝ × Prop
  | .bad => (0,False)
  | .one => (1,False)
  | .yes => (0,True)
  | .var k => (e.x k,False)
  | .letter k => (0,e.b k)
  | .test v => (0,Vec.val a.x v ≤ 0)
  | .any c => (0,Holds a.b c)
  | .cond l p q => (if Says a.b l then VQ.eval a.x p else VQ.eval a.x q,False)

def Agrees (a t : World) (j : Nat) : Prop :=
  ∀ i < j, a.x i = t.x i ∧ a.b i = t.b i

theorem eq_vec {a t : World} {j : Nat} (h : Agrees a t j) {v : Vec}
    (hv : vecOK j v) : Vec.val a.x v = Vec.val t.x v := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    have h' : z.1 < j ∧ vecOK j v := by simpa [vecOK] using hv
    rw [Vec.val_cons,Vec.val_cons,ih h'.2,(h _ h'.1).1]

theorem eq_says {a t : World} {j : Nat} (h : Agrees a t j) {l : Lit}
    (hv : litOK j l) : Says a.b l = Says t.b l := by
  simp [litOK] at hv
  unfold Says; rw [(h _ hv.2).2]

theorem eq_holds {a t : World} {j : Nat} (h : Agrees a t j) {c : Clause}
    (hv : c.all (litOK j)) : Holds a.b c = Holds t.b c := by
  apply propext
  constructor
  · rintro ⟨l,hl,hp⟩
    exact ⟨l,hl, (eq_says h (List.all_eq_true.mp hv l hl)).mp hp⟩
  · rintro ⟨l,hl,hp⟩
    exact ⟨l,hl, (eq_says h (List.all_eq_true.mp hv l hl)).mpr hp⟩

theorem eq_interpretation {a t : World} {j : Nat} (h : Agrees a t j) (e : World)
    {u : Cell} (hv : u.valid j) : Cell.interp e a u = Cell.interp e t u := by
  cases u with
  | test v => simp only [Cell.interp, eq_vec h (v:=v) hv]
  | any c => simp only [Cell.interp, eq_holds h (c:=c) hv]
  | cond l p q =>
    simp only [Cell.valid,Bool.and_eq_true] at hv
    simp only [Cell.interp,eq_says h hv.1.1,VQ.eval,eq_vec h hv.1.2,eq_vec h hv.2]
    by_cases hl : Says a.b l
    · rw [if_pos hl, if_pos ((eq_says h hv.1.1).mp hl)]
    · rw [if_neg hl, if_neg (mt (eq_says h hv.1.1).mpr hl)]
  | _ => rfl

structure Pool where
  cells : Array Cell
  lookup : Std.HashMap Cell Nat
  deriving Inhabited

namespace Pool

def read (a : Pool) (j : Nat) : Cell :=
  let u := a.cells[j]?.getD .bad
  if u.valid j then u else .bad

theorem read_valid (a : Pool) (j : Nat) : (a.read j).valid j := by
  unfold read; dsimp only
  split
  · assumption
  · rfl

noncomputable def run (a : Pool) (e : World) (j : Nat) : ℝ × Prop :=
  (a.read j).interp e
    ⟨fun k => if _ : k < j then (a.run e k).1 else 0,
     fun k => if _ : k < j then (a.run e k).2 else False⟩
termination_by j

noncomputable def world (a : Pool) (e : World) : World :=
  ⟨fun k => (a.run e k).1, fun k => (a.run e k).2⟩

theorem run_eq (a : Pool) (e : World) (j : Nat) :
    a.run e j = (a.read j).interp e (a.world e) := by
  rw [run]
  apply eq_interpretation _ _ (read_valid a j)
  intro i h
  simp only [dif_pos h,world,and_self]

theorem run_at {a : Pool} {j : Nat} {c : Cell} (h : a.read j = c) (e : World) :
    a.run e j = c.interp e (a.world e) := by
  rw [run_eq,h]

def valid (a : Pool) := a.read 0 == .one && a.read 1 == .yes

theorem one {a : Pool} (h : a.valid) (e : World) : (a.world e).x 0 = 1 := by
  have he : a.read 0 = .one := by simp [valid] at h; exact h.1
  exact congrArg Prod.fst (run_at he e)

theorem yes {a : Pool} (h : a.valid) (e : World) : (a.world e).b 1 := by
  have he : a.read 1 = .yes := by simp [valid] at h; exact h.2
  change (a.run e 1).2
  rw [run_at he]
  trivial

def vectors (a : Pool) : Vectors := fun j =>
  match a.read j with
  | .test v => some v
  | _ => none

theorem meaning (a : Pool) (e : World) :
    Meaning (a.world e).x (a.world e).b a.vectors := by
  intro i v hv
  unfold vectors at hv
  split at hv
  next v' h =>
    cases hv
    change (a.run e i).2 ↔ _
    rw [run_at h]
    rfl
  next => contradiction

def query (a : Pool) (key : Cell) : Option Nat :=
  let i := (a.lookup[key]?).getD 0
  if i != 0 && a.read i == key then some i else none

theorem query_ok {a : Pool} {k : Cell} {i : Nat} (h : a.query k = some i) :
    i ≠ 0 ∧ a.read i = k := by
  unfold query at h; dsimp only at h
  split at h
  next u =>
    cases h
    simpa using u
  next => contradiction

theorem says_nat (a : Pool) (e : World) (k : Nat) :
    Says (a.world e).b (k:Int) ↔ (a.run e k).2 := by
  simp [world,Says]

end Pool
end Fair
