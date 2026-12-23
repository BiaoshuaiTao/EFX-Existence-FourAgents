import EFX4.Prices

/-! Symbolic sets. A decision node tests membership of a single good in a
particular arbitrary set. Soundness uses only the denotation, not canonicity. -/

namespace Fair

inductive Diagram
  | bot
  | top
  | node (key : Nat) (yes no : Diagram)
  deriving DecidableEq, Inhabited, Hashable, Repr

namespace Diagram

def eval (f : Nat → Bool) : Diagram → Bool
  | .bot => false
  | .top => true
  | .node i p q => if f i then eval f p else eval f q

def use (i : Nat) := node i top bot

def mk (i : Nat) (p q : Diagram) : Diagram := if p == q then p else node i p q

@[simp] theorem eval_mk (f : Nat → Bool) (i : Nat) (p q : Diagram) :
    eval f (mk i p q) = if f i then eval f p else eval f q := by
  unfold mk
  split
  next h => rw [eq_of_beq h,ite_self]
  next => rfl

def inv : Diagram → Diagram
  | .bot => .top
  | .top => .bot
  | .node i p q => mk i (inv p) (inv q)

@[simp] theorem eval_inv (f : Nat → Bool) (p : Diagram) :
    eval f p.inv = !eval f p := by
  induction p with
  | bot | top => rfl
  | node i t s h k =>
    rw [inv,eval_mk,eval,h,k]
    split <;> rfl

def meet : Diagram → Diagram → Diagram
  | .bot,_ => .bot
  | _,.bot => .bot
  | .top,r => r
  | r,.top => r
  | .node i p q,.node j u v =>
    if i < j then mk i (meet p (.node j u v)) (meet q (.node j u v))
    else if j < i then mk j (meet (.node i p q) u) (meet (.node i p q) v)
    else mk i (meet p u) (meet q v)
termination_by p q => sizeOf p + sizeOf q
decreasing_by all_goals simp_wf <;> omega

@[simp] theorem eval_meet (f : Nat → Bool) (p q : Diagram) :
    eval f (meet p q) = (eval f p && eval f q) := by
  fun_induction meet p q
  · rw [meet]; rfl
  · rename_i d _
    cases d <;> rw [meet] <;> simp [eval]
  · rename_i d _
    cases d <;> rw [meet] <;> simp [eval]
  · rename_i d _ _
    cases d <;> rw [meet] <;> simp [eval]
  · rename_i i p q j u v h a b
    rw [meet,if_pos h,eval_mk,a,b]
    simp only [eval]
    split_ifs <;> rfl
  · rename_i i p q j u v h k a b
    rw [meet,if_neg h,if_pos k,eval_mk,a,b]
    simp only [eval]
    split_ifs <;> rfl
  · rename_i i p q j u v h k a b
    have hij : i = j := by omega
    subst j
    rw [meet,if_neg h,if_neg k,eval_mk,a,b]
    simp only [eval]
    split <;> rfl

def join (p q : Diagram) := (meet p.inv q.inv).inv
def diff (p q : Diagram) := meet p q.inv
def xor (p q : Diagram) := join (diff p q) (diff q p)

def upper : Diagram → Nat
  | .bot | .top => 0
  | .node i p q => max (i+1) (max p.upper q.upper)

theorem eval_agree {f g : Nat → Bool} (d : Diagram) {n : Nat}
    (h : ∀ i < n, f i = g i) (hd : d.upper ≤ n) : eval f d = eval g d := by
  induction d with
  | top | bot => rfl
  | node i p q hp hq =>
    simp only [upper,max_le_iff] at hd
    rw [eval,eval,h i hd.1,hp hd.2.1,hq hd.2.2]

open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

def test (f : SetEnv G) (g : G) (i : Nat) : Bool := decide (g ∈ f i)
def set (f : SetEnv G) (d : Diagram) : Finset G := univ.filter (fun g => eval (test f g) d)

theorem mem (f : SetEnv G) (d : Diagram) (g : G) :
    g ∈ d.set f ↔ eval (test f g) d := by simp [set]
@[simp] theorem set_bot (f : SetEnv G) : bot.set f = ∅ := by ext; simp [mem,eval]
@[simp] theorem set_top (f : SetEnv G) : top.set f = univ := by ext; simp [mem,eval]
@[simp] theorem set_use (f : SetEnv G) (i : Nat) : set f (use i) = f i := by
  ext; simp [mem,eval,use,test]
@[simp] theorem set_meet (f : SetEnv G) (p q : Diagram) :
    set f (meet p q) = set f p ∩ set f q := by
  ext; simp [mem]
@[simp] theorem set_join (f : SetEnv G) (p q : Diagram) :
    set f (join p q) = set f p ∪ set f q := by
  ext; simp [join,mem]
@[simp] theorem set_diff (f : SetEnv G) (p q : Diagram) :
    set f (diff p q) = set f p \ set f q := by
  ext; simp [diff,mem]
@[simp] theorem set_xor (f : SetEnv G) (p q : Diagram) :
    set f (xor p q) = (set f p \ set f q) ∪ (set f q \ set f p) := by
  rw [xor,set_join,set_diff,set_diff]

theorem set_agree {f g : SetEnv G} {d : Diagram} {n : Nat}
    (h : ∀ i < n, f i = g i) (hd : d.upper ≤ n) : set f d = set g d := by
  ext x
  rw [mem,mem,eval_agree d (g:=test g x) (n:=n) _ hd]
  intro i hi
  simp only [test,h i hi]

theorem disjoint_of {p q : Diagram} (h : meet p q = bot) (f : SetEnv G) :
    Disjoint (p.set f) (q.set f) := by
  rw [Finset.disjoint_iff_inter_eq_empty,←set_meet,h,set_bot]

theorem subset_of {p q : Diagram} (h : diff p q = bot) (f : SetEnv G) :
    p.set f ⊆ q.set f := by
  rw [←Finset.sdiff_eq_empty_iff_subset,←set_diff,h,set_bot]

end Diagram
end Fair
