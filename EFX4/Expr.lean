import EFX4.Environment

/-! Quantifier language for the statements. Interpretation is total, even on
ill-formed syntax. Computational results are justified for both projections.
The two projections avoid any dependence on a type checker for the input. -/
namespace Fair

inductive Unary
  | neg
  | scale (k : Int)
  | divide (n : Nat)
  deriving Inhabited, DecidableEq, Hashable, Repr

inductive Binary
  | add | sub | lt | le | eqR | eqB | conj | disj | max
  deriving Inhabited, DecidableEq, Hashable, Repr

inductive Term (S : Type) where
  | num (i : Int)
  | prop (b : Bool)
  | param (i : Nat)
  | card (d : S)
  | pay (i : Nat) (d : S) (del : Bool)
  | un (op : Unary) (x : Term S)
  | bin (op : Binary) (a b : Term S)
  | cond (isProp : Bool) (p x y : Term S)
  | all (k : Nat) (d : S) (body : Term S)
  deriving Inhabited, DecidableEq, Hashable, Repr

abbrev Formula := Term SWord
abbrev Snap := Term Diagram

namespace Logic

variable {X Y : Type} (L : Logic X Y)
def val (x : X) : X × Y := (x,L.bot)
def pred (b : Y) : X × Y := (L.zero,b)
def truth (b : Bool) := L.pred (if b then L.top else L.bot)
def unary (op : Unary) (x : X × Y) : X × Y :=
  match op with
  | .neg => L.pred (L.neg x.2)
  | .scale k => L.val (L.scale k x.1)
  | .divide n => L.val (L.divide n x.1)

def binary (op : Binary) (x y : X × Y) : X × Y :=
  match op with
  | .add => L.val (L.add x.1 y.1)
  | .sub => L.val (L.sub x.1 y.1)
  | .lt => L.pred (L.lt x.1 y.1)
  | .le => L.pred (L.le x.1 y.1)
  | .eqR => L.pred (L.eq x.1 y.1)
  | .eqB => L.pred (L.selectB x.2 y.2 (L.neg y.2))
  | .conj => L.pred (L.all [x.2,y.2])
  | .disj => L.pred (L.any [x.2,y.2])
  | .max => L.val (L.branch (L.le x.1 y.1) y.1 x.1)

def choose (b : Bool) (p x y : X × Y) : X × Y :=
  if b then L.pred (L.selectB p.2 x.2 y.2)
  else L.val (L.branch p.2 x.1 y.1)

@[simp] theorem act_pred (p : Prop) : actual.pred p = (0,p) := by simp [pred]
@[simp] theorem act_val (r : ℝ) : actual.val r = (r,False) := by simp [val,bot,actual]
@[simp] theorem act_truth (b : Bool) : actual.truth b = (0,b = true) := by
  cases b <;> simp [truth,actual,bot,pred,zero]
@[simp] theorem act_not (x : ℝ × Prop) : actual.unary .neg x = (0,¬x.2) := by
  rw [unary,act_pred]; rfl
@[simp] theorem act_add (x y : ℝ × Prop) : actual.binary .add x y = (x.1+y.1,False) := by
  rw [binary,act_val]; rfl
@[simp] theorem act_sub (x y : ℝ × Prop) : actual.binary .sub x y = (x.1-y.1,False) := by
  rw [binary,act_val,actual_sub]
@[simp] theorem act_lt (x y : ℝ × Prop) : actual.binary .lt x y = (0,x.1 < y.1) := by
  simp [binary]
@[simp] theorem act_le (x y : ℝ × Prop) : actual.binary .le x y = (0,x.1 ≤ y.1) := by
  rw [binary,act_pred]; rfl
@[simp] theorem act_eq (x y : ℝ × Prop) : actual.binary .eqR x y = (0,x.1 = y.1) := by
  simp [binary]
@[simp] theorem act_conj (x y : ℝ × Prop) : actual.binary .conj x y = (0,x.2 ∧ y.2) := by
  simp [binary]
@[simp] theorem act_disj (x y : ℝ × Prop) : actual.binary .disj x y = (0,x.2 ∨ y.2) := by
  simp [binary]
@[simp] theorem act_max (x y : ℝ × Prop) : actual.binary .max x y = (max x.1 y.1,False) := by
  rw [binary,act_val]
  simp [actual,max_def]

end Logic

namespace Term
open Logic
variable {G : Type} [Fintype G] [DecidableEq G]

/-- Actual semantics of the input theorem, with quantifiers over disjoint tuples. -/
noncomputable def eval (m : Market G) (v : Values (Finset G)) : Formula → ℝ × Prop
  | .num k => actual.val k
  | .prop b => actual.truth b
  | .param i => actual.val (m.f i)
  | .card d => actual.val (d.actual v).card
  | .pay i d r => actual.val ((m.v i).paid (d.actual v) r)
  | .un o x => actual.unary o (x.eval m v)
  | .bin o x y => actual.binary o (x.eval m v) (y.eval m v)
  | .cond b p x y => actual.choose b (p.eval m v) (x.eval m v) (y.eval m v)
  | .all k d p => actual.pred (∀ xs, Legal (d.actual v) k xs → (p.eval m (v.push xs ∅)).2)

/-- Semantics after replacing each tuple by unrestricted raw set variables.
Here the first argument of 'all' is the index of the first fresh variable. -/
noncomputable def denote (m : Market G) (u : SetEnv G) : Snap → ℝ × Prop
  | .num k => actual.val k
  | .prop b => actual.truth b
  | .param i => actual.val (m.f i)
  | .card d => actual.val (d.set u).card
  | .pay i d r => actual.val ((m.v i).paid (d.set u) r)
  | .un o x => actual.unary o (x.denote m u)
  | .bin o x y => actual.binary o (x.denote m u) (y.denote m u)
  | .cond b p x y => actual.choose b (p.denote m u) (x.denote m u) (y.denote m u)
  | .all n _ p => actual.pred (∀ u' : SetEnv G, Agree n u u' → (p.denote m u').2)

end Term
end Fair
