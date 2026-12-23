import EFX4.Refute

namespace Fair

/- The same operations are interpreted as real arithmetic and propositions
or as certified expressions in the finite table. -/
structure Logic (X Y : Type) where
  num : Int → X
  add : X → X → X
  scale : Int → X → X
  divide : Nat → X → X
  branch : Y → X → X → X
  le : X → X → Y
  top : Y
  neg : Y → Y
  any : List Y → Y

namespace Logic

variable {X Y : Type} (L : Logic X Y)
def bot := L.neg L.top
def eq (x y : X) := L.neg (L.any [L.neg (L.le x y),L.neg (L.le y x)])
def lt (x y : X) := L.neg (L.le y x)
def all (xs : List Y) := L.neg (L.any (xs.map L.neg))
def impl (p q : Y) := L.any [L.neg p,q]
def selectB (p q r : Y) := L.all [L.impl p q,L.any [p,r]]
def sub (x y : X) := L.add x (L.scale (-1) y)
def zero := L.num 0
def smallest (x y : X) :=
  L.branch (L.eq x L.zero) y (L.branch (L.eq y L.zero) x (L.branch (L.le x y) x y))
def sum (xs : List X) := xs.foldl L.add L.zero

noncomputable def actual : Logic ℝ Prop where
  num := fun i => i
  add := (· + ·)
  scale := fun i x => (i:ℝ) * x
  divide := fun n x => x / ((n:ℝ)+1)
  branch := fun p u v => @ite ℝ p (Classical.propDecidable p) u v
  le := (· ≤ ·)
  top := True
  neg := Not
  any := fun ps => ∃ p ∈ ps, p

@[simp] theorem actual_any_nil : ¬ actual.any [] := by simp [actual]
@[simp] theorem actual_any_cons (p : Prop) (ps : List Prop) :
    actual.any (p :: ps) ↔ p ∨ actual.any ps := by
  change (∃ t ∈ p::ps, t) ↔ p ∨ ∃ t ∈ ps, t
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
@[simp] theorem actual_all_nil : actual.all [] := by simp [all,actual]
@[simp] theorem actual_all_cons (p : Prop) (ps : List Prop) :
    actual.all (p :: ps) ↔ p ∧ actual.all ps := by
  unfold all
  rw [List.map_cons]
  change (¬ _) ↔ _ ∧ ¬ _
  rw [actual_any_cons]
  simp [actual]
@[simp] theorem actual_eq (x y : ℝ) : actual.eq x y ↔ x = y := by
  unfold eq
  rw [actual_any_cons,actual_any_cons]
  change (¬ (¬ x ≤ y ∨ ¬ y ≤ x ∨ _)) ↔ _
  simp [le_antisymm_iff,and_comm]
@[simp] theorem actual_selectB (p q r : Prop) : actual.selectB p q r ↔ (p → q) ∧ (¬p → r) := by
  simp [selectB,impl]
  change (¬p ∨ q) ∧ (p ∨ r) ↔ _
  tauto
@[simp] theorem actual_sub (x y : ℝ) : actual.sub x y = x - y := by
  simp [actual,sub,sub_eq_add_neg]
@[simp] theorem actual_lt (x y : ℝ) : actual.lt x y ↔ x < y := by simp [actual,lt]
@[simp] theorem actual_zero : actual.zero = 0 := by simp [actual,zero]
@[simp] theorem actual_impl (a b : Prop) : actual.impl a b ↔ a → b := by
  simp [impl]; change (¬ a ∨ b) ↔ _; tauto

end Logic

abbrev RCode := Option VQ
abbrev BCode := Option Lit

def sequence {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | x :: xs => do
    let u ← x
    let v ← sequence xs
    return u::v

def codes (a : Pool) : Logic RCode BCode where
  num i := some (VQ.numc i)
  add x y := do return (← x).add (← y)
  scale k x := x.map (VQ.scale k)
  divide k x := x.map (VQ.divide k)
  branch p x y := do a.choose (← p) (← x) (← y)
  le x y := do a.le (← x) (← y)
  top := some 1
  neg u := u.map Neg.neg
  any us := (sequence us).bind a.anyLit

structure Interprets {X Y : Type} (L : Logic X Y)
    (R : X → ℝ → Prop) (B : Y → Prop → Prop) : Prop where
  num : ∀ i, R (L.num i) i
  add : ∀ {x u y v}, R x u → R y v → R (L.add x y) (u+v)
  scale : ∀ i {x u}, R x u → R (L.scale i x) (i*u)
  divide : ∀ i {x u}, R x u → R (L.divide i x) (u/((i:ℝ)+1))
  branch : ∀ {p t x u y v}, B p t → R x u → R y v →
    R (L.branch p x y) (Logic.actual.branch t u v)
  le : ∀ {x u y v}, R x u → R y v → B (L.le x y) (u ≤ v)
  top : B L.top True
  neg : ∀ {p t}, B p t → B (L.neg p) (¬ t)
  any : ∀ {xs ys}, List.Forall₂ B xs ys → B (L.any xs) (Logic.actual.any ys)

def RepR (a : Pool) (e : World) (r : RCode) (u : ℝ) :=
  ∀ w, r = some w → w.eval (a.world e).x = u

def RepB (a : Pool) (e : World) (r : BCode) (p : Prop) :=
  ∀ l, r = some l → Represents a e l p

theorem seq_rep {a : Pool} {e : World} {xs ys} (h : List.Forall₂ (RepB a e) xs ys)
    {c : Clause} (hc : sequence xs = some c) :
    Holds (a.world e).b c ↔ Logic.actual.any ys := by
  induction h generalizing c with
  | nil =>
    simp [sequence] at hc
    subst c; simp [holds_empty]
  | @cons x y xs ys hx h ih =>
    simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
    obtain ⟨l,hl,d,hd,rfl⟩ := hc
    rw [holds_cons,Logic.actual_any_cons,(hx _ hl).2,ih hd]

theorem codes_ok {a : Pool} (ha : a.valid) (e : World) :
    Interprets (codes a) (RepR a e) (RepB a e) where
  num i := by
    intro w h
    change some _ = some w at h
    cases h
    exact VQ.eval_numc (a.one ha e) _
  add := by
    intro x u y v h g w z
    simp only [codes,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at z
    obtain ⟨i,hi,j,hj,rfl⟩ := z
    rw [VQ.eval_add,h _ hi,g _ hj]
  scale := by
    intro k x u h w z
    simp only [codes,Option.map_eq_some_iff] at z
    obtain ⟨i,hi,rfl⟩ := z
    rw [VQ.eval_scale,h _ hi]
  divide := by
    intro k x u h w z
    simp only [codes,Option.map_eq_some_iff] at z
    obtain ⟨i,hi,rfl⟩ := z
    rw [VQ.eval_divide,h _ hi]
  branch := by
    intro p t x u y v hp hx hy w z
    simp only [codes,Option.bind_eq_bind,Option.bind_eq_some_iff] at z
    obtain ⟨l,hl,i,hi,j,hj,hz⟩ := z
    rw [Pool.choose_ok ha e hz,hx _ hi,hy _ hj]
    unfold Logic.actual
    by_cases ht : t
    · rw [if_pos ((hp _ hl).2.mpr ht)]; simp [ht]
    · rw [if_neg (mt (hp _ hl).2.mp ht)]; simp [ht]
  le := by
    intro x u y v hx hy l z
    simp only [codes,Option.bind_eq_bind,Option.bind_eq_some_iff] at z
    obtain ⟨i,hi,j,hj,hz⟩ := z
    rw [←hx _ hi,←hy _ hj]
    exact Pool.le_ok ha e hz
  top := by
    intro l z
    cases z
    exact rep_one ha e
  neg := by
    intro p t hp l z
    simp only [codes,Option.map_eq_some_iff] at z
    obtain ⟨i,hi,rfl⟩ := z
    exact (hp _ hi).flip
  any := by
    intro xs ys h l z
    simp only [codes,Option.bind_eq_some_iff] at z
    obtain ⟨c,hc,hz⟩ := z
    exact (Pool.anyLit_ok ha e hz).congr (seq_rep h hc)

end Fair
