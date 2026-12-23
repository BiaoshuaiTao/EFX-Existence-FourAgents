import EFX4.Normal

namespace Fair

inductive Parameter where
  | scalar (i : Nat)
  | cost (i : Nat) (s : Diagram) (del : Bool)
  deriving Inhabited, Repr

structure Frame where
  v : Values Diagram
  row : Nat → Nat
  arg : Nat → Parameter

variable {G : Type} [Fintype G] [DecidableEq G]

namespace Parameter
def within (n : Nat) : Parameter → Prop
  | .scalar _ => True
  | .cost _ s _ => s.upper ≤ n
def snap : Parameter → Snap
  | .scalar i => .param i
  | .cost i d b => .pay i d b
noncomputable def price (m : Market G) (u : SetEnv G) (p : Parameter) :=
  (p.snap.denote m u).1

theorem ok (m : Market G) (u : SetEnv G) (p : Parameter) :
    p.snap.denote m u = Logic.actual.val (p.price m u) := by
  cases p <;> rfl

theorem agree {m : Market G} {u t : SetEnv G} {n : Nat} {p : Parameter}
    (h : p.within n) (e : Agree n u t) : p.price m u = p.price m t := by
  cases p with
  | scalar => rfl
  | cost i s b => simp [price,snap,Term.denote,Diagram.set_agree e (show s.upper ≤ n from h)]

theorem mono {n k : Nat} {p : Parameter} (h : p.within n) (e : n ≤ k) :
    p.within k := by
  cases p with
  | scalar => trivial
  | cost => exact le_trans h e
end Parameter

namespace Frame

def base (v : Values Diagram) : Frame := ⟨v,id,.scalar⟩
def push (c : Frame) (xs : List Diagram) : Frame := { c with v := c.v.push xs .bot }
def Within (c : Frame) (n : Nat) : Prop := c.v.Within n ∧ ∀ i, (c.arg i).within n

noncomputable def market (c : Frame) (m : Market G) (u : SetEnv G) : Market G :=
  ⟨fun i => m.v (c.row i),fun i => (c.arg i).price m u⟩

@[simp] theorem base_market (v : Values Diagram) (m : Market G) (u : SetEnv G) :
    (base v).market m u = m := rfl

theorem Within.mono {c : Frame} {n k : Nat} (h : c.Within n) (e : n ≤ k) :
    c.Within k := ⟨h.1.mono e,fun i => Parameter.mono (h.2 i) e⟩

theorem Within.push {c : Frame} {n : Nat} {ds : List Diagram}
    (h : c.Within n) (g : ∀ t ∈ ds, t.upper ≤ n) : (c.push ds).Within n :=
  ⟨Values.push_within h.1 g,h.2⟩

theorem stable {c : Frame} {n : Nat} {u t : SetEnv G} (m : Market G)
    (h : c.Within n) (e : Agree n u t) : c.market m u = c.market m t := by
  unfold market
  exact congrArg₂ Market.mk rfl (funext fun i => Parameter.agree (h.2 i) e)
end Frame

namespace Term
open Logic

def earlier (x y : Snap) : Snap := if hash x ≤ hash y then x else y

def variant (k : Nat) (f : Nat → Snap) : Snap :=
  if k == 2 || k == 3 then [1,2,3,4,5].foldl (fun s i => earlier s (f i)) (f 0)
  else f 0

theorem variant_eq (k : Nat) (f : Nat → Snap) : ∃ w, variant k f = f w := by
  have hh (ls : List Nat) (j : Nat) :
      ∃ w, ls.foldl (fun s i => earlier s (f i)) (f j) = f w := by
    induction ls generalizing j with
    | nil => exact ⟨j,rfl⟩
    | cons x xs ih => rw [List.foldl_cons,earlier]; split <;> apply ih
  unfold variant; split
  · apply hh
  · exact ⟨0,rfl⟩

def ground (c : Frame) (n : Nat) (sort : Bool) : Formula → Snap
  | .num i => .num i
  | .prop b => .prop b
  | .param i => (c.arg i).snap
  | .card d => .card (d.ground c.v)
  | .pay i d b => .pay (c.row i) (d.ground c.v) b
  | .un o x => .un o (x.ground c n sort)
  | .bin o x y =>
    let a := x.ground c n sort
    let b := y.ground c n sort
    if sort then canonical o a b else .bin o a b
  | .cond b p x y => .cond b (p.ground c n sort) (x.ground c n sort) (y.ground c n sort)
  | .all k d p =>
    let s := d.ground c.v
    variant k (fun w => .all n .top (p.ground (c.push (Blocks.tuple w n s k)) (n+k) true))

theorem ground_ok (m : Market G) (u : SetEnv G) {c : Frame} {n : Nat}
    (hc : c.Within n) (s : Bool) (f : Formula) :
    (f.ground c n s).denote m u = f.eval (c.market m u) (c.v.render u) := by
  induction f generalizing c n s u with
  | num | prop => rfl
  | param => exact Parameter.ok _ _ _
  | card => simp [ground,denote,eval]
  | pay => simp [ground,denote,eval,Frame.market]
  | un o x ih => rw [ground,denote,eval,ih u hc]
  | bin o x y ix iy =>
    cases s <;> simp only [ground,Bool.false_eq_true,↓reduceIte,denote,canonical_ok,eval,ix u hc,iy u hc]
  | cond b p x y ip ix iy => rw [ground,denote,eval,ip u hc,ix u hc,iy u hc]
  | all k d p ih =>
    simp only [ground,eval]
    obtain ⟨w,hw⟩ := variant_eq k (fun w => (Term.all n .top
      (p.ground (c.push (Blocks.tuple w n (d.ground c.v) k)) (n+k) true)))
    rw [hw,denote]
    let D := d.ground c.v
    let ds := Blocks.tuple w n D k
    have hd : D.upper ≤ n := d.upper hc.1
    have hds : (c.push ds).Within (n+k) :=
      (hc.mono (Nat.le_add_right _ _)).push (Blocks.tuple_bound w k hd)
    have hbody (t : SetEnv G) (e : Agree n u t) :
        (p.ground (c.push ds) (n+k) true).denote m t =
        p.eval (c.market m u) ((c.v.render u).push (Blocks.realize t ds) ∅) := by
      rw [ih t hds,Frame.stable m hc e,Values.render_agree hc.1 e]
      change p.eval (c.market m t) ((c.v.push ds .bot).render t) = _
      rw [Values.render_push]
    apply congrArg actual.pred
    apply propext
    constructor
    · intro h xs hx
      rw [←SWord.realize] at hx
      obtain ⟨t,e,ht⟩ := Blocks.tuple_rep w n D k u xs hx hd
      have q := h t e
      rw [hbody t e,show Blocks.realize t ds = xs from ht] at q
      exact q
    · intro h t e
      rw [hbody t e]
      apply h
      rw [Values.render_agree hc.1 e,←SWord.realize]
      exact Blocks.tuple_legal t w n D k

def limit : Nat := 65536
def convert (c : Frame) (f : Formula) : Snap := f.ground c limit false

theorem convert_ok (m : Market G) (u : SetEnv G) {c : Frame} {n : Nat} (h : c.Within n)
    (hn : n ≤ limit) (f : Formula) :
    (f.convert c).denote m u = f.eval (c.market m u) (c.v.render u) :=
  ground_ok m u (h.mono hn) _ _

end Term
end Fair
