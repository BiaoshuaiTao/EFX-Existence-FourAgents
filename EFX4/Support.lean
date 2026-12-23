import EFX4.Mass

namespace Fair
open Row

def Deck.lowest (d : Deck) (a : Pool) (i : Nat) (s : Diagram) : RCode := do
  Deck.mcode a i (← d.members s)

namespace Row.Contribution
def leftCode (d : Deck) (a : Pool) (i : Nat) (q : Contribution) : RCode :=
  (codes a).scale q.weight
    (if q.isLow then d.lowest a i q.set else d.payment a i q.set false)

def rightCode (d : Deck) (a : Pool) (i : Nat) (J : Diagram) (q : Contribution) : RCode :=
  let L := codes a
  if J.diff q.set == .bot then
    if q.isLow then
      let yes := L.all [L.lt L.zero (d.card a J),L.eq (d.lowest a i J) (d.lowest a i q.set)]
      L.branch yes (L.num q.weight) L.zero
    else L.scale q.weight (d.card a J)
  else L.zero

variable {G : Type} [Fintype G] [DecidableEq G] {a : Pool} (ha : a.valid)
    (d : Deck) (m : Market G) (u : SetEnv G) (b : BoolEnv)
local notation "W" => d.world m u b
include ha

theorem minimum_ok (i : Nat) (s : Diagram) :
    RepR a W (d.lowest a i s) ((m.v i).low (s.set u)) := by
  intro w h
  simp only [Deck.lowest,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨js,hj,hw⟩ := h
  exact Deck.Check.mcode_ok m u b ha i (Deck.members_ok hj) w hw

theorem left_ok (i : Nat) (q : Contribution) :
    RepR a W (q.leftCode d a i) (q.amount (m.v i) u) := by
  have h := codes_ok ha W
  unfold leftCode amount
  apply h.scale
  split
  · exact minimum_ok ha d m u b i _
  · exact Deck.Check.payment_ok m u b ha i _ false

theorem right_ok (i : Nat) (J : Diagram) (q : Contribution) :
    RepR a W (q.rightCode d a i J) (q.subtotal (m.v i) u J) := by
  have h := codes_ok ha W
  have n := Deck.Check.card_ok (d:=d) m u b ha J
  have r := minimum_ok ha d m u b i
  unfold subtotal rightCode
  dsimp only
  split
  · unfold portion
    split
    · convert h.branch (h.conj (h.lt h.zero n) (h.eq (r J) (r q.set))) (h.num q.weight) h.zero using 1
      dsimp only [Logic.actual]; split_ifs <;> rfl
    · exact h.scale q.weight n
  · exact h.zero

end Row.Contribution

structure Support where
  row : Nat
  items : List Contribution
  pieces : List Diagram
  deriving Inhabited, Repr

namespace Support

def get (d : Deck) (a : Pool) (h : Support) : BCode :=
  let L := codes a
  let qs := h.items
  let lhs := L.eq (L.sum (qs.map (Contribution.leftCode d a h.row))) L.zero
  let eqn := fun j => L.eq (L.sum (qs.map (Contribution.rightCode d a h.row j))) L.zero
  if h.pieces.all (fun j => qs.all (Contribution.covers j)) then
    L.impl lhs (L.all (h.pieces.map eqn))
  else none

theorem get_ok {G : Type} [Fintype G] [DecidableEq G] {a : Pool} (ha : a.valid)
    (d : Deck) (m : Market G) (u : SetEnv G) (b : BoolEnv) (h : Support) :
    RepB a (d.world m u b) (get d a h) True := by
  have k := codes_ok ha (d.world m u b)
  unfold get; dsimp only
  split
  next hh =>
    have f := k.eq (k.sum (rel_map (xs:=h.items) (fun q _ =>
      Contribution.left_ok ha d m u b h.row q))) k.zero
    have g := k.all (rel_map (xs:=h.pieces) (fun j _ => k.eq (k.sum (rel_map
      (xs:=h.items) (fun q _ => Contribution.right_ok ha d m u b h.row j q))) k.zero))
    convert k.impl f g using 1
    rw [true_iff,all_map]
    intro he j hj
    apply (Contribution.list_correct (m.v h.row) u (List.all_eq_true.mp hh j hj)).null he
  next => intro i e; contradiction

end Support

inductive Extra where
  | basic (b : Basic)
  | direct (d : Direct)
  | support (s : Support)
  deriving Inhabited, Repr

def Extra.get (d : Deck) (a : Pool) : Extra → BCode
  | .basic r => r.get d a
  | .direct r => r.get d a
  | .support r => r.get d a

theorem Extra.get_ok {G : Type} [Fintype G] [DecidableEq G] {a : Pool} (ha : a.valid)
    (d : Deck) (m : Market G) (u : SetEnv G) (b : BoolEnv) (h : Extra) :
    RepB a (d.world m u b) (h.get d a) True := by
  cases h with
  | basic r => exact Basic.get_ok ha d m u b r
  | direct r => exact Direct.get_ok ha d m u b r
  | support r => exact Support.get_ok ha d m u b r

end Fair
