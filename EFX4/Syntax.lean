import EFX4.Ground

namespace Fair

structure Book where
  data : Array Snap
  hint : Std.HashMap Snap Nat
  deriving Inhabited

namespace Book

def atSlot (q : Book) (i : Nat) : Snap := q.data[i]?.getD (.prop false)

def code (q : Book) (a : Pool) (s : Snap) : BCode := do
  let i ← q.hint[s]?
  if q.atSlot i == s then a.readBool i else none

variable {G : Type} [Fintype G] [DecidableEq G]

noncomputable def meaning (q : Book) (m : Market G) (u : SetEnv G) : BoolEnv :=
  fun i => ((q.atSlot i).denote m u).2

theorem code_ok (q : Book) (a : Pool) (d : Deck) (m : Market G) (u : SetEnv G) (s : Snap) :
    RepB a (d.world m u (q.meaning m u)) (q.code a s) (s.denote m u).2 := by
  intro l h
  simp only [code,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨i,_,h⟩ := h
  split at h
  next he =>
    rw [←eq_of_beq he]
    exact Pool.readBool_ok _ h
  next => contradiction

def build (qs : List Snap) : Book := Id.run do
  let a := (Term.prop false :: qs).toArray
  let mut h := Std.HashMap.emptyWithCapacity qs.length
  for i in [1:a.size] do
    h := h.insert (a[i]?.getD (.prop false)) i
  return ⟨a,h⟩

end Book

namespace Read

abbrev Words := Array (SWord × Formula)
def sw (ws : Words) : Get SWord := do return (ws[← nat]?.getD (.bot,.prop false)).1
def ex (ws : Words) : Get Formula := do return (ws[← nat]?.getD (.bot,.prop false)).2

def joinList {S : Type} (b : Bool) : List (Term S) → Term S
  | [] => .prop b
  | [t] => t
  | t::u::us => .bin (if b then .conj else .disj) t (joinList b (u::us))

def binary : Get Binary := do
  match ← nat with
  | 0 => return .add
  | 1 => return .sub
  | 2 => return .lt
  | 3 => return .le
  | 4 => return .eqR
  | 5 => return .eqB
  | _ => return .max

def word (ws : Words) : Get (SWord × Formula) := do
  let x := sw ws
  let v := ex ws
  let s := fun w => (w,Term.prop (S:=SWord) false)
  let f := fun e => (SWord.bot,e)
  match ← nat with
  | 0 => return s (.free (← nat))
  | 1 => return s (.bound (← nat) (← nat))
  | 2 => return s .bot
  | 3 => return s .top
  | 4 => return s (.union (← x) (← x))
  | 5 => return s (.inter (← x) (← x))
  | 6 => return s (.diff (← x) (← x))
  | 7 => return s (.xor (← x) (← x))
  | 8 => return f (.num (← int))
  | 9 => return f (.prop (← flag))
  | 10 => return f (.param (← nat))
  | 11 => return f (.card (← x))
  | 12 => return f (.pay (← nat) (← x) (← flag))
  | 13 => return f (.un .neg (← v))
  | 14 => return f (.un (.scale (← int)) (← v))
  | 15 => return f (.un (.divide (← nat)) (← v))
  | 16 => return f (.bin (← binary) (← v) (← v))
  | 17 => return f (joinList (← flag) (← many v))
  | 18 => return f (.cond (← flag) (← v) (← v) (← v))
  | _ => return f (.all (← nat) (← x) (← v))

def words : Get Words := do
  let n ← nat
  let mut ws : Words := Array.emptyWithCapacity n
  for _ in [:n] do ws := ws.push (← word ws)
  return ws

def key (d : Deck) (ws : Words) : Get Snap := do
  let t ← ex ws
  let vs ← many (pair nat (mask d))
  let v := Values.zeroed Diagram.bot (fun j => (vs.lookup j).getD Diagram.bot)
  return t.convert (Frame.base v)

def book (d : Deck) (ws : Words) : Get Book := do return Book.build (← many (key d ws))

end Read
end Fair
