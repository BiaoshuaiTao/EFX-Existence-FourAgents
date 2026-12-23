import EFX4.Support
import EFX4.Read

namespace Fair

structure Background where
  pool : Pool
  deck : Deck
  extra : List (Extra × Lit)
  deriving Inhabited

def Background.good (h : Background) : Bool :=
  h.pool.valid && h.extra.all (fun u => u.1.get h.deck h.pool == some u.2)

def Background.roots (h : Background) : Clause := h.extra.map Prod.snd

theorem Background.valid {h : Background} (hh : h.good) : h.pool.valid := (Bool.and_eq_true _ _ ▸ hh).1

theorem Background.sound {G : Type} [Fintype G] [DecidableEq G] {h : Background} (hh : h.good)
    (m : Market G) (u : SetEnv G) (b : BoolEnv) :
    TrueList (h.pool.world (h.deck.world m u b)).b h.roots := by
  intro l hl
  obtain ⟨⟨z,l⟩,hz,rfl⟩ := List.mem_map.mp hl
  simp only [good,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hh
  have hp := Extra.get_ok hh.1 h.deck m u b z _ (hh.2 _ hz)
  exact hp.2.mpr trivial

namespace Read

def unfoldPiece (t : Array Diagram) (q : Nat × Nat) : Array Diagram :=
  let p := t[q.1]?.getD .bot
  let v := Diagram.use q.2
  (t.push (p.meet v)).push (p.diff v)

def foldMembers (d : Deck) (js : List Nat) : Deck :=
  match d.combine js with
  | none => d
  | some s => { d with hint := d.hint.insert s js }

def deck : Get Deck := do
  let parts := (← many (pair nat nat)).foldl unfoldPiece #[Diagram.top]
  return (← many (many nat)).foldl foldMembers ⟨parts,{}⟩

def mask (d : Deck) : Get Diagram := do
  return (d.combine (← many nat)).getD .bot

def basic : Get Basic := do
  match ← nat with
  | 0 => return .sizes (← nat)
  | 1 => return .item (← nat) (← nat) (← nat)
  | _ => return .join (← nat) (← nat) (← nat) (← nat)

def flag : Get Bool := do return (← nat) == 1

def contribution (d : Deck) : Get Row.Contribution := do return ⟨← mask d,← int,← flag⟩

def extra (d : Deck) : Get Extra := do
  match ← nat with
  | 0 => return .basic (← basic)
  | 1 => return .direct ⟨← nat,← mask d,← flag,← mask d,← flag⟩
  | _ => return .support ⟨← nat,← many (contribution d),(← many nat).map d.piece⟩

def background : Get Background := do
  let a ← pool
  let d ← deck
  return ⟨a,d,← many (pair (extra d) int)⟩

end Read
end Fair
