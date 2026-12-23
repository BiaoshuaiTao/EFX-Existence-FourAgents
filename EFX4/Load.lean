import EFX4.Program

namespace Fair
namespace Read

def space (ws : Words) : Get Space := many (pair nat (sw ws))

def claim (ws : Words) : Get Claim := do
  return ⟨← space ws,← ex ws,← space ws,← ex ws⟩

def catalog : Get (Array Claim) := do
  let ws ← words
  return (← many (claim ws)).toArray

def names (d : Deck) : Get Aliases := many (pair nat (mask d))
def survey (d : Deck) (ws : Words) : Get Survey := do
  return ⟨← names d,← nat,← sw ws,← ex ws⟩

def parameter (d : Deck) : Get Parameter := do
  if ← flag then
    return .cost (← nat) (← mask d) (← flag)
  else return .scalar (← nat)

inductive Token where
  | inst (i : Instruction)
  | enter (p : Scope)
  | exit

def token (d : Deck) (ws : Words) : Get Token := do
  let part := mask d
  let parts := many part
  let names' := names d
  let q := survey d ws
  let f := ex ws
  match ← nat with
  | 0 => return .inst (.derive (← many int) (← trace))
  | 1 => return .inst (.call (← nat) ⟨← many nat, ← many (parameter d),← parts⟩)
  | 2 => return .inst (.pick (← part) (← nat))
  | 3 => return .inst (.minimal (← names') (← part) (← many (pair nat f)))
  | 4 => return .inst (.maximal (← names') (← nat) (← part) (← part) (← f))
  | 5 => return .inst (.inst (← q) (← parts))
  | 6 =>
    let y ← q
    let i ← nat
    let fs ← many f
    if ← flag then
      return .inst (.choose y i fs (some (← parts)))
    else return .inst (.choose y i fs none)
  | 7 => return .inst (.compare (← nat) (← parts))
  | 8 => return .enter ⟨← names',← f,← f⟩
  | _ => return .exit

def assemble (step : Token) (state : Program × List Program) : Program × List Program :=
  match step with
  | .exit => (.done,state.1::state.2)
  | .inst i => (.step i state.1,state.2)
  | .enter p => (.block p state.1 (state.2.headD .done),state.2.tail)

def script : Get Script := do
  let h ← background
  let ws ← words
  let q ← book h.deck ws
  let xs ← many (token h.deck ws)
  let ys ← many (mask h.deck)
  return ⟨⟨h,q⟩,(xs.foldr assemble (.done,[])).1,ys⟩

end Read

def proofAt (cat : Array Claim) (k : Nat) (data : String) : Bool :=
  match cat[k]? with
  | none => false
  | some c => (Read.parse Read.script data).check (cat.extract 0 k) c

def batch (cat : Array Claim) (k : Nat) : List String → Bool
  | [] => true
  | x::xs => proofAt cat k x && batch cat (k+1) xs

end Fair
