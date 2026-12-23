import EFX4.Logic

/-! The input is untrusted. Every parsed value, including any result on
ill-formed input, is checked by the proof checker. No correctness assumption
on this parser is used in the soundness theorem. -/
namespace Fair

namespace Read

structure Cursor where
  data : ByteArray
  pos : Nat := 0
  deriving Inhabited
abbrev Get (α : Type) := StateM Cursor α

def digits (b : ByteArray) (p : Nat) : Nat → Nat → Nat × Nat
  | 0, a => (a,p)
  | n+1, a =>
    if h : p < b.size then
      let k := b[p].toNat - 40
      let v := a*32+(k%32)
      if k < 32 then (v,p+1) else digits b (p+1) n v
    else (a,p)
termination_by fuel _ => fuel

@[inline] def nat : Get Nat := fun s =>
  let (x,p) := digits s.data s.pos 20 0
  (x,{s with pos:=p})

@[inline] def int : Get Int := do
  let n ← nat
  return if n % 2 == 0 then (n/2:Int) else -((n+1)/2:Int)

@[specialize] def manyAux {α : Type} (read : Get α) : Nat → List α → Get (List α)
  | 0, xs => pure xs.reverse
  | n+1, xs => do
    let a ← read
    manyAux read n (a::xs)

@[inline] def many {α : Type} (read : Get α) : Get (List α) := do
  manyAux read (← nat) []

@[inline] def pair {α β : Type} (f : Get α) (g : Get β) : Get (α × β) := do
  return (← f,← g)

def vec : Get Vec := many (pair nat int)
def vq : Get VQ := do return ⟨← vec,← nat⟩
def entry : Get Cell := do
  match ← nat with
  | 0 => return .one
  | 1 => return .yes
  | 2 => return .var (← nat)
  | 3 => return .letter (← nat)
  | 4 => return .test (← vec)
  | 5 => return .any (← many int)
  | 6 => return .cond (← int) (← vq) (← vq)
  | _ => return .bad

def pool : Get Pool := do
  let cells := (← many entry).toArray
  let mut h := Std.HashMap.emptyWithCapacity cells.size
  for i in [:cells.size] do
    if hn : i < cells.size then
      h := h.insert cells[i] i
  return ⟨cells,h⟩

def initClause : Get Start := do
  match ← nat with
  | 0 => return .unit (← int)
  | 1 => return .expand (← nat)
  | 2 => return .inject (← nat) (← int)
  | 3 => return .branch (← nat) ((← nat) == 1) ((← nat) == 1)
  | _ => return .linear (← many (pair int nat))

def chain : Get Chain := do return ⟨← nat,← many (pair nat int)⟩
def trace : Get Refutation := do return ⟨← many initClause,← many chain,← nat⟩

def parse {α : Type} (read : Get α) (s : String) : α := (read.run ⟨s.toUTF8,0⟩).1

end Read
end Fair
