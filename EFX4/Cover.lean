import EFX4.Diagram
import EFX4.Derived
import Mathlib.Data.Nat.Pairing

namespace Fair

structure Market (G : Type) [Fintype G] where
  v : Nat → Row G
  f : Nat → ℝ

structure Deck where
  data : Array Diagram
  hint : Std.HashMap Diagram (List Nat)
  deriving Inhabited

namespace Deck

def piece (d : Deck) (i : Nat) := d.data[i]?.getD .bot

def combine (d : Deck) : List Nat → Option Diagram
  | [] => some .bot
  | i::is => do
    let q ← d.combine is
    if (d.piece i).meet q == .bot then some ((d.piece i).join q) else none

def members (d : Deck) (s : Diagram) : Option (List Nat) := do
  let js ← d.hint[s]?
  if d.combine js == some s then some js else none

theorem members_ok {d : Deck} {s : Diagram} {js : List Nat} (h : d.members s = some js) :
    d.combine js = some s := by
  simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨k,_,hk⟩ := h
  split at hk
  next he => cases hk; exact eq_of_beq he
  next => contradiction

theorem split_ok {d : Deck} {s : Diagram} {i : Nat} {js : List Nat}
    (h : d.combine (i::js) = some s) :
    ∃ t, d.combine js = some t ∧ (d.piece i).meet t = .bot ∧ s = (d.piece i).join t := by
  simp only [combine,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨k,hk,h⟩ := h
  split at h
  next he => cases h; exact ⟨k,hk,eq_of_beq he,rfl⟩
  next => contradiction

variable {G : Type} [Fintype G] [DecidableEq G]

def part (d : Deck) (u : SetEnv G) (i : Nat) := (d.piece i).set u

noncomputable def raw (d : Deck) (m : Market G) (u : SetEnv G) (k : Nat) : ℝ :=
  let j := k/4
  let p := Nat.unpair j
  match k%4 with
  | 0 => (d.part u j).card
  | 1 => (m.v p.1).price (d.part u p.2)
  | 2 => (m.v p.1).low (d.part u p.2)
  | _ => m.f j

def countN (j : Nat) := 4*j
def priceN (i j : Nat) := 4*(Nat.pair i j)+1
def minN (i j : Nat) := 4*(Nat.pair i j)+2
def paramN (i : Nat) := 4*i+3

@[simp] theorem raw_n (d : Deck) (m : Market G) (u : SetEnv G) (j : Nat) :
    d.raw m u (countN j) = ((d.part u j).card : ℝ) := by
  simp [raw,countN]
@[simp] theorem raw_v (d : Deck) (m : Market G) (u : SetEnv G) (i j : Nat) :
    d.raw m u (priceN i j) = (m.v i).price (d.part u j) := by
  have hv : priceN i j /4 = Nat.pair i j := by unfold priceN; omega
  have hr : priceN i j %4 = 1 := by unfold priceN; omega
  simp [raw,hv,hr]
@[simp] theorem raw_m (d : Deck) (m : Market G) (u : SetEnv G) (i j : Nat) :
    d.raw m u (minN i j) = (m.v i).low (d.part u j) := by
  have hv : minN i j /4 = Nat.pair i j := by unfold minN; omega
  have hr : minN i j %4 = 2 := by unfold minN; omega
  simp [raw,hv,hr]
@[simp] theorem raw_f (d : Deck) (m : Market G) (u : SetEnv G) (i : Nat) :
    d.raw m u (paramN i) = m.f i := by
  have hv : paramN i /4 = i := by unfold paramN; omega
  have hr : paramN i %4 = 3 := by unfold paramN; omega
  simp [raw,hv,hr]

noncomputable def world (d : Deck) (m : Market G) (u : SetEnv G) (b : BoolEnv) : World :=
  ⟨d.raw m u,b⟩

def ncode (a : Pool) (js : List Nat) : RCode :=
  (codes a).sum (js.map (fun j => a.readVar (countN j)))
def vcode (a : Pool) (i : Nat) (js : List Nat) : RCode :=
  (codes a).sum (js.map (fun j => a.readVar (priceN i j)))
def mcode (a : Pool) (i : Nat) (js : List Nat) : RCode :=
  match js with
  | [] => (codes a).zero
  | k::ks => ks.foldl (fun r j => (codes a).smallest r (a.readVar (minN i j)))
              (a.readVar (minN i k))

def card (d : Deck) (a : Pool) (s : Diagram) : RCode := do
  ncode a (← d.members s)

def payment (d : Deck) (a : Pool) (i : Nat) (s : Diagram) (del : Bool) : RCode := do
  let js ← d.members s
  if del && !js.isEmpty then (codes a).sub (vcode a i js) (mcode a i js) else vcode a i js

namespace Check

variable {d : Deck} {a : Pool} (m : Market G) (u : SetEnv G) (b : BoolEnv)
local notation "W" => d.world m u b

theorem variable_ok (k : Nat) : RepR a W (a.readVar k) (d.raw m u k) :=
  fun _ z => Pool.readVar_ok W z

theorem count_ok (j : Nat) : RepR a W (a.readVar (countN j)) (d.part u j).card := by
  rw [←raw_n d m]; exact variable_ok m u b _
theorem price_ok (i j : Nat) :
    RepR a W (a.readVar (priceN i j)) ((m.v i).price (d.part u j)) := by
  rw [←raw_v]; exact variable_ok m u b _
theorem low_ok (i j : Nat) :
    RepR a W (a.readVar (minN i j)) ((m.v i).low (d.part u j)) := by
  rw [←raw_m]; exact variable_ok m u b _
theorem scalar_ok (i : Nat) : RepR a W (a.readVar (paramN i)) (m.f i) := by
  rw [←raw_f d m u]; exact variable_ok m u b _

variable (ha : a.valid)
include ha

theorem ncode_ok {js : List Nat} {s : Diagram} (hc : d.combine js = some s) :
    RepR a W (ncode a js) (s.set u).card := by
  have g := (codes_ok ha W).sum (rel_map (xs:=js) (fun j _ => count_ok (d:=d) (a:=a) m u b j))
  suffices (js.map (fun j => ((d.part u j).card:ℝ))).sum = (s.set u).card by
    rw [this] at g; exact g
  clear g
  induction js generalizing s with
  | nil =>
    simp [combine] at hc; subst s; simp
  | cons j js ih =>
    obtain ⟨t,ht,hd,rfl⟩ := split_ok hc
    rw [Diagram.set_join,Finset.card_union_of_disjoint (Diagram.disjoint_of hd u),Nat.cast_add,
        List.map_cons,List.sum_cons,ih ht]
    rfl

theorem vcode_ok (i : Nat) {js : List Nat} {s : Diagram} (hc : d.combine js = some s) :
    RepR a W (vcode a i js) ((m.v i).price (s.set u)) := by
  have g := (codes_ok ha W).sum (rel_map (xs:=js) (fun j _ => price_ok (d:=d) (a:=a) m u b i j))
  suffices (js.map (fun j => (m.v i).price (d.part u j))).sum = (m.v i).price (s.set u) by
    rw [this] at g; exact g
  clear g
  induction js generalizing s with
  | nil =>
    simp [combine] at hc; subst s; simp
  | cons j js ih =>
    obtain ⟨t,ht,hd,rfl⟩ := split_ok hc
    rw [Diagram.set_join,Row.union_price _ (Diagram.disjoint_of hd u),
        List.map_cons,List.sum_cons,ih ht]
    rfl

theorem low_fold (i : Nat) (js : List Nat) {s : Diagram} (hc : d.combine js = some s)
    {r : RCode} {S : Finset G} (hs : RepR a W r ((m.v i).low S)) :
    RepR a W (js.foldl (fun r j => (codes a).smallest r (a.readVar (minN i j))) r)
      ((m.v i).low (S ∪ s.set u)) := by
  induction js generalizing s S r with
  | nil => simp [combine] at hc; subst s; simpa
  | cons j js ih =>
    obtain ⟨t,ht,_,rfl⟩ := split_ok hc
    rw [Diagram.set_join,←Finset.union_assoc,List.foldl_cons]
    apply ih ht
    rw [Row.low_union]
    exact (codes_ok ha W).smallest hs (low_ok m u b i j)

theorem mcode_ok (i : Nat) {js : List Nat} {s : Diagram} (hc : d.combine js = some s) :
    RepR a W (mcode a i js) ((m.v i).low (s.set u)) := by
  cases js with
  | nil =>
    simp [combine] at hc; subst s
    rw [Diagram.set_bot,Row.low_empty]; exact (codes_ok ha W).zero
  | cons j js =>
    obtain ⟨t,ht,_,rfl⟩ := split_ok hc
    rw [Diagram.set_join]; exact low_fold m u b ha i js ht (low_ok m u b i j)

theorem card_ok (s : Diagram) : RepR a W (d.card a s) (s.set u).card := by
  intro w h
  simp only [card,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨js,hj,hw⟩ := h
  exact ncode_ok m u b ha (members_ok hj) w hw

theorem payment_ok (i : Nat) (s : Diagram) (del : Bool) :
    RepR a W (d.payment a i s del) ((m.v i).paid (s.set u) del) := by
  intro w h
  simp only [payment,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨js,hj,h⟩ := h
  have hc := members_ok hj
  have z := vcode_ok m u b ha i hc
  cases del with
  | false => exact z w h
  | true =>
    cases js with
    | nil =>
      simp [combine] at hc
      subst s
      simpa [Row.paid] using (show RepR a W (vcode a i []) ((m.v i).price (Diagram.bot.set u)) from z) w h
    | cons j js =>
      exact ((codes_ok ha W).sub z (mcode_ok m u b ha i hc)) w h
end Check
end Deck
end Fair
