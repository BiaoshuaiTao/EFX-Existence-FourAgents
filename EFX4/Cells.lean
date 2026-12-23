import EFX4.Cover

namespace Fair

/-! Universal assertions about the sizes, prices and minima of pieces. -/

inductive Basic
  | sizes (j : Nat)
  | item (j i prop : Nat)
  | join (j l r what : Nat)
  deriving Inhabited, Repr

namespace Basic

def sizeTest {X Y : Type} (L : Logic X Y) (n : X) : Y :=
  L.any [L.eq n (L.num 0), L.eq n (L.num 1), L.eq n (L.num 2), L.le (L.num 3) n]

def itemTest {X Y : Type} (L : Logic X Y) (n x y : X) (prop : Nat) : Y :=
  match prop with
  | 0 => L.selectB (L.eq n (L.num 0))
            (L.all [L.eq x (L.num 0), L.eq y (L.num 0)])
            (L.all [L.lt (L.num 0) y,L.le y x])
  | 1 => L.impl (L.eq n (L.num 1)) (L.eq x y)
  | 2 => L.impl (L.le (L.num 2) n) (L.lt (L.scale 2 y) x)
  | _ => L.impl (L.le (L.num 3) n) (L.lt (L.scale 3 y) x)

open Deck
def get (d : Deck) (a : Pool) : Basic → BCode
  | .sizes j => sizeTest (codes a) (a.readVar (countN j))
  | .item j i t => itemTest (codes a) (a.readVar (countN j)) (a.readVar (priceN i j))
      (a.readVar (minN i j)) t
  | .join j l r what =>
    if (d.piece l).meet (d.piece r) == .bot && (d.piece l).join (d.piece r) == d.piece j then
      match what with
      | 0 =>
        let n := fun k => a.readVar (countN k)
        (codes a).eq (n j) ((codes a).add (n l) (n r))
      | t+1 =>
        if t%2 == 0 then
          let v := fun k => a.readVar (priceN (t/2) k)
          (codes a).eq (v j) ((codes a).add (v l) (v r))
        else
          let w := fun k => a.readVar (minN (t/2) k)
          (codes a).eq (w j) ((codes a).smallest (w l) (w r))
    else none

section
variable {X Y : Type} {L : Logic X Y} {R : X → ℝ → Prop} {B : Y → Prop → Prop}
    (h : Interprets L R B)
include h

theorem sizes_true {n : X} {k : Nat} (hn : R n k) : B (sizeTest L n) True := by
  have u := h.any (.cons (h.eq hn (h.num 0)) (.cons (h.eq hn (h.num 1))
    (.cons (h.eq hn (h.num 2)) (.cons (h.le (h.num 3) hn) .nil))))
  suffices p : (k:ℝ) = ((0:Int):ℝ) ∨ (k:ℝ) = ((1:Int):ℝ) ∨
      (k:ℝ) = ((2:Int):ℝ) ∨ ((3:Int):ℝ) ≤ k by
    simpa only [Logic.actual_any_cons,Logic.actual_any_nil,or_false,
      iff_true_intro p] using u
  norm_cast
  omega

open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

theorem item_true {n x y : X} (v : Row G) (s : Finset G) (hn : R n s.card)
    (hx : R x (v.price s)) (hy : R y (v.low s)) (t : Nat) :
    B (itemTest L n x y t) True := by
  unfold itemTest
  split
  · have a := h.selectB (h.eq hn (h.num 0))
      (h.conj (h.eq hx (h.num 0)) (h.eq hy (h.num 0)))
      (h.conj (h.lt (h.num 0) hy) (h.le hy hx))
    convert a using 1
    simp only [true_iff,Int.cast_zero,Nat.cast_eq_zero,card_eq_zero]
    constructor
    · rintro rfl; simp
    · exact fun he => ⟨v.low_pos (nonempty_iff_ne_empty.mpr he),v.low_le_price s⟩
  · convert h.impl (h.eq hn (h.num 1)) (h.eq hx hy) using 1
    simp only [true_iff,Int.cast_one,Nat.cast_eq_one]
    exact v.price_single _
  · convert h.impl (h.le (h.num 2) hn) (h.lt (h.scale 2 hy) hx) using 1
    rw [true_iff]
    norm_cast
    intro ht
    exact_mod_cast v.strict_low (n:=2) (by decide) ht
  · convert h.impl (h.le (h.num 3) hn) (h.lt (h.scale 3 hy) hx) using 1
    rw [true_iff]
    norm_cast
    intro ht
    exact_mod_cast v.strict_low (n:=3) (by decide) ht

end

variable {G : Type} [Fintype G] [DecidableEq G]
theorem get_ok {a : Pool} (ha : a.valid) (d : Deck) (m : Market G) (u : SetEnv G)
    (b : BoolEnv) (t : Basic) : RepB a (d.world m u b) (get d a t) True := by
  have h := codes_ok ha (d.world m u b)
  have n := Deck.Check.count_ok (d:=d) (a:=a) m u b
  have v := Deck.Check.price_ok (d:=d) (a:=a) m u b
  have w := Deck.Check.low_ok (d:=d) (a:=a) m u b
  cases t with
  | sizes j => exact sizes_true h (n j)
  | item j i t => exact item_true h _ _ (n j) (v i j) (w i j) t
  | join j k l t =>
    simp only [get]
    split
    next hh =>
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      have he : d.part u j = d.part u k ∪ d.part u l := by
        unfold part; rw [← hh.2,Diagram.set_join]
      have hd : Disjoint (d.part u k) (d.part u l) := Diagram.disjoint_of hh.1 u
      cases t with
      | zero =>
        convert h.eq (n j) (h.add (n k) (n l)) using 1
        simp [he,Finset.card_union_of_disjoint hd]
      | succ t =>
        dsimp only
        split
        · convert h.eq (v (t/2) j) (h.add (v (t/2) k) (v (t/2) l)) using 1
          simp [he,Row.union_price _ hd]
        · convert h.eq (w (t/2) j) (h.smallest (w (t/2) k) (w (t/2) l)) using 1
          simp [he,Row.low_union]
    next => intro l e; contradiction

end Basic
end Fair
