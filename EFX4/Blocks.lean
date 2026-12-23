import EFX4.Bounds

/-! Quantification over ordered tuples of disjoint subsets. The unused
remainder is an additional part, which can be permuted with the others. -/
set_option linter.unusedSectionVars false
namespace Fair

open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

def Fits : Finset G → List (Finset G) → Prop
  | _, [] => True
  | D, S::ss => S ⊆ D ∧ Fits (D \ S) ss

def Rest : Finset G → List (Finset G) → Finset G
  | D, [] => D
  | D, S::ss => Rest (D \ S) ss

def Full (D : Finset G) (ss : List (Finset G)) := Fits D ss ∧ Rest D ss = ∅

def Legal (D : Finset G) (k : Nat) (ss : List (Finset G)) := ss.length = k ∧ Fits D ss

def Agree {α : Type} (n : Nat) (x y : Nat → α) := ∀ i < n, x i = y i

namespace Agree
variable {α : Type} {n k : Nat} {x y z : Nat → α}
theorem refl (n : Nat) (x : Nat → α) : Agree n x x := fun _ _ => rfl
theorem symm (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm
theorem trans (h : Agree n x y) (g : Agree n y z) : Agree n x z := fun i hi => (h i hi).trans (g i hi)
theorem lower (h : Agree n x y) (e : k ≤ n) : Agree k x y := fun _ hi => h _ (hi.trans_le e)
theorem replace (x : Nat → α) (n : Nat) (a : α) : Agree n x (Function.update x n a) :=
  fun _ hi => (Function.update_of_ne (ne_of_lt hi) _ _).symm
end Agree

namespace Blocks

variable {D S T : Finset G} {xs ys : List (Finset G)}

theorem cons_full : Full D (S::xs) ↔ S ⊆ D ∧ Full (D \ S) xs := by
  simp [Full,Fits,Rest,and_assoc]

theorem swap_fit (a : S ⊆ D) (b : T ⊆ D \ S) :
    T ⊆ D ∧ S ⊆ D \ T ∧ (D \ S) \ T = (D \ T) \ S := by
  refine ⟨fun _ h => (mem_sdiff.mp (b h)).1,?_,?_⟩
  · intro g hg
    exact mem_sdiff.mpr ⟨a hg,fun ht => (mem_sdiff.mp (b ht)).2 hg⟩
  · ext; simp only [mem_sdiff]; tauto

theorem perm_full (e : List.Perm xs ys) (h : Full D xs) : Full D ys := by
  induction e generalizing D with
  | nil => exact h
  | cons a _ ih =>
    rw [cons_full] at h ⊢
    exact ⟨h.1,ih h.2⟩
  | swap a b l =>
    rw [cons_full,cons_full] at h ⊢
    obtain ⟨h1,h2,h3⟩ := swap_fit h.1 h.2.1
    exact ⟨h1,h2,h3 ▸ h.2.2⟩
  | trans _ _ ih jh => exact jh (ih h)

theorem take_fit (h : Fits D xs) (n : Nat) : Fits D (xs.take n) := by
  induction xs generalizing n D with
  | nil => simp [Fits]
  | cons x xs ih =>
    rw [Fits] at h
    cases n with
    | zero => simp [Fits]
    | succ k => exact ⟨h.1,ih h.2 k⟩

theorem add_full (h : Fits D xs) : Full D (xs ++ [Rest D xs]) := by
  induction xs generalizing D with
  | nil => simp [Full,Rest,Fits]
  | cons x xs ih =>
    rw [Fits] at h
    rw [List.cons_append,cons_full,Rest]
    exact ⟨h.1,ih h.2⟩

-- Any composition of the first two adjacent transpositions is safe.
def shuffle {α : Type} (w : Nat) (xs : List α) : List α :=
  match xs with
  | a::b::c::ys =>
    match w with
    | 1 => b::a::c::ys
    | 2 => a::c::b::ys
    | 3 => c::b::a::ys
    | 4 => b::c::a::ys
    | 5 => c::a::b::ys
    | _ => xs
  | _ => xs

def undo (w : Nat) : Nat := if w = 4 then 5 else if w = 5 then 4 else w

theorem shuffle_perm {α : Type} (w : Nat) (xs : List α) : List.Perm xs (shuffle w xs) := by
  match xs with
  | a::b::c::ys =>
    simp only [shuffle]
    split
    · exact .swap _ _ _
    · exact .cons _ (.swap _ _ _)
    · exact .trans (.swap _ _ _) (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))
    · exact .trans (.swap _ _ _) (.cons _ (.swap _ _ _))
    · exact .trans (.cons _ (.swap _ _ _)) (.swap _ _ _)
    · exact .refl _
  | [] | [_] | [_,_] => exact .refl _

theorem shuffle_back {α : Type} (w : Nat) (xs : List α) :
    shuffle w (shuffle (undo w) xs) = xs := by
  match xs with
  | a::b::c::ys =>
    match w with
    | 0 | 1 | 2 | 3 | 4 | 5 | n+6 => rfl
  | [] | [_] | [_,_] => rfl

def split (n : Nat) (d : Diagram) : Nat → List Diagram
  | 0 => [d]
  | k+1 =>
    let z := d.meet (.use n)
    z :: split (n+1) (d.diff z) k

abbrev realize (u : SetEnv G) (ds : List Diagram) := ds.map (Diagram.set u)

theorem split_size (n : Nat) (d : Diagram) (k : Nat) : (split n d k).length = k+1 := by
  induction k generalizing d n with
  | zero => rfl
  | succ k ih => simp [split,ih]

theorem split_full (u : SetEnv G) (n : Nat) (d : Diagram) (k : Nat) :
    Full (d.set u) (realize u (split n d k)) := by
  induction k generalizing d n with
  | zero => simp [split,realize,Full,Fits,Rest]
  | succ k ih =>
    rw [split,realize,List.map_cons,cons_full]
    refine ⟨by simp,?_⟩
    rw [←Diagram.set_diff]
    exact ih _ _

theorem split_rep (n : Nat) (d : Diagram) (k : Nat) (u : SetEnv G)
    (xs : List (Finset G)) (hs : xs.length = k+1) (h : Full (d.set u) xs)
    (hd : d.upper ≤ n) :
    ∃ u' : SetEnv G, Agree n u u' ∧ realize u' (split n d k) = xs := by
  induction k generalizing n d xs u with
  | zero =>
    match xs with
    | [x] =>
      rw [cons_full] at h
      have hh : d.set u ⊆ x := sdiff_eq_empty_iff_subset.mp h.2.2
      have he := Subset.antisymm hh h.1
      exact ⟨u,Agree.refl _ _,by simp [split,realize,he]⟩
    | [] | _::_::_ => simp at hs
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons S xs =>
      rw [cons_full] at h
      let u₁ := Function.update u n S
      let z := d.meet (.use n)
      let d' := d.diff z
      have hu : Agree n u u₁ := Agree.replace u n S
      have he : d.set u₁ = d.set u := (Diagram.set_agree hu hd).symm
      have hz : z.set u₁ = S := by
        rw [show z = _ from rfl, Diagram.set_meet, Diagram.set_use,he]
        simp [u₁,inter_eq_right.mpr h.1]
      have hd' : d'.set u₁ = d.set u \ S := by rw [show d' = _ from rfl,Diagram.set_diff,he,hz]
      have upper : z.upper ≤ n + 1 := Diagram.meet_bound
        (le_trans hd (Nat.le_succ n)) (by simp [Diagram.use,Diagram.upper])
      have upper' : d'.upper ≤ n + 1 := Diagram.diff_bound (le_trans hd (Nat.le_succ n)) upper
      obtain ⟨u',h',e'⟩ := ih (n+1) d' u₁ xs (by simpa using hs)
        (hd'.symm ▸ h.2) upper'
      refine ⟨u',hu.trans (h'.lower (Nat.le_succ _)),?_⟩
      rw [split,realize,List.map_cons]
      exact congrArg₂ List.cons ((Diagram.set_agree h' upper).symm.trans hz) e'

def tuple (w n : Nat) (d : Diagram) (k : Nat) := (shuffle w (split n d k)).take k

theorem shuffle_map {α β : Type} (w : Nat) (f : α → β) (xs : List α) :
    (shuffle w xs).map f = shuffle w (xs.map f) := by
  match xs with
  | a::b::c::ys =>
    match w with
    | 0 | 1 | 2 | 3 | 4 | 5 | n+6 => rfl
  | [] | [_] | [_,_] => rfl

theorem tuple_legal (u : SetEnv G) (w n : Nat) (d : Diagram) (k : Nat) :
    Legal (d.set u) k (realize u (tuple w n d k)) := by
  unfold realize tuple
  rw [List.map_take,shuffle_map]
  have p := shuffle_perm w ((split n d k).map (Diagram.set u))
  refine ⟨?_,take_fit (perm_full p (split_full u n d k)).1 _⟩
  simp [List.length_take,← p.length_eq,split_size]

theorem tuple_rep (w n : Nat) (d : Diagram) (k : Nat) (u : SetEnv G)
    (xs : List (Finset G)) (hs : Legal (d.set u) k xs) (hd : d.upper ≤ n) :
    ∃ u' : SetEnv G, Agree n u u' ∧ realize u' (tuple w n d k) = xs := by
  let v := xs ++ [Rest (d.set u) xs]
  have h := add_full hs.2
  have p := shuffle_perm (undo w) v
  have len : (shuffle (undo w) v).length = k+1 := by rw [←p.length_eq];simp [v,hs.1]
  obtain ⟨t,ht,et⟩ := split_rep n d k u _ len (perm_full p h) hd
  refine ⟨t,ht,?_⟩
  unfold realize at et
  unfold realize tuple
  rw [List.map_take,shuffle_map,et,shuffle_back]
  change (xs ++ _).take k = _
  rw [←hs.1,List.take_left]

end Blocks
end Fair
