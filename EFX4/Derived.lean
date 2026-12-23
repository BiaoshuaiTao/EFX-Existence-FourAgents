import EFX4.Logic

namespace Fair
open Logic

namespace Interprets
variable {X Y : Type} {L : Logic X Y}
  {R : X → ℝ → Prop} {B : Y → Prop → Prop} (h : Interprets L R B)
include h

theorem bot : B L.bot False :=
  (by simpa only [not_true_eq_false] using h.neg h.top)

theorem zero : R L.zero 0 := by simpa using h.num 0

theorem two {a b : Y} {p q : Prop} (f : B a p) (g : B b q) : B (L.any [a,b]) (p ∨ q) := by
  simpa using h.any (.cons f (.cons g .nil))

theorem conj {a b : Y} {p q : Prop} (f : B a p) (g : B b q) : B (L.all [a,b]) (p ∧ q) := by
  simpa [Logic.all] using h.neg (h.two (h.neg f) (h.neg g))

theorem all {xs : List Y} {ys : List Prop} (hs : List.Forall₂ B xs ys) :
    B (L.all xs) (actual.all ys) := by
  apply h.neg
  apply h.any
  induction hs with
  | nil => exact .nil
  | cons t _ ih => exact .cons (h.neg t) ih

theorem impl {a b : Y} {p q : Prop} (f : B a p) (g : B b q) : B (L.impl a b) (p → q) := by
  convert h.two (h.neg f) g using 1
  tauto

theorem selectB {a b c : Y} {p q r : Prop} (f : B a p) (g : B b q) (k : B c r) :
    B (L.selectB a b c) ((p → q) ∧ (¬p → r)) := by
  convert h.conj (h.impl f g) (h.two f k) using 1
  tauto

theorem eq {x y : X} {a b : ℝ} (f : R x a) (g : R y b) : B (L.eq x y) (a = b) := by
  have w := h.conj (h.le f g) (h.le g f)
  rw [le_antisymm_iff]; exact w

theorem lt {x y : X} {a b : ℝ} (f : R x a) (g : R y b) : B (L.lt x y) (a < b) := by
  simpa using h.neg (h.le g f)

theorem sub {x y : X} {a b : ℝ} (f : R x a) (g : R y b) : R (L.sub x y) (a - b) := by
  simpa [Logic.sub,sub_eq_add_neg] using h.add f (h.scale (-1) g)

theorem smallest {x y : X} {a b : ℝ} (f : R x a) (g : R y b) :
    R (L.smallest x y) (actual.smallest a b) := by
  simp only [Logic.smallest,actual_eq,actual_zero]
  exact h.branch (h.eq f h.zero) g (h.branch (h.eq g h.zero) f (h.branch (h.le f g) f g))

theorem sum {xs : List X} {ys : List ℝ} (hs : List.Forall₂ R xs ys) :
    R (L.sum xs) ys.sum := by
  have aux {x a} (hx : R x a) : R (xs.foldl L.add x) (a + ys.sum) := by
    induction hs generalizing x a with
    | nil => simpa using hx
    | cons u _ ih =>
      simpa only [List.foldl_cons,List.sum_cons,add_assoc] using ih (h.add hx u)
  simpa using aux h.zero

end Interprets

theorem rel_map {α β γ : Type} {R : α → β → Prop} {xs : List γ}
    {f : γ → α} {g : γ → β} (h : ∀ x ∈ xs, R (f x) (g x)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem any_map {α : Type} (xs : List α) (f : α → Prop) :
    actual.any (xs.map f) ↔ ∃ x ∈ xs, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,actual_any_cons,ih,List.mem_cons,
      or_and_right,exists_or,exists_eq_left]

theorem all_map {α : Type} (xs : List α) (f : α → Prop) :
    actual.all (xs.map f) ↔ ∀ x ∈ xs, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

end Fair
