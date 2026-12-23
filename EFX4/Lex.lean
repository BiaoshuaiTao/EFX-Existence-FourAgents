import EFX4.Threshold

namespace Fair
open Finset

/-! Best witnesses exist because the universe is finite. A comparison
first compares the leading component and proceeds in the event of a tie. -/
namespace Lex

variable {α β : Type}

def Weak (price : α → β → ℝ) (x y : β) : List α → Prop
  | [] => True
  | i::is => price i x < price i y ∨ (price i x = price i y ∧ Weak price x y is)

theorem optimizer (price : α → β → ℝ) (score : List α) {B : Finset β} (ne : B.Nonempty) :
    ∃ y ∈ B, ∀ x ∈ B, Weak price x y score := by
  classical
  induction score generalizing B with
  | nil =>
    obtain ⟨y,hy⟩ := ne
    exact ⟨y,hy,fun _ _ => trivial⟩
  | cons i is ih =>
    obtain ⟨u,hu,hmax⟩ := B.exists_max_image (price i) ne
    let C := B.filter (fun x => price i x = price i u)
    have nc : C.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    obtain ⟨y,hy,ok⟩ := ih nc
    obtain ⟨hyb,hyu⟩ := mem_filter.mp hy
    refine ⟨y,hyb,?_⟩
    intro x hx
    rw [Weak,hyu]
    rcases (hmax x hx).lt_or_eq with h|h
    · exact .inl h
    · exact .inr ⟨h,ok x (mem_filter.mpr ⟨hx,h⟩)⟩

variable {G : Type} [Fintype G] [DecidableEq G]

def boxes : Nat → Finset G → Finset (List (Finset G))
  | 0, _ => {[]}
  | k+1, D => D.powerset.biUnion fun x => (boxes k (D \ x)).image (x :: ·)

omit [Fintype G] in
theorem mem_boxes (xs : List (Finset G)) (k : Nat) (D : Finset G) :
    xs ∈ boxes k D ↔ Legal D k xs := by
  induction k generalizing xs D with
  | zero => cases xs <;> simp [boxes,Legal,Fits]
  | succ k ih =>
    cases xs with
    | nil => simp [boxes,Legal]
    | cons x xs => simp [boxes,Legal,Fits,ih,and_left_comm,and_assoc,and_comm]

omit [Fintype G] in
theorem best {k : Nat} {D : Finset G} {P : List (Finset G) → Prop}
    (ne : ∃ xs, Legal D k xs ∧ ¬ P xs)
    (price : α → List (Finset G) → ℝ) (score : List α) :
    ∃ ys, Legal D k ys ∧ ¬ P ys ∧
      ∀ xs, Legal D k xs → P xs ∨ Weak price xs ys score := by
  classical
  let B := (boxes k D).filter (fun x => ¬ P x)
  have hn : B.Nonempty := by
    obtain ⟨x,hx,he⟩ := ne
    exact ⟨x,mem_filter.mpr ⟨(mem_boxes _ _ _).mpr hx,he⟩⟩
  obtain ⟨ys,hy,he⟩ := optimizer price score hn
  obtain ⟨hl,hp⟩ := mem_filter.mp hy
  refine ⟨ys,(mem_boxes _ _ _).mp hl,hp,?_⟩
  intro x hx
  exact or_iff_not_imp_left.mpr (fun h => he _ (mem_filter.mpr ⟨(mem_boxes _ _ _).mpr hx,h⟩))

end Lex
end Fair
