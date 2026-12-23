import EFX4.Target

namespace Fair.Four

open Term Finset

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The four rows and the supplied singleton satisfy the strict gap condition. -/
def Gap (m : Market G) (M Z : Finset G) : Prop :=
  ∀ i : Fin 4, ∀ X ⊆ M, ∀ Y ⊆ M, (m.v i).price Y < (m.v i).price X →
    (m.v i).price Y + (m.v i).price Z < (m.v i).price X

def inputs (M Z : Finset G) := (Values.empty.shift 0 M).shift 1 Z
def outputs (M Z A B C : Finset G) := (((inputs M Z).shift 9 A).shift 10 B).shift 11 C

def four (A B C D : Finset G) (i : Fin 4) : Finset G :=
  match i.val with
  | 0 => A
  | 1 => B
  | 2 => C
  | _ => D

def Partition (M : Finset G) (X : Fin 4 → Finset G) :=
  (∀ i, X i ⊆ M) ∧ ∀ g ∈ M, ∃! i, g ∈ X i

theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

omit [Fintype G] in
theorem partition {M A B C : Finset G} (ha : A ⊆ M) (hb : B ⊆ M \ A)
    (hc : C ⊆ (M \ A) \ B) :
    Partition M (four A B C (((M \ A) \ B) \ C)) := by
  constructor
  · intro i g h
    rcases four_cases i with rfl|rfl|rfl|rfl
    · exact ha h
    · exact (mem_sdiff.mp (hb h)).1
    · exact (mem_sdiff.mp (mem_sdiff.mp (hc h)).1).1
    · exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).1
  · intro g hg
    have b : g ∈ B → g ∉ A := fun h => (mem_sdiff.mp (hb h)).2
    have c : g ∈ C → g ∉ A ∧ g ∉ B := fun h =>
      ⟨(mem_sdiff.mp (mem_sdiff.mp (hc h)).1).2,(mem_sdiff.mp (hc h)).2⟩
    by_cases hA : g ∈ A
    · refine ⟨0,hA,?_⟩
      intro i hi
      rcases four_cases i with rfl|rfl|rfl|rfl
      · rfl
      · exact False.elim (b hi hA)
      · exact False.elim ((c hi).1 hA)
      · exact False.elim ((mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hi).1).1).2 hA)
    by_cases hB : g ∈ B
    · refine ⟨1,hB,?_⟩
      intro i hi
      rcases four_cases i with rfl|rfl|rfl|rfl
      · contradiction
      · rfl
      · exact False.elim ((c hi).2 hB)
      · exact False.elim ((mem_sdiff.mp (mem_sdiff.mp hi).1).2 hB)
    by_cases hC : g ∈ C
    · refine ⟨2,hC,?_⟩
      intro i hi
      rcases four_cases i with rfl|rfl|rfl|rfl
      · contradiction
      · contradiction
      · rfl
      · exact False.elim ((mem_sdiff.mp hi).2 hC)
    · refine ⟨3,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hg,hA⟩,hB⟩,hC⟩,?_⟩
      intro i hi
      rcases four_cases i with rfl|rfl|rfl|rfl
      · contradiction
      · contradiction
      · contradiction
      · rfl

theorem supplied {M Z : Finset G} (hd : Disjoint Z M) :
    Space.Accept target.ins .empty (inputs M Z) := by
  refine ⟨M,subset_univ _,Z,?_,rfl⟩
  intro g hg
  exact mem_sdiff.mpr ⟨mem_univ _,by simpa [SWord.actual,Values.shift] using
    (show g ∉ M from fun hm => disjoint_left.mp hd hg hm)⟩

theorem no_gap {m : Market G} {M Z : Finset G} (hg : Gap m M Z) (i : Fin 4)
    {A B : Finset G} (ha : A ⊆ M) (hb : B ⊆ M \ A) :
    ¬ ((badGap i).eval m ((inputs M Z).push [A,B] ∅)).2 := by
  have h : B ⊆ M := fun _ e => (mem_sdiff.mp (hb e)).1
  simp only [badGap,Term.eval,Logic.act_conj,Logic.act_lt,Logic.act_le,Logic.act_add,
    Logic.act_val,SWord.actual,Row.paid,Bool.false_eq_true,↓reduceIte]
  simpa [inputs,Values.push,Values.shift] using
    (show ¬ ((m.v i).price B < (m.v i).price A ∧
      (m.v i).price A ≤ (m.v i).price B + (m.v i).price Z)
     from fun e => (not_le.mpr (hg i _ ha _ h e.1)) e.2)

theorem premise {m : Market G} {M Z : Finset G} (hd : Disjoint Z M) (hz : Z.card = 1)
    (hg : Gap m M Z) : (requirement.eval m (inputs M Z)).2 := by
  rw [requirement,Term.eval,Logic.act_conj]
  refine ⟨?_,?_⟩
  · simp [Term.eval,SWord.actual,inputs,Values.shift,hz]
  · rw [Term.eval,Logic.act_conj]
    refine ⟨?_,?_⟩
    · simp [Term.eval,SWord.actual,inputs,Values.shift,disjoint_iff_inter_eq_empty.mp hd]
    · rw [Term.eval,Logic.act_pred]
      intro xs hx
      have he : (SWord.free 0).actual (inputs M Z) = M := by
        simp [SWord.actual,inputs,Values.shift]
      rw [he] at hx
      obtain ⟨hl,hf⟩ := hx
      match xs with
      | [A,B] =>
        simp only [Fits] at hf
        simp only [Term.eval,Logic.act_not,Logic.act_disj,not_or]
        exact ⟨no_gap hg 0 hf.1 hf.2.1,no_gap hg 1 hf.1 hf.2.1,no_gap hg 2 hf.1 hf.2.1,
          no_gap hg 3 hf.1 hf.2.1⟩
      | [] | [_] | _::_::_::_ => simp at hl

end Fair.Four
