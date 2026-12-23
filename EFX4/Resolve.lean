import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Dedup

/-! Propositional resolution on signed clause indices. -/
namespace Fair

abbrev Lit := Int
abbrev Clause := List Lit
abbrev BoolEnv := Nat → Prop

def Says (b : BoolEnv) (l : Lit) : Prop :=
  if l < 0 then ¬ b l.natAbs else b l.natAbs

def Holds (b : BoolEnv) (c : Clause) : Prop :=
  ∃ l ∈ c, Says b l

theorem says_flip {b : BoolEnv} {l : Lit} (h : l ≠ 0) :
    Says b (-l) ↔ ¬ Says b l := by
  unfold Lit at *
  by_cases hn : l < 0
  · have : ¬ -l < 0 := by omega
    simp only [Says, hn, this, if_true, if_false, Int.natAbs_neg, not_not]
  · have : -l < 0 := by omega
    simp only [Says, hn, this, if_true, if_false, Int.natAbs_neg, not_not]

theorem holds_empty {b : BoolEnv} : ¬ Holds b [] := by simp [Holds]

def taut : Clause := [1, -1]

theorem holds_taut (b : BoolEnv) : Holds b taut := by
  by_cases h : b 1
  · exact ⟨1, by simp [taut], h⟩
  · exact ⟨-1, by simp [taut], (says_flip (by decide : (1 : Lit) ≠ 0)).mpr h⟩

-- Repetitions and extra complementary pairs are harmless here.
def removeLit (c : Clause) (l : Lit) : Clause := c.filter (· != l)

def resolve (c d : Clause) (p : Lit) : Clause :=
  if p == 0 then c else
  let xs := removeLit c p
  xs ++ (removeLit d (-p)).filter (fun k => !xs.contains k)

theorem resolve_ok {b : BoolEnv} {c d : Clause} (hc : Holds b c) (hd : Holds b d)
    (p : Lit) : Holds b (resolve c d p) := by
  unfold resolve
  split
  · exact hc
  next h =>
    have hp : p ≠ 0 := by simpa using h
    obtain ⟨x,hx,tx⟩ := hc
    obtain ⟨y,hy,ty⟩ := hd
    by_cases hh : x = p
    · subst x
      have hy' : y ≠ -p := by
        intro hh
        subst y
        exact (says_flip hp).mp ty tx
      refine ⟨y, ?_, ty⟩
      rw [List.mem_append]
      by_cases a : y ∈ removeLit c p
      · exact .inl a
      · exact .inr (List.mem_filter.mpr ⟨by simp [removeLit,hy,hy'], by simp [a]⟩)
    · exact ⟨x, List.mem_append.mpr (.inl (by simp [removeLit,hx,hh])),tx⟩

structure Chain where
  first : Nat
  rest : List (Nat × Lit)
  deriving Inhabited

abbrev Clauses := Array Clause

def Valid (b : BoolEnv) (cs : Clauses) : Prop :=
  ∀ c ∈ cs, Holds b c

theorem valid_push {b : BoolEnv} {cs : Clauses} {c : Clause} (h : Valid b cs)
    (hc : Holds b c) : Valid b (cs.push c) := by
  intro d hd
  rcases Array.mem_push.mp hd with a|a
  · exact h d a
  · subst d; exact hc

def takeClause (cs : Clauses) (i : Nat) : Clause := cs[i]?.getD taut

theorem take_ok {b : BoolEnv} {cs : Clauses} (h : Valid b cs) (i : Nat) :
    Holds b (takeClause cs i) := by
  unfold takeClause
  by_cases a : i < cs.size
  · rw [Array.getElem?_eq_getElem a]
    exact h _ (Array.getElem_mem _)
  · rw [Array.getElem?_eq_none (by omega)]
    exact holds_taut b

def follow (cs : Clauses) (xs : List (Nat × Lit)) (c : Clause) : Clause :=
  xs.foldl (fun d t => resolve d (takeClause cs t.1) t.2) c

theorem follow_ok {b : BoolEnv} {cs : Clauses} (h : Valid b cs)
    (xs : List (Nat × Lit)) {c : Clause} (hc : Holds b c) :
    Holds b (follow cs xs c) := by
  induction xs generalizing c with
  | nil => exact hc
  | cons t ts ih => exact ih (resolve_ok hc (take_ok h t.1) t.2)

def closeStep (cs : Clauses) (u : Chain) : Clauses :=
  cs.push (follow cs u.rest (takeClause cs u.first))

theorem close_ok {b : BoolEnv} {cs : Clauses} (h : Valid b cs) (us : List Chain) :
    Valid b (us.foldl closeStep cs) := by
  induction us generalizing cs with
  | nil => exact h
  | cons u us ih => exact ih (valid_push h (follow_ok h _ (take_ok h _)))

def refute (cs : Clauses) (us : List Chain) (i : Nat) : Bool :=
  (takeClause (us.foldl closeStep cs) i).isEmpty

theorem refute_ok {b : BoolEnv} {cs : Clauses} {us : List Chain} {i : Nat}
    (h : Valid b cs) (hr : refute cs us i) : False := by
  have h' := take_ok (close_ok h us) i
  generalize he : takeClause _ _ = t at h'
  have e : t.isEmpty := by rw [← he]; exact hr
  cases t with
  | nil => exact holds_empty h'
  | cons => contradiction

end Fair
