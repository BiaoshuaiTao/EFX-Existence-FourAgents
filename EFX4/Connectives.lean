import EFX4.Syntax

/-! Arithmetic and propositional expressions. A conjunction (and similarly
a disjunction) retains its list of conjuncts so that a surrounding conjunction
does not need the code of any intermediate grouping. -/
namespace Fair
open Logic

def Tracks (a : Pool) (e : World) (x : RCode × BCode) (v : ℝ × Prop) : Prop :=
  RepR a e x.1 v.1 ∧ RepB a e x.2 v.2

namespace Tracks
variable {a : Pool} {e : World} (ha : a.valid)
variable {x y z : RCode × BCode} {u v w : ℝ × Prop}
include ha

theorem real {x : RCode} {r : ℝ} (h : RepR a e x r) :
    Tracks a e ((codes a).val x) (actual.val r) := by
  rw [act_val]; exact ⟨h,(codes_ok ha e).bot⟩

theorem prop {x : BCode} {p : Prop} (h : RepB a e x p) :
    Tracks a e ((codes a).pred x) (actual.pred p) := by
  rw [act_pred]; exact ⟨(codes_ok ha e).zero,h⟩

theorem truth (b : Bool) : Tracks a e ((codes a).truth b) (actual.truth b) := by
  cases b
  · rw [act_truth]; simp only [Bool.false_eq_true]; exact ⟨(codes_ok ha e).zero,(codes_ok ha e).bot⟩
  · rw [act_truth]; simp only [eq_self]; exact ⟨(codes_ok ha e).zero,(codes_ok ha e).top⟩

theorem unary (o : Unary) (h : Tracks a e x u) :
    Tracks a e ((codes a).unary o x) (actual.unary o u) := by
  cases o
  · exact prop ha ((codes_ok ha e).neg h.2)
  · exact real ha ((codes_ok ha e).scale _ h.1)
  · exact real ha ((codes_ok ha e).divide _ h.1)

theorem binary (o : Binary) (h : Tracks a e x u) (k : Tracks a e y v) :
    Tracks a e ((codes a).binary o x y) (actual.binary o u v) := by
  have t := codes_ok ha e
  cases o <;> simp only [Logic.binary]
  · exact real ha (t.add h.1 k.1)
  · rw [actual_sub]; exact real ha (t.sub h.1 k.1)
  · rw [actual_lt]; exact prop ha (t.lt h.1 k.1)
  · exact prop ha (t.le h.1 k.1)
  · rw [actual_eq]; exact prop ha (t.eq h.1 k.1)
  · rw [actual_selectB]; exact prop ha (t.selectB h.2 k.2 (t.neg k.2))
  · exact prop ha (t.all (.cons h.2 (.cons k.2 .nil)))
  · exact prop ha (t.any (.cons h.2 (.cons k.2 .nil)))
  · exact real ha (t.branch (t.le h.1 k.1) k.1 h.1)

theorem cond (b : Bool) (h : Tracks a e x u) (i : Tracks a e y v) (j : Tracks a e z w) :
    Tracks a e ((codes a).choose b x y z) (actual.choose b u v w) := by
  cases b
  · exact real ha ((codes_ok ha e).branch h.2 i.1 j.1)
  · simp only [choose,↓reduceIte,actual_selectB]
    exact prop ha ((codes_ok ha e).selectB h.2 i.2 j.2)

end Tracks

structure Result where
  out : RCode × BCode
  ands : List BCode
  ors : List BCode
  deriving Inhabited

namespace Result

def wrap (x : RCode × BCode) : Result := ⟨x,[x.2],[x.2]⟩

def unite (a : Pool) (o : Binary) (x y : Result) : Result :=
  if o == .conj then
    let z := x.ands ++ y.ands
    let b := (codes a).all z
    ⟨(codes a).pred b,z,[b]⟩
  else if o == .disj then
    let z := x.ors ++ y.ors
    let b := (codes a).any z
    ⟨(codes a).pred b,[b],z⟩
  else wrap ((codes a).binary o x.out y.out)

structure Ok (a : Pool) (e : World) (x : Result) (u : ℝ × Prop) : Prop where
  out : Tracks a e x.out u
  ands : ∃ ps, List.Forall₂ (RepB a e) x.ands ps ∧ (actual.all ps ↔ u.2)
  ors : ∃ ps, List.Forall₂ (RepB a e) x.ors ps ∧ (actual.any ps ↔ u.2)

variable {a : Pool} {e : World}

theorem wrap_ok {x : RCode × BCode} {u : ℝ × Prop} (h : Tracks a e x u) :
    Ok a e (wrap x) u :=
  ⟨h,⟨[u.2],.cons h.2 .nil,by simp⟩,⟨[u.2],.cons h.2 .nil,by simp⟩⟩

theorem all_append (ps qs : List Prop) :
    actual.all (ps++qs) ↔ actual.all ps ∧ actual.all qs := by
  induction ps <;> simp_all [and_assoc]

theorem any_append (ps qs : List Prop) :
    actual.any (ps++qs) ↔ actual.any ps ∨ actual.any qs := by
  induction ps <;> simp_all [or_assoc]

theorem join_rel {α β : Type} {R : α → β → Prop} {xs ys us vs}
    (h : List.Forall₂ R xs ys) (k : List.Forall₂ R us vs) :
    List.Forall₂ R (xs++us) (ys++vs) := by
  induction h with
  | nil => exact k
  | cons t _ ih => exact .cons t ih

theorem unite_ok (ha : a.valid) (o : Binary) {x y : Result} {u v : ℝ × Prop}
    (h : Ok a e x u) (k : Ok a e y v) :
    Ok a e (unite a o x y) (actual.binary o u v) := by
  unfold unite
  split
  next he =>
    obtain ⟨ps,hp,hq⟩ := h.ands
    obtain ⟨qs,kp,kq⟩ := k.ands
    have e1 := join_rel hp kp
    have e2 := (codes_ok ha e).all e1
    have eq := (all_append ps qs).trans (and_congr hq kq)
    rw [eq] at e2
    rw [eq_of_beq he,act_conj]
    exact ⟨⟨(codes_ok ha e).zero,e2⟩,⟨_,e1,eq⟩,⟨_,.cons e2 .nil,by simp⟩⟩
  next =>
    split
    next he =>
      obtain ⟨ps,hp,hq⟩ := h.ors
      obtain ⟨qs,kp,kq⟩ := k.ors
      have e1 := join_rel hp kp
      have e2 := (codes_ok ha e).any e1
      have eq := (any_append ps qs).trans (or_congr hq kq)
      rw [eq] at e2
      rw [eq_of_beq he,act_disj]
      exact ⟨⟨(codes_ok ha e).zero,e2⟩,⟨_,.cons e2 .nil,by simp⟩,⟨_,e1,eq⟩⟩
    next => exact wrap_ok (Tracks.binary ha o h.out k.out)

end Result
end Fair
