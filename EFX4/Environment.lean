import EFX4.Blocks
import EFX4.Background

namespace Fair

/-! Free and bound set variables, with a separate slot for each tuple entry. -/
structure Values (α : Type) where
  free : Nat → α
  bound : Nat → Nat → α

namespace Values

def push {α : Type} (p : Values α) (xs : List α) (zero : α) : Values α :=
  ⟨p.free, fun i j => match i with
    | 0 => xs[j]?.getD zero
    | k+1 => p.bound k j⟩

def zeroed {α : Type} (z : α) (f : Nat → α) : Values α := ⟨f,fun _ _ => z⟩

def shift {α : Type} (p : Values α) (i : Nat) (x : α) : Values α :=
  ⟨Function.update p.free i x,p.bound⟩

variable {G : Type} [Fintype G] [DecidableEq G]

def render (v : Values Diagram) (u : SetEnv G) : Values (Finset G) :=
  ⟨fun i => (v.free i).set u,fun i j => (v.bound i j).set u⟩

def Within (v : Values Diagram) (n : Nat) :=
  (∀ i, (v.free i).upper ≤ n) ∧ (∀ i j, (v.bound i j).upper ≤ n)

theorem render_agree {v : Values Diagram} {u t : SetEnv G} {n : Nat} (h : Within v n)
    (q : Agree n u t) : render v u = render v t := by
  unfold render
  exact congrArg₂ Values.mk (funext (fun i => Diagram.set_agree q (h.1 i)))
    (funext (fun i => funext (fun j => Diagram.set_agree q (h.2 i j))))

theorem render_push (v : Values Diagram) (u : SetEnv G) (xs : List Diagram) :
    render (push v xs .bot) u = push (render v u) (Blocks.realize u xs) ∅ := by
  unfold render push
  refine congrArg₂ Values.mk rfl ?_
  funext i j
  cases i with
  | succ => rfl
  | zero =>
    simp only [Blocks.realize,List.getElem?_map]
    cases xs[j]? <;> simp

theorem push_within {v : Values Diagram} {n : Nat} {ds : List Diagram}
    (h : Within v n) (e : ∀ d ∈ ds, d.upper ≤ n) :
    Within (push v ds .bot) n := by
  refine ⟨h.1,?_⟩
  intro i j
  cases i with
  | succ => exact h.2 _ _
  | zero =>
    simp only [push]
    cases he : ds[j]? with
    | some d => exact e d (List.mem_of_getElem? he)
    | none => exact Nat.zero_le _

theorem Within.mono {v : Values Diagram} {k n : Nat} (h : Within v n) (e : n ≤ k) :
    Within v k := ⟨fun i => le_trans (h.1 i) e,fun i j => le_trans (h.2 i j) e⟩

end Values

inductive SWord
  | free (i : Nat)
  | bound (d j : Nat)
  | top
  | bot
  | union (x y : SWord)
  | inter (x y : SWord)
  | diff (x y : SWord)
  | xor (x y : SWord)
  deriving Inhabited, DecidableEq, Hashable, Repr

namespace SWord

variable {G : Type} [Fintype G] [DecidableEq G]

def actual (v : Values (Finset G)) : SWord → Finset G
  | .free i => v.free i
  | .bound d j => v.bound d j
  | .top => Finset.univ
  | .bot => ∅
  | .union x y => x.actual v ∪ y.actual v
  | .inter x y => x.actual v ∩ y.actual v
  | .diff x y => x.actual v \ y.actual v
  | .xor x y => (x.actual v \ y.actual v) ∪ (y.actual v \ x.actual v)

def ground (v : Values Diagram) : SWord → Diagram
  | .free i => v.free i
  | .bound d j => v.bound d j
  | .top => .top
  | .bot => .bot
  | .union x y => (x.ground v).join (y.ground v)
  | .inter x y => (x.ground v).meet (y.ground v)
  | .diff x y => (x.ground v).diff (y.ground v)
  | .xor x y => (x.ground v).xor (y.ground v)

@[simp] theorem realize (v : Values Diagram) (u : SetEnv G) (x : SWord) :
    (x.ground v).set u = x.actual (v.render u) := by
  induction x <;> simp_all [ground,actual,Values.render]

theorem upper {v : Values Diagram} {n : Nat} (h : v.Within n) (x : SWord) :
    (x.ground v).upper ≤ n := by
  induction x with
  | free i => exact h.1 i
  | bound d j => exact h.2 d j
  | top | bot => exact Nat.zero_le _
  | union _ _ a b => exact Diagram.join_bound a b
  | inter _ _ a b => exact Diagram.meet_bound a b
  | diff _ _ a b => exact Diagram.diff_bound a b
  | xor _ _ a b => exact Diagram.xor_bound a b

end SWord

namespace Blocks

theorem split_bound {n : Nat} {d : Diagram} (k : Nat) (h : d.upper ≤ n) :
    ∀ u ∈ split n d k, u.upper ≤ n+k := by
  induction k generalizing n d with
  | zero =>
    intro u hu
    simp [split] at hu
    subst u
    exact h
  | succ k ih =>
    intro u hu
    rw [split,List.mem_cons] at hu
    have hv : (d.meet (Diagram.use n)).upper ≤ n+1 :=
      Diagram.meet_bound (le_trans h (Nat.le_succ _)) (by simp [Diagram.use,Diagram.upper])
    rcases hu with rfl|hu
    · exact hv.trans (by omega)
    · have t := ih (n:=n+1) (Diagram.diff_bound (le_trans h (Nat.le_succ _)) hv) u hu
      omega

theorem tuple_bound {n : Nat} {d : Diagram} (p k : Nat) (h : d.upper ≤ n) :
    ∀ u ∈ tuple p n d k, u.upper ≤ n+k := by
  intro u hu
  exact split_bound k h u ((shuffle_perm p _).mem_iff.mpr (List.mem_of_mem_take hu))

end Blocks
end Fair
