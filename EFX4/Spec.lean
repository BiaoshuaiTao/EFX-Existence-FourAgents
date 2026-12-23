import EFX4.Domains

namespace Fair

abbrev Space := List (Nat × SWord)

structure Claim where
  ins : Space
  requires : Formula
  outs : Space
  ensures : Formula
  deriving Inhabited, DecidableEq, Repr

variable {G : Type} [Fintype G] [DecidableEq G]

namespace Values

def empty : Values (Finset G) := zeroed ∅ (fun _ => ∅)
def initial : Values Diagram := zeroed .bot (fun _ => .bot)
theorem initial_within (n : Nat) : initial.Within n :=
  ⟨fun _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
@[simp] theorem initial_render (u : SetEnv G) : initial.render u = empty := by
  simp [render,empty,initial,zeroed]

theorem shift_bound {v : Values Diagram} {n : Nat} (h : v.Within n) (i : Nat)
    {d : Diagram} (hd : d.upper ≤ n) : (v.shift i d).Within n := by
  refine ⟨?_,h.2⟩
  intro j
  by_cases e : j = i
  · subst j; simpa [shift]
  · simpa [shift,e] using h.1 j

@[simp] theorem render_shift (v : Values Diagram) (u : SetEnv G) (i : Nat) (d : Diagram) :
    (v.shift i d).render u = (v.render u).shift i (d.set u) := by
  unfold render shift
  refine congrArg₂ Values.mk ?_ rfl
  funext j
  by_cases e : j = i
  · subst j; simp
  · simp [e]

end Values

namespace Space

def Accept : Space → Values (Finset G) → Values (Finset G) → Prop
  | [], v, w => v = w
  | (i,D)::bs, v, w => ∃ x ⊆ D.actual v, Accept bs (v.shift i x) w

theorem possible (bs : Space) (v : Values (Finset G)) : ∃ w, Accept bs v w := by
  induction bs generalizing v with
  | nil => exact ⟨v,rfl⟩
  | cons p bs ih =>
    obtain ⟨w,hw⟩ := ih (v.shift p.1 ∅)
    exact ⟨w,∅,Finset.empty_subset _,hw⟩

def plug : Space → Values Diagram → List Diagram → Values Diagram
  | (i,_)::bs, v, x::xs => plug bs (v.shift i x) xs
  | _, v, _ => v

def allows (s : State) (t : Theory) : Space → Values Diagram → List Diagram → Bool
  | [], _, [] => true
  | (i,D)::bs, v, x::xs => s.subset t x (D.ground v) && allows s t bs (v.shift i x) xs
  | _, _, _ => false

theorem plug_bound {v : Values Diagram} {n : Nat} {xs : List Diagram}
    (h : v.Within n) (e : Bounded xs n) (bs : Space) : (plug bs v xs).Within n := by
  induction bs generalizing v xs with
  | nil => exact h
  | cons p bs ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      exact ih (Values.shift_bound h p.1 (e x (by simp))) (fun d hd => e d (by simp [hd]))

theorem plug_sound {s : State} {t : Theory} {m : Market G} {u : SetEnv G}
    (h : State.Here t m s u) (ht : t.good) {bs : Space} {v : Values Diagram}
    {xs : List Diagram} (a : allows s t bs v xs) :
    Accept bs (v.render u) ((plug bs v xs).render u) := by
  induction bs generalizing v xs with
  | nil =>
    cases xs
    · rfl
    · contradiction
  | cons p bs ih =>
    rcases p with ⟨i,D⟩
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [allows,Bool.and_eq_true] at a
      rw [Accept,plug,←SWord.realize]
      refine ⟨x.set u,h.subset ht a.1,?_⟩
      rw [←Values.render_shift]
      exact ih a.2

def clip (d : Diagram) (n : Nat) := d.meet (.use n)
def fill : Space → Values Diagram → Nat → Values Diagram
  | [], v, _ => v
  | (i,D)::bs, v, n => fill bs (v.shift i (clip (D.ground v) n)) (n+1)

theorem clip_bound {d : Diagram} {n : Nat} (h : d.upper ≤ n) :
    (clip d n).upper ≤ n+1 :=
  Diagram.meet_bound (le_trans h (Nat.le_succ n)) (by simp [Diagram.use,Diagram.upper])

theorem clip_realize {d : Diagram} {n : Nat} {u : SetEnv G} (h : d.upper ≤ n)
    {x : Finset G} (hx : x ⊆ d.set u) :
    (clip d n).set (Function.update u n x) = x := by
  rw [clip,Diagram.set_meet,Diagram.set_use,←Diagram.set_agree (Agree.replace u n x) h]
  simp [Finset.inter_eq_right.mpr hx]

theorem fill_bound {v : Values Diagram} {n : Nat} (h : v.Within n) (bs : Space) :
    (fill bs v n).Within (n+bs.length) := by
  induction bs generalizing n v with
  | nil => exact h
  | cons p bs ih =>
    rcases p with ⟨i,D⟩
    rw [fill,List.length_cons,show n+(bs.length+1) = n+1+bs.length by omega]
    exact ih (Values.shift_bound (h.mono (Nat.le_succ _)) i (clip_bound (D.upper h)))

theorem realize {v : Values Diagram} {n : Nat} {bs : Space} {u : SetEnv G}
    {w : Values (Finset G)} (h : v.Within n) (a : Accept bs (v.render u) w) :
    ∃ u' : SetEnv G, Agree n u u' ∧ (fill bs v n).render u' = w := by
  induction bs generalizing n v u with
  | nil => exact ⟨u,Agree.refl _ _,a⟩
  | cons p bs ih =>
    rcases p with ⟨i,D⟩
    rw [Accept,←SWord.realize] at a
    obtain ⟨x,hx,ha⟩ := a
    let u' := Function.update u n x
    have he : Agree n u u' := Agree.replace _ _ _
    let z := clip (D.ground v) n
    have hv : (v.shift i z).Within (n+1) :=
      Values.shift_bound (h.mono (Nat.le_succ _)) i (clip_bound (D.upper h))
    have hz : z.set u' = x := clip_realize (D.upper h) hx
    rw [←hz,Values.render_agree h he,←Values.render_shift] at ha
    obtain ⟨u'',he',h'⟩ := ih hv ha
    exact ⟨u'',he.trans (he'.lower (Nat.le_succ _)),h'⟩

end Space

/-- Meaning of a claim is independent of all parsing, diagrams, and proof data. -/
def Claim.TrueOn (G : Type) [Fintype G] [DecidableEq G] (c : Claim) : Prop :=
  ∀ (m : Market G) (v : Values (Finset G)), Space.Accept c.ins Values.empty v →
    (c.requires.eval m v).2 →
    ∃ w, Space.Accept c.outs v w ∧ (c.ensures.eval m w).2

end Fair
