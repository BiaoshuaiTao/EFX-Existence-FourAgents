import EFX4.Spec

namespace Fair

/-! Instantiation of a previous theorem, including row reindexing, scalar
substitution and allocating its outputs. If the antecedent fails, the
outputs can be arbitrary legal choices. -/
structure Invocation where
  rows : List Nat
  args : List Parameter
  xs : List Diagram
  deriving Inhabited

namespace Invocation

def limited (n : Nat) : Parameter → Bool
  | .scalar _ => true
  | .cost _ d _ => d.upper ≤ n

def frame (a : Invocation) (c : Claim) : Frame :=
  ⟨Space.plug c.ins .initial a.xs,
   fun i => a.rows[i]?.getD 0,
   fun i => a.args[i]?.getD (.scalar 0)⟩

def later (f : Frame) (c : Claim) (n : Nat) : Frame :=
  {f with v := Space.fill c.outs f.v n}

def check (s : State) (t : Theory) (a : Invocation) (c : Claim) : Bool :=
  (s.n+c.outs.length ≤ Term.limit) &&
  bounded a.xs s.n && a.args.all (limited s.n) &&
  Space.allows s t c.ins .initial a.xs

def result (s : State) (t : Theory) (a : Invocation) (c : Claim) : State :=
  let f := a.frame c
  let p := c.requires.convert f
  let q := c.ensures.convert (later f c s.n)
  (s.grow c.outs.length).add t (Term.ifThen p q)

theorem frame_bound {a : Invocation} {n : Nat} (c : Claim)
    (h : Bounded a.xs n) (e : a.args.all (limited n)) : (a.frame c).Within n := by
  refine ⟨Space.plug_bound (Values.initial_within _) h _,?_⟩
  intro i
  simp only [frame]
  cases he : a.args[i]? with
  | none => trivial
  | some p =>
    have hp := List.all_eq_true.mp e _ (List.mem_of_getElem? he)
    cases p
    · trivial
    · simpa [limited] using hp

theorem later_bound {f : Frame} {n : Nat} (c : Claim) (h : f.Within n) :
    (later f c n).Within (n+c.outs.length) :=
  ⟨Space.fill_bound h.1 _,(h.mono (Nat.le_add_right _ _)).2⟩

variable {G : Type} [Fintype G] [DecidableEq G] {s : State} {t : Theory}
  {a : Invocation} {c : Claim}

theorem conditional (hc : c.TrueOn G) (m : Market G) {v : Values (Finset G)}
    (h : Space.Accept c.ins .empty v) :
    ∃ w, Space.Accept c.outs v w ∧ ((c.requires.eval m v).2 → (c.ensures.eval m w).2) := by
  by_cases p : (c.requires.eval m v).2
  · obtain ⟨w,g,e⟩ := hc m v h p
    exact ⟨w,g,fun _ => e⟩
  · obtain ⟨w,g⟩ := Space.possible c.outs v
    exact ⟨w,g,fun hp => False.elim (p hp)⟩

theorem sound (ht : t.good) (m : Market G) (hc : c.TrueOn G) (q : check s t a c) :
    State.Progress t m s (result s t a c) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bounded_iff] at q
  obtain ⟨⟨⟨hl,hx⟩,ha⟩,hd⟩ := q
  let f := a.frame c
  let g := later f c s.n
  have hf : f.Within s.n := frame_bound c hx ha
  have hg : g.Within (s.n+c.outs.length) := later_bound _ hf
  have hn := le_trans (Nat.le_add_right _ _) hl
  refine ⟨Nat.le_add_right _ c.outs.length,?_⟩
  intro u h
  have accept : Space.Accept c.ins .empty (f.v.render u) := by
    rw [←Values.initial_render u]
    exact Space.plug_sound h.here ht hd
  obtain ⟨w,hw,he⟩ := conditional hc (f.market m u) accept
  obtain ⟨z,hz,gz⟩ := Space.realize hf.1 hw
  refine ⟨z,hz,(h.grow hz c.outs.length).add ht ?_⟩
  intro y hy
  have e := hz.trans (hy.lower (Nat.le_add_right _ c.outs.length))
  have hyw : g.v.render y = w := (Values.render_agree hg.1 hy).symm.trans gz
  rw [Term.ifThen_ok,Term.convert_ok m y hf hn,Term.convert_ok m y hg hl]
  change (c.requires.eval (f.market m y) (f.v.render y)).2 →
    (c.ensures.eval (f.market m y) (g.v.render y)).2
  rw [←Frame.stable m hf e,←Values.render_agree hf.1 e,hyw]
  exact he

end Invocation
end Fair
