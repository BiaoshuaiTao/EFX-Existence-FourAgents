import EFX4.Compile

/-! A state has an initial segment of assigned set variables. Every stored
literal must remain true under every extension of the segment. A stored
choice can also be compared with challengers introduced at later stages. -/
namespace Fair

def Bounded (xs : List Diagram) (n : Nat) : Prop := ∀ d ∈ xs, d.upper ≤ n

def bounded (xs : List Diagram) (n : Nat) := xs.all fun d => d.upper ≤ n
theorem bounded_iff {xs : List Diagram} {n : Nat} : bounded xs n ↔ Bounded xs n := by
  simp [bounded,Bounded]

theorem Bounded.mono {xs : List Diagram} {n k : Nat} (h : Bounded xs n) (e : n ≤ k) :
    Bounded xs k := fun d hd => le_trans (h d hd) e

structure Watch where
  k : Nat
  d : Diagram
  report : List Diagram → Snap

structure State where
  n : Nat
  facts : Clause
  memory : List (Nat × Watch) := []

variable {G : Type} [Fintype G] [DecidableEq G]

def Watch.Sound (m : Market G) (u : SetEnv G) (z : Watch) : Prop :=
  ∀ ds : List Diagram, Bounded ds Term.limit →
    Legal (z.d.set u) z.k (Blocks.realize u ds) → ((z.report ds).denote m u).2

noncomputable def Theory.b (t : Theory) (m : Market G) (u : SetEnv G) :=
  (t.pool.world (t.world m u)).b

namespace State

def Here (t : Theory) (m : Market G) (s : State) (u : SetEnv G) : Prop :=
  TrueList (t.b m u) s.facts ∧ ∀ p ∈ s.memory, p.2.Sound m u

def Valid (t : Theory) (m : Market G) (s : State) (u : SetEnv G) : Prop :=
  ∀ w, Agree s.n u w → Here t m s w

def Progress (t : Theory) (m : Market G) (s s' : State) : Prop :=
  s.n ≤ s'.n ∧ ∀ u, Valid t m s u → ∃ w, Agree s.n u w ∧ Valid t m s' w

def start (t : Theory) (n : Nat) : State := ⟨n,1::t.bg.roots,[]⟩
def grow (s : State) (k : Nat) : State := {s with n := s.n+k}
def more (s : State) (t : Theory) (xs : List Snap) : State :=
  {s with facts := xs.filterMap t.literal ++ s.facts}
def add (s : State) (t : Theory) (x : Snap) : State := s.more t [x]
def save (s : State) (i : Nat) (z : Watch) : State :=
  {s with memory := (i,z)::s.memory}
def known (s : State) (t : Theory) (x : Snap) : Bool :=
  match t.literal x with
  | none => false
  | some l => s.facts.contains l

def justify (s : State) (t : Theory) (ls : Clause) (r : Refutation) : Bool :=
  if ls.contains 0 then false else
  match (codes t.pool).all (ls.map some) with
  | none => false
  | some l => contradicts t.pool (-l :: s.facts) r

def record (s : State) (ls : Clause) : State :=
  {s with facts := ls ++ s.facts}

variable {t : Theory} {m : Market G} {s s' s'' : State} {u w : SetEnv G}

theorem start_valid (ht : t.good) (m : Market G) (n : Nat) (u : SetEnv G) :
    Valid t m (start t n) u := by
  intro w _
  refine ⟨?_,by simp [start]⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact (rep_one (Theory.valid ht) _).2.mpr trivial
  · exact Background.sound ht m w (t.book.meaning m w) _ hl

theorem Progress.refl (t : Theory) (m : Market G) (s : State) : Progress t m s s :=
  ⟨le_rfl,fun u h => ⟨u,Agree.refl _ _,h⟩⟩

theorem Progress.trans (h : Progress t m s s') (e : Progress t m s' s'') :
    Progress t m s s'' := by
  refine ⟨h.1.trans e.1,?_⟩
  intro u hu
  obtain ⟨v,hv,ev⟩ := h.2 u hu
  obtain ⟨z,hz,ez⟩ := e.2 v ev
  exact ⟨z,hv.trans (hz.lower h.1),ez⟩

theorem Valid.here (h : Valid t m s u) : Here t m s u := h u (Agree.refl _ _)

theorem Valid.grow (h : Valid t m s u) (e : Agree s.n u w) (k : Nat) :
    Valid t m (s.grow k) w :=
  fun z he => h z (e.trans (he.lower (Nat.le_add_right _ _)))

theorem Here.more (h : Here t m s u) (ht : t.good) {xs : List Snap}
    (g : ∀ x ∈ xs, (x.denote m u).2) : Here t m (s.more t xs) u := by
  refine ⟨?_,h.2⟩
  intro l hl
  rcases List.mem_append.mp hl with hz|hz
  · obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp hz
    exact (Theory.literal_ok ht m u x _ he).2.mpr (g x hx)
  · exact h.1 _ hz

theorem Here.add (h : Here t m s u) (ht : t.good) {x : Snap} (g : (x.denote m u).2) :
    Here t m (s.add t x) u :=
  h.more ht (by simpa)

theorem Here.save (h : Here t m s u) {z : Watch} (k : Nat) (hz : z.Sound m u) :
    Here t m (s.save k z) u := by
  refine ⟨h.1,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hk
  · exact hz
  · exact h.2 p hk

theorem Here.known (h : Here t m s u) (ht : t.good) {x : Snap} (g : s.known t x) :
    (x.denote m u).2 := by
  unfold State.known at g
  split at g
  · contradiction
  next l he => exact (Theory.literal_ok ht m u x _ he).2.mp (h.1 l (by simpa using g))

theorem Valid.add (h : Valid t m s u) (ht : t.good) {x : Snap}
    (g : ∀ w, Agree s.n u w → (x.denote m w).2) : Valid t m (s.add t x) u :=
  fun w e => (h w e).add ht (g w e)

theorem record_ok (ht : t.good) (m : Market G) {ls : Clause} {r : Refutation}
    (c : s.justify t ls r) : Progress t m s (s.record ls) := by
  refine ⟨le_rfl,fun u h => ⟨u,Agree.refl _ _,?_⟩⟩
  intro w e
  have hz := h w e
  refine ⟨?_,hz.2⟩
  unfold justify at c
  split at c
  · contradiction
  next h0 =>
    have hn : 0 ∉ ls := by simpa using h0
    have ha := Theory.valid ht
    have rel : List.Forall₂ (RepB t.pool (t.world m w)) (ls.map some)
        (ls.map (Says (t.b m w))) := by
      apply rel_map
      intro i hi j hj
      cases hj
      exact ⟨by rintro rfl; contradiction,Iff.rfl⟩
    have ha' := (codes_ok ha _).all rel
    rw [all_map] at ha'
    split at c
    · contradiction
    next l hl =>
      have key := refuted ha _ hz.1 (ha' _ hl) c
      intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · exact key j hj
      · exact hz.1 j hj

end State
end Fair
