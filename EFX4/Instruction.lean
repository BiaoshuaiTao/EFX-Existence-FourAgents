import EFX4.Witness

namespace Fair

def Verified (G : Type) [Fintype G] [DecidableEq G] (prior : Array Claim) : Prop :=
  ∀ c ∈ prior, c.TrueOn G

inductive Instruction where
  | derive (ls : Clause) (r : Refutation)
  | call (idx : Nat) (a : Invocation)
  | pick (d : Diagram) (i : Nat)
  | minimal (a : Aliases) (d : Diagram) (xs : State.Tests)
  | maximal (a : Aliases) (i : Nat) (d b : Diagram) (k : Formula)
  | inst (q : Survey) (xs : List Diagram)
  | choose (q : Survey) (i : Nat) (fs : List Formula) (init : Option (List Diagram))
  | compare (i : Nat) (xs : List Diagram)
  deriving Inhabited

namespace Instruction

def takeIf (b : Bool) (x : State) : Option State := if b then some x else none

theorem takeIf_ok {b x y} (h : takeIf b x = some y) : b = true ∧ x = y := by
  unfold takeIf at h
  split at h
  next e => exact ⟨e,Option.some.inj h⟩
  next => contradiction

def run (prior : Array Claim) (t : Theory) (s : State) : Instruction → Option State
  | .derive ls r => takeIf (s.justify t ls r) (s.record ls)
  | .call idx a => do
    let c ← prior[idx]?
    takeIf (a.check s t c) (a.result s t c)
  | .pick d i => takeIf (d.upper ≤ s.n && s.known t (Term.nonempty d))
      (s.select t d (State.pickFacts d i))
  | .minimal a d xs => takeIf (s.checkMin t a d xs) (s.select t d (State.testsFacts (Names.values a) xs))
  | .maximal a i d b k => takeIf (s.checkMax t a i d b k)
      (s.select t d (State.maxFacts i d b (k.snap (Names.values a))))
  | .inst q xs => takeIf (q.instanceCheck s t xs) (s.add t (q.instantiate xs))
  | .choose q i fs init => takeIf (q.check s t init) (q.choose s t i fs)
  | .compare i xs => do
    let z ← s.memory.lookup i
    takeIf (s.compareOK t z xs) (s.add t (z.report xs))

variable {G : Type} [Fintype G] [DecidableEq G] {prior : Array Claim} {t : Theory} {s s' : State}

theorem sound (hp : Verified G prior) (ht : t.good) (m : Market G) {ins : Instruction}
    (h : ins.run prior t s = some s') : State.Progress t m s s' := by
  cases ins with
  | derive ls r =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    exact State.record_ok ht m e
  | call idx a =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨c,hc,he⟩ := h
    obtain ⟨e,rfl⟩ := takeIf_ok he
    exact Invocation.sound ht m (hp c (Array.mem_of_getElem? hc)) e
  | pick d i =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact State.pick_ok ht m i e.1 e.2
  | minimal a d xs =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    exact State.min_ok ht m e
  | maximal a i d b k =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    exact State.max_ok ht m e
  | inst q xs =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    exact Survey.inst_ok ht m e
  | choose q i fs init =>
    obtain ⟨e,rfl⟩ := takeIf_ok h
    exact Survey.choose_ok ht m e i fs
  | compare i xs =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,he⟩ := h
    obtain ⟨e,rfl⟩ := takeIf_ok he
    exact State.compare_ok ht m hz e

end Instruction

structure Scope where
  a : Aliases
  guard : Formula
  target : Formula
  deriving Inhabited

namespace Scope

def test (p : Scope) := p.guard.snap (Names.values p.a)
def goal (p : Scope) := p.target.snap (Names.values p.a)
def enter (p : Scope) (t : Theory) (s : State) := s.add t p.test
def check (p : Scope) (t : Theory) (s r : State) :=
  (s.n ≤ Term.limit) && Names.within p.a s.n && r.known t p.goal
def exit (p : Scope) (t : Theory) (s r : State) :=
  {s with n := r.n}.add t (Term.ifThen p.test p.goal)

theorem sound {G : Type} [Fintype G] [DecidableEq G] {t : Theory} {s r : State} {p : Scope}
    (ht : t.good) {m : Market G} (hi : State.Progress t m (p.enter t s) r)
    (h : p.check t s r) : State.Progress t m s (p.exit t s r) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,ha⟩,hg⟩ := h
  have hv := Names.sound ha
  have eq : s.n ≤ r.n := hi.1
  refine ⟨eq,?_⟩
  intro u hu
  have vu : State.Valid t m {s with n := r.n} u := fun w e => hu w (e.lower eq)
  refine ⟨u,Agree.refl _ _,vu.add ht ?_⟩
  intro w ew
  rw [Term.ifThen_ok]
  intro hp
  have start : State.Valid t m (p.enter t s) w := by
    intro y ey
    have e : Agree s.n w y := ey
    have g := hu y ((ew.lower eq).trans e)
    apply g.add ht
    rw [test,←Term.snap_stable m hv hn e]
    exact hp
  obtain ⟨y,ey,hy⟩ := hi.2 w start
  rw [goal,Term.snap_stable m hv hn ey]
  exact hy.here.known ht hg

end Scope
end Fair
