import EFX4.Lex

namespace Fair

structure Survey where
  a : Aliases
  k : Nat
  d : SWord
  body : Formula
  deriving Inhabited

namespace Survey

def v (q : Survey) := Names.values q.a
def dom (q : Survey) := q.d.ground q.v
def all (q : Survey) := (Term.all q.k q.d q.body).snap q.v
def see (q : Survey) (xs : List Diagram) (f : Formula) := f.snap (q.v.push xs .bot)
def atBody (q : Survey) (xs : List Diagram) := q.see xs q.body
def allows (s : State) (t : Theory) (q : Survey) (xs : List Diagram) :=
  bounded xs Term.limit && s.legal t q.dom q.k xs
def instanceCheck (s : State) (t : Theory) (q : Survey) (xs : List Diagram) :=
  Names.within q.a Term.limit && allows s t q xs

def instantiate (q : Survey) (xs : List Diagram) := Term.ifThen q.all (q.atBody xs)

variable {G : Type} [Fintype G] [DecidableEq G]

noncomputable def prices (m : Market G) (u : SetEnv G) (q : Survey) (f : Formula)
    (xs : List (Finset G)) := (f.eval m ((q.v.render u).push xs ∅)).1

def Bad (m : Market G) (u : SetEnv G) (q : Survey) (xs : List (Finset G)) : Prop :=
  (q.body.eval m ((q.v.render u).push xs ∅)).2

variable {q : Survey} {s : State} {t : Theory} {xs ys : List Diagram}

theorem at_ok (m : Market G) (u : SetEnv G) (h : q.v.Within Term.limit)
    (hx : Bounded xs Term.limit) (f : Formula) :
    (q.see xs f).denote m u = f.eval m ((q.v.render u).push (Blocks.realize u xs) ∅) := by
  rw [see,Term.snap_ok m u (Values.push_within h hx) le_rfl,Values.render_push]

theorem body_ok (m : Market G) (u : SetEnv G) (h : q.v.Within Term.limit)
    (hx : Bounded xs Term.limit) :
    ((q.atBody xs).denote m u).2 ↔ q.Bad m u (Blocks.realize u xs) := by
  rw [atBody,at_ok m u h hx]
  rfl

theorem all_ok (m : Market G) (u : SetEnv G) (h : q.v.Within Term.limit) :
    (q.all.denote m u).2 ↔ ∀ zs, Legal (q.dom.set u) q.k zs → q.Bad m u zs := by
  rw [all,Term.snap_ok m u h le_rfl,Term.eval,dom,SWord.realize]
  rfl

theorem inst_ok (ht : t.good) (m : Market G) (h : instanceCheck s t q xs) :
    State.Progress t m s (s.add t (q.instantiate xs)) := by
  simp only [instanceCheck,allows,Bool.and_eq_true,bounded_iff] at h
  have hv : q.v.Within Term.limit := Names.sound h.1
  refine ⟨le_rfl,fun u hu => ⟨u,Agree.refl _ _,hu.add ht ?_⟩⟩
  intro w e
  rw [instantiate,Term.ifThen_ok,all_ok m w hv,body_ok m w hv h.2.1]
  exact fun p => p _ ((hu w e).legal ht h.2.2)

def lex (q : Survey) (xs ys : List Diagram) : List Formula → Snap
  | [] => .prop true
  | f::fs =>
    let x := q.see xs f
    let y := q.see ys f
    .bin .disj (.bin .lt x y) (.bin .conj (.bin .eqR x y) (q.lex xs ys fs))

def watch (q : Survey) (ys : List Diagram) (fs : List Formula) : Watch :=
  ⟨q.k,q.dom,fun xs => .bin .disj (q.atBody xs) (q.lex xs ys fs)⟩

theorem lex_ok (m : Market G) (u : SetEnv G) (h : q.v.Within Term.limit)
    (hx : Bounded xs Term.limit) (hy : Bounded ys Term.limit) (fs : List Formula) :
    ((q.lex xs ys fs).denote m u).2 ↔
      Lex.Weak (q.prices m u) (Blocks.realize u xs) (Blocks.realize u ys) fs := by
  induction fs with
  | nil => simp [lex,Term.denote,Lex.Weak]
  | cons f fs ih =>
    rw [lex,Lex.Weak]
    simp only [Term.denote,Logic.act_disj,Logic.act_conj,Logic.act_lt,Logic.act_eq,ih,
      at_ok m u h hx,at_ok m u h hy,prices]

theorem watch_ok (m : Market G) (u : SetEnv G) (h : q.v.Within Term.limit)
    (hy : Bounded ys Term.limit) {fs : List Formula}
    (he : ∀ zs, Legal (q.dom.set u) q.k zs →
      q.Bad m u zs ∨ Lex.Weak (q.prices m u) zs (Blocks.realize u ys) fs) :
    (q.watch ys fs).Sound m u := by
  intro ds hd hl
  simp only [watch,Term.denote,Logic.act_disj,body_ok m u h hd,lex_ok m u h hd hy]
  exact he _ hl

end Survey
end Fair
