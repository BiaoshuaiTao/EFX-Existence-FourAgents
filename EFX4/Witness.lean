import EFX4.Quantified

namespace Fair
namespace Survey
open Term

def starting (s : State) (t : Theory) (q : Survey) : Option (List Diagram) → Bool
  | none => s.known t q.all.opposite
  | some xs => allows s t q xs && s.known t (q.atBody xs).opposite

def check (s : State) (t : Theory) (q : Survey) (init : Option (List Diagram)) :=
  (s.n+q.k ≤ limit) && Names.within q.a s.n && starting s t q init

def parts (s : State) (q : Survey) := Blocks.tuple 0 s.n q.dom q.k

def choose (s : State) (t : Theory) (q : Survey) (i : Nat) (fs : List Formula) :=
  let ds := parts s q
  ((s.grow q.k).add t (q.atBody ds).opposite).save i (q.watch ds fs)

variable {G : Type} [Fintype G] [DecidableEq G] {s : State} {t : Theory} {m : Market G}
  {q : Survey} {init : Option (List Diagram)} {u : SetEnv G}

theorem start_ok (ht : t.good) (h : State.Here t m s u) (hv : q.v.Within limit)
    (e : starting s t q init) :
    ∃ xs, Legal (q.dom.set u) q.k xs ∧ ¬ q.Bad m u xs := by
  cases init with
  | none =>
    rw [starting] at e
    have g := h.known ht e
    rw [opposite_ok,all_ok m u hv] at g
    push_neg at g
    exact g
  | some ds =>
    simp only [starting,allows,Bool.and_eq_true,bounded_iff] at e
    have g := h.known ht e.2
    rw [opposite_ok,body_ok m u hv e.1.1] at g
    exact ⟨_,h.legal ht e.1.2,g⟩

theorem choose_ok (ht : t.good) (m : Market G) (h : check s t q init) (i : Nat)
    (fs : List Formula) : State.Progress t m s (choose s t q i fs) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,ha⟩,he⟩ := h
  have hv : q.v.Within s.n := Names.sound ha
  have hlim := hv.mono (le_trans (Nat.le_add_right _ _) hl)
  have hd : q.dom.upper ≤ s.n := q.d.upper hv
  have hs : Bounded (parts s q) (s.n + q.k) := Blocks.tuple_bound 0 q.k hd
  have hp := hs.mono hl
  refine ⟨Nat.le_add_right _ q.k,?_⟩
  intro u hu
  have hn := start_ok ht hu.here hlim he
  obtain ⟨xs,hx,hb,hw⟩ := Lex.best hn (q.prices m u) fs
  obtain ⟨z,hz,hrep⟩ := Blocks.tuple_rep 0 s.n q.dom q.k u xs hx hd
  refine ⟨z,hz,?_⟩
  intro w ew
  have e := hz.trans (ew.lower (Nat.le_add_right _ q.k))
  have eg := Values.render_agree hv e
  have ea : Blocks.realize w (parts s q) = xs := by
    rw [←hrep]
    exact List.map_congr_left fun d h => (Diagram.set_agree ew (hs d h)).symm
  have bad : ((q.atBody (parts s q)).opposite.denote m w).2 := by
    rw [opposite_ok,body_ok m w hlim hp,ea,Bad,←eg]
    exact hb
  apply (((hu.grow hz q.k) w ew).add ht bad).save
  apply watch_ok m w hlim hp
  rw [ea,←Diagram.set_agree e hd]
  have hprices : q.prices m w = q.prices m u := by
    funext f yy; rw [prices,prices,←eg]
  rw [hprices]
  simp only [Bad,←eg]
  exact hw

end Survey

namespace State

def compareOK (s : State) (t : Theory) (z : Watch) (xs : List Diagram) :=
  bounded xs Term.limit && s.legal t z.d z.k xs

theorem mem_lookup {α : Type} {bs : List (Nat × α)} {i : Nat} {x : α}
    (h : bs.lookup i = some x) : (i,x) ∈ bs := by
  induction bs with
  | nil => contradiction
  | cons p bs ih =>
    rcases p with ⟨k,y⟩
    rw [List.lookup_cons] at h
    split at h
    next e => cases h; simp [eq_of_beq e]
    next => exact List.mem_cons_of_mem _ (ih h)

theorem compare_ok {G : Type} [Fintype G] [DecidableEq G] {t : Theory} {s : State}
    {i : Nat} {xs : List Diagram} {z : Watch} (ht : t.good) (m : Market G)
    (h : s.memory.lookup i = some z) (a : s.compareOK t z xs) :
    Progress t m s (s.add t (z.report xs)) := by
  simp only [compareOK,Bool.and_eq_true,bounded_iff] at a
  refine ⟨le_rfl,fun u hu => ⟨u,Agree.refl _ _,hu.add ht ?_⟩⟩
  intro w e
  have hw := hu w e
  exact hw.2 _ (mem_lookup h) _ a.1 (hw.legal ht a.2)

end State
end Fair
