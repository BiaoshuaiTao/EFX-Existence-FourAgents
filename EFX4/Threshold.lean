import EFX4.Selections

namespace Fair

namespace State
open Term

abbrev Tests := List (Nat × Formula)

def over (v : Values Diagram) (x : Diagram) : Tests → Snap
  | [] => .prop false
  | (i,f)::xs => .bin .disj (.bin .lt (f.snap v) (.pay i x false)) (over v x xs)
def nonnegTest (v : Values Diagram) (x : Nat × Formula) : Snap :=
  .bin .le (.num 0) (x.2.snap v)
def testsFacts (v : Values Diagram) (tests : Tests) (x : Diagram) : List Snap :=
  over v x tests :: tests.map (fun p => .bin .le (.pay p.1 x true) (p.2.snap v))

def checkMin (s : State) (t : Theory) (a : Aliases) (d : Diagram) (tests : Tests) :=
  (s.n ≤ limit) && (d.upper ≤ s.n) && Names.within a s.n &&
  s.known t (over (Names.values a) d tests) &&
  tests.all (fun p => s.known t (nonnegTest (Names.values a) p))

def below (i : Nat) (x : Diagram) (k : Snap) : Snap := .bin .lt (.pay i x false) k

def maxFacts (i : Nat) (d b : Diagram) (k : Snap) (x : Diagram) : List Snap :=
  [below i x k,sizeEq (b.diff x) 0,
   .bin .disj (sizeEq (d.diff x) 0)
     (.bin .le (.pay i (d.diff x) true) (.bin .sub (.pay i d false) k))]

def checkMax (s : State) (t : Theory) (a : Aliases) (i : Nat) (d b : Diagram) (k : Formula) :=
  (s.n ≤ limit) && (d.upper ≤ s.n) && (b.upper ≤ s.n) && Names.within a s.n &&
  s.subset t b d && s.known t (below i b (k.snap (Names.values a)))

variable {G : Type} [Fintype G] [DecidableEq G]
  {s : State} {t : Theory} {a : Aliases} {d b : Diagram}

theorem over_ok (m : Market G) (u : SetEnv G) (v : Values Diagram) (x : Diagram) (tests : Tests) :
    ((over v x tests).denote m u).2 ↔
    ∃ p ∈ tests, ((p.2.snap v).denote m u).1 < (m.v p.1).price (x.set u) := by
  induction tests with
  | nil => simp [over,denote]
  | cons p xs ih =>
    rcases p with ⟨i,f⟩
    rw [over,denote,Logic.act_disj]
    simp only [ih,denote,Logic.act_lt,Logic.act_val,Row.paid,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem min_ok (ht : t.good) (m : Market G) {tests : Tests} (h : checkMin s t a d tests) :
    Progress t m s (s.select t d (testsFacts (Names.values a) tests)) := by
  simp only [checkMin,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn,hd⟩,ha⟩,ho⟩,hl⟩ := h
  let v := Names.values a
  have hv := Names.sound ha
  apply select_ok ht m hd
  intro u h
  have high := (over_ok _ _ _ _ _).mp (h.known ht ho)
  let k := fun p : Nat × Formula => ((p.2.snap v).denote m u).1
  have kp : ∀ p ∈ tests, 0 ≤ k p := by
    intro p hp
    have g := h.known ht (hl p hp)
    simpa [nonnegTest,denote] using g
  obtain ⟨X,hX,he,hs⟩ := Crossing.minimal tests (fun p => m.v p.1) k (d.set u) high kp
  refine ⟨X,hX,?_⟩
  intro w e hx
  rw [testsFacts,List.forall_mem_cons,over_ok]
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp,hk⟩ := he
    exact ⟨p,hp,by rw [hx,←snap_stable m hv hn e]; exact hk⟩
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    simp only [denote,Logic.act_le,Logic.act_val,hx,←snap_stable m hv hn e]
    exact hs p hp

theorem max_ok (ht : t.good) (m : Market G) {i : Nat} {k : Formula}
    (h : checkMax s t a i d b k) :
    Progress t m s (s.select t d (maxFacts i d b (k.snap (Names.values a)))) := by
  simp only [checkMax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hd⟩,hb⟩,ha⟩,hs⟩,hl⟩ := h
  have hv := Names.sound ha
  apply select_ok ht m hd
  intro u h
  have hp := h.known ht hl
  simp only [below,denote,Logic.act_lt,Logic.act_val] at hp
  obtain ⟨X,hX,he,hg,hr⟩ := Crossing.maximal (m.v i) _ (h.subset ht hs) hp
  refine ⟨X,hX,?_⟩
  intro w e hx
  have hh := Finset.sdiff_eq_empty_iff_subset.mpr hg
  simp only [maxFacts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,below,size_zero,denote,Logic.act_lt,Logic.act_val,Logic.act_disj,Logic.act_le,
    Logic.act_sub,Diagram.set_diff,hx,←Diagram.set_agree e hd,←Diagram.set_agree e hb,
    ←snap_stable m hv hn e]
  exact ⟨he,hh,hr⟩

end State
end Fair
