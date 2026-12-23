import EFX4.State

namespace Fair

/-! Arbitrary precomputed diagrams may be offered for each free name.
For each use that requires freshness, their index bound is checked. -/
abbrev Aliases := List (Nat × Diagram)

namespace Names

def values (a : Aliases) : Values Diagram :=
  Values.zeroed .bot (fun j => (a.lookup j).getD .bot)
def within (a : Aliases) (n : Nat) := a.all (fun p => p.2.upper ≤ n)

theorem lookup_bound {a : Aliases} {n : Nat} (h : within a n) (j : Nat) :
    ((a.lookup j).getD Diagram.bot).upper ≤ n := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons p a ih =>
    rcases p with ⟨i,d⟩
    simp only [within,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.lookup_cons]
    split
    · exact h.1
    · exact ih h.2

theorem sound {a : Aliases} {n : Nat} (h : within a n) : (values a).Within n :=
  ⟨lookup_bound h,fun _ _ => Nat.zero_le _⟩

end Names

namespace Term
variable {G : Type} [Fintype G] [DecidableEq G]

def snap (v : Values Diagram) (f : Formula) := f.convert (.base v)
def opposite : Snap → Snap
  | .un .neg x => x
  | x => .un .neg x
def ifThen (x y : Snap) := bin .disj x.opposite y
def sizeEq (d : Diagram) (k : Int) : Snap := .bin .eqR (.card d) (.num k)
def nonempty (d : Diagram) : Snap := .bin .lt (.num 0) (.card d)

theorem snap_ok {v : Values Diagram} {n : Nat} (m : Market G) (u : SetEnv G)
    (h : v.Within n) (e : n ≤ limit) (f : Formula) :
    (snap v f).denote m u = f.eval m (v.render u) :=
  convert_ok m u (c:=.base v) ⟨h,fun _ => trivial⟩ e f

theorem snap_stable {v : Values Diagram} {n : Nat} {u w : SetEnv G}
    (m : Market G) (h : v.Within n) (e : n ≤ limit) (g : Agree n u w) (f : Formula) :
    (snap v f).denote m u = (snap v f).denote m w := by
  rw [snap_ok m u h e,snap_ok m w h e,Values.render_agree h g]

@[simp] theorem opposite_ok (m : Market G) (u : SetEnv G) (x : Snap) :
    (x.opposite.denote m u).2 ↔ ¬ (x.denote m u).2 := by
  cases x <;> try rfl
  case un op x => cases op <;> simp [opposite,denote]

@[simp] theorem ifThen_ok (m : Market G) (u : SetEnv G) (x y : Snap) :
    ((ifThen x y).denote m u).2 ↔ ((x.denote m u).2 → (y.denote m u).2) := by
  simp [ifThen,denote]; tauto

@[simp] theorem nonempty_ok (m : Market G) (u : SetEnv G) (d : Diagram) :
    ((nonempty d).denote m u).2 ↔ (d.set u).Nonempty := by
  simp [nonempty,denote,Finset.card_pos]
@[simp] theorem size_zero (m : Market G) (u : SetEnv G) (d : Diagram) :
    ((sizeEq d 0).denote m u).2 ↔ d.set u = ∅ := by simp [sizeEq,denote]
@[simp] theorem size_one (m : Market G) (u : SetEnv G) (d : Diagram) :
    ((sizeEq d 1).denote m u).2 ↔ (d.set u).card = 1 := by simp [sizeEq,denote]

end Term

namespace State

def subset (s : State) (t : Theory) (x d : Diagram) : Bool :=
  let z := x.diff d
  z == .bot || s.known t (Term.sizeEq z 0)

def fits (s : State) (t : Theory) : Diagram → List Diagram → Bool
  | _,[] => true
  | d,x::xs => s.subset t x d && s.fits t (d.diff x) xs

def legal (s : State) (t : Theory) (d : Diagram) (k : Nat) (xs : List Diagram) : Bool :=
  xs.length == k && s.fits t d xs

variable {G : Type} [Fintype G] [DecidableEq G] {s : State} {t : Theory} {m : Market G}
  {u : SetEnv G} {d x : Diagram} {k : Nat} {ds : List Diagram}

theorem Here.subset (h : Here t m s u) (ht : t.good) (g : s.subset t x d) :
    x.set u ⊆ d.set u := by
  simp only [State.subset,Bool.or_eq_true,beq_iff_eq] at g
  rcases g with g|g
  · exact Diagram.subset_of g u
  · have hh := h.known ht g
    simpa [Finset.sdiff_eq_empty_iff_subset] using hh

theorem Here.fits (h : Here t m s u) (ht : t.good) (g : s.fits t d ds) :
    Fits (d.set u) (Blocks.realize u ds) := by
  induction ds generalizing d with
  | nil => trivial
  | cons x ds ih =>
    rw [State.fits,Bool.and_eq_true] at g
    rw [Blocks.realize,List.map_cons,Fits,←Diagram.set_diff]
    exact ⟨h.subset ht g.1,ih g.2⟩

theorem Here.legal (h : Here t m s u) (ht : t.good) (g : s.legal t d k ds) :
    Legal (d.set u) k (Blocks.realize u ds) := by
  simp only [State.legal,Bool.and_eq_true,beq_iff_eq] at g
  exact ⟨by simp [Blocks.realize,g.1],h.fits ht g.2⟩

end State
end Fair
