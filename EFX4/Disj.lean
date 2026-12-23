import EFX4.Primitive

namespace Fair

theorem holds_cons (b : BoolEnv) (l : Lit) (c : Clause) :
    Holds b (l::c) ↔ Says b l ∨ Holds b c := by
  simp [Holds,or_and_right,exists_or]

@[simp] theorem holds_one (b : BoolEnv) (l : Lit) : Holds b [l] ↔ Says b l := by
  simp [Holds]

def tidy (c : Clause) : Clause :=
  ((c.filter (· != -1)).mergeSort (fun a b => a ≤ b)).dedup

theorem tidy_mem (c : Clause) (l : Lit) :
    l ∈ tidy c ↔ l ∈ c ∧ l ≠ -1 := by
  simp [tidy]

theorem tidy_ok {b : BoolEnv} (h : b 1) (c : Clause) : Holds b (tidy c) ↔ Holds b c := by
  constructor
  · rintro ⟨l,hl,hp⟩
    exact ⟨l,((tidy_mem _ _).mp hl).1,hp⟩
  · rintro ⟨l,hl,hp⟩
    refine ⟨l,(tidy_mem _ _).mpr ⟨hl,?_⟩,hp⟩
    rintro rfl
    exact (says_flip (by decide : (1 : Lit) ≠ 0)).mp hp h

def autoTrue (c : Clause) : Bool :=
  c.contains 1 || c.any (fun l => l != 0 && c.contains (-l))

theorem auto_ok {b : BoolEnv} (h : b 1) {c : Clause} (hc : autoTrue c) : Holds b c := by
  simp [autoTrue] at hc
  rcases hc with h1|⟨l,hl,hz,hr⟩
  · exact ⟨1,h1,h⟩
  · by_cases hp : Says b l
    · exact ⟨l,hl,hp⟩
    · exact ⟨-l,hr,(says_flip hz).mpr hp⟩

namespace Pool

def anyLit (a : Pool) (c : Clause) : Option Lit :=
  if autoTrue c then some 1 else
  match tidy c with
  | [] => some (-1)
  | [l] => if l == 0 then none else some l
  | u => (a.query (.any u)).map Int.ofNat

theorem anyLit_ok {a : Pool} (ha : a.valid) (e : World) {c : Clause} {l : Lit}
    (h : a.anyLit c = some l) :
    Represents a e l (Holds (a.world e).b c) := by
  unfold anyLit at h
  split at h
  next hc =>
    cases h
    exact (rep_one ha e).congr (iff_true_intro (auto_ok (a.yes ha e) hc)).symm
  next =>
    rw [← tidy_ok (a.yes ha e) c]
    split at h
    next h0 =>
      cases h
      rw [h0]
      exact (rep_neg_one ha e).congr (iff_false_intro holds_empty).symm
    next k h1 =>
      rw [h1,holds_one]
      split at h
      next => contradiction
      next hn => cases h; exact ⟨by simpa using hn,Iff.rfl⟩
    next =>
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hn,hk⟩ := query_ok hi
      change Represents a e (i : Int) _
      refine ⟨by exact_mod_cast hn, ?_⟩
      rw [says_nat,run_at hk]; rfl

def either (a : Pool) (j k : Lit) : Option Lit := a.anyLit [j,k]

theorem either_ok {a : Pool} (ha : a.valid) (e : World) {j k l : Lit} {p q : Prop}
    (hp : Represents a e j p) (hq : Represents a e k q) (h : a.either j k = some l) :
    Represents a e l (p ∨ q) :=
  (anyLit_ok ha e (c:=[j,k]) h).congr (by rw [holds_cons,holds_one,hp.2,hq.2])

def both (a : Pool) (j k : Lit) : Option Lit :=
  (a.either (-j) (-k)).map Neg.neg

theorem both_ok {a : Pool} (ha : a.valid) (e : World) {j k l : Lit} {p q : Prop}
    (hp : Represents a e j p) (hq : Represents a e k q) (h : a.both j k = some l) :
    Represents a e l (p ∧ q) := by
  unfold both at h
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (either_ok ha e hp.flip hq.flip hi).flip.congr (by tauto)

end Pool
end Fair
