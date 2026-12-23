import EFX4.Disj

namespace Fair
/-! Check only the defining clauses cited by a derivation. Invalid requests
yield a tautology, which provides no information. -/
inductive Start
  | unit (l : Lit)
  | expand (i : Nat)
  | inject (i : Nat) (l : Lit)
  | branch (i : Nat) (pos rev : Bool)
  | linear (q : ProofSum)
  deriving Inhabited

def TrueList (b : BoolEnv) (t : Clause) : Prop := ∀ l ∈ t, Says b l

theorem holds_guard {b : BoolEnv} {l : Lit} {c : Clause} (hn : l ≠ 0)
    (h : Says b l → Holds b c) : Holds b (-l :: c) := by
  rw [holds_cons,says_flip hn]; exact or_iff_not_imp_left.mpr (by simpa)

namespace Pool

def branch (a : Pool) (i : Nat) (l : Lit) (w : VQ) (rev : Bool) : Clause :=
  let z := if rev then a.le w (.base i) else a.le (.base i) w
  match z with
  | some t => [-l,t]
  | none => taut

theorem branch_ok {a : Pool} (ha : a.valid) (e : World) {i : Nat} {l : Lit} {w : VQ}
    (rev : Bool) (hn : l ≠ 0) (he : Says (a.world e).b l →
      (a.world e).x i = w.eval (a.world e).x) :
    Holds (a.world e).b (a.branch i l w rev) := by
  unfold branch
  dsimp only
  split
  next t h =>
    apply holds_guard hn
    intro h0
    rw [holds_one]
    split at h
    · exact (le_ok ha e h).2.mpr (by rw [VQ.eval_base,he h0])
    · exact (le_ok ha e h).2.mpr (by rw [VQ.eval_base,he h0])
  next => exact holds_taut _

def initial (a : Pool) (roots : Clause) : Start → Clause
  | .unit l => if l == 1 || roots.contains l then [l] else taut
  | .expand i =>
    match a.read i with
    | .any c => if i == 0 then taut else -(i:Int) :: c
    | _ => taut
  | .inject i l =>
    match a.read i with
    | .any c => if l != 0 && c.contains l then [-l,(i:Int)] else taut
    | _ => taut
  | .branch i pos rev =>
    match a.read i with
    | .cond l p q => if pos then a.branch i l p rev else a.branch i (-l) q rev
    | _ => taut
  | .linear q => if certifies a.vectors q then clausify q else taut

theorem initial_ok {a : Pool} (ha : a.valid) (e : World) {roots : Clause}
    (hr : TrueList (a.world e).b roots) (s : Start) :
    Holds (a.world e).b (a.initial roots s) := by
  cases s with
  | unit l =>
    simp only [initial]
    split
    next h =>
      rw [holds_one]
      simp at h
      rcases h with rfl|h
      · exact (rep_one ha e).2.mpr trivial
      · exact hr l h
    next => exact holds_taut _
  | expand i =>
    simp only [initial]
    split
    next c h =>
      split
      · exact holds_taut _
      next h0 =>
        have hn : i ≠ 0 := by simpa using h0
        apply holds_guard (by exact_mod_cast hn)
        rw [says_nat,run_at h]
        exact fun z => z
    next => exact holds_taut _
  | inject i l =>
    simp only [initial]
    split
    next c h =>
      split
      next hh =>
        simp at hh
        apply holds_guard hh.1
        rw [holds_one,says_nat,run_at h]
        exact fun z => (show Holds _ c from ⟨l,hh.2,z⟩)
      next => exact holds_taut _
    next => exact holds_taut _
  | branch i pos rev =>
    simp only [initial]
    split
    next l p q h =>
      have t := read_valid a i
      rw [h] at t
      simp [Cell.valid,litOK] at t
      have hn : l ≠ 0 := t.1.1.1
      split
      · apply branch_ok ha e rev hn
        intro h0
        change (a.run e i).1 = _
        rw [run_at h,Cell.interp,if_pos h0]
      · apply branch_ok ha e rev (neg_ne_zero.mpr hn)
        intro h0
        change (a.run e i).1 = _
        rw [run_at h,Cell.interp,if_neg ((says_flip hn).mp h0)]
    next => exact holds_taut _
  | linear q =>
    simp only [initial]
    split
    · exact certifies_ok (one ha e) (meaning a e) (by assumption)
    · exact holds_taut _

end Pool

structure Refutation where
  first : List Start
  rest : List Chain
  last : Nat
  deriving Inhabited

def contradicts (a : Pool) (roots : Clause) (r : Refutation) : Bool :=
  let start := r.first.map (fun s => removeLit (a.initial roots s) (-1))
  refute start.toArray r.rest r.last

theorem contradicts_ok {a : Pool} (ha : a.valid) (e : World) {roots : Clause}
    (hr : TrueList (a.world e).b roots) {r : Refutation} (h : contradicts a roots r) : False := by
  refine refute_ok (b:=(a.world e).b) ?_ h
  intro c hc
  simp at hc
  obtain ⟨s,_,rfl⟩ := hc
  obtain ⟨l,hl,hp⟩ := Pool.initial_ok ha e hr s
  refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,hp⟩
  simp only [bne_iff_ne]
  rintro rfl
  exact (rep_neg_one ha e).2.mp hp

theorem refuted {a : Pool} (ha : a.valid) (e : World) {roots : Clause}
    (hr : TrueList (a.world e).b roots) {p : Prop} {l : Lit}
    (hp : Represents a e l p) {r : Refutation} (h : contradicts a (-l::roots) r) : p := by
  by_contra hn
  refine contradicts_ok ha e ?_ h
  intro k hk
  rcases List.mem_cons.mp hk with h0|h0
  · subst k; exact hp.flip.2.mpr hn
  · exact hr k h0

end Fair
