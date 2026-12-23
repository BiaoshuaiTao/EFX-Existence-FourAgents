import EFX4.Cells

/-! Consequences of equal prices of bundles and their one-good deletions. -/

namespace Fair

open Finset

namespace Row
variable {G : Type} [Fintype G] [DecidableEq G] (v : Row G)

theorem cut_price {s t : Finset G} (he : v.rho s = v.price t) :
    (t \ s).card = 0 ∧ ((s.card = 0 ∧ t.card = 0) ∨ s.card = t.card + 1) := by
  have h := v.price_inj ((v.price_cut s).trans he)
  subst t
  refine ⟨card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr (v.cut_sub s)),?_⟩
  rw [v.cut_card]; omega

theorem sdiff_cut {s t : Finset G} (he : v.cut s = v.cut t) : (s \ t).card ≤ 1 := by
  by_cases h : s.Nonempty
  · have g := v.cut_sub t
    rw [←he,cut,dif_pos h] at g
    have aux : s \ t ⊆ {v.cheapest s h} := by
      intro a ha
      obtain ⟨ha,ht⟩ := mem_sdiff.mp ha
      exact mem_singleton.mpr (by
        by_contra hn
        exact ht (g (mem_erase.mpr ⟨hn,ha⟩)))
    simpa using card_le_card aux
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

theorem cut_cut {s t : Finset G} (he : v.rho s = v.rho t) :
    (s \ t).card ≤ 1 ∧ (t \ s).card ≤ 1 ∧ (s.card = t.card ∨ (s.card ≤ 1 ∧ t.card ≤ 1)) := by
  rw [←price_cut,←price_cut] at he
  have h := v.price_inj he
  refine ⟨v.sdiff_cut h,v.sdiff_cut h.symm,?_⟩
  have hx := congrArg card h
  rw [v.cut_card,v.cut_card] at hx
  omega

end Row

structure Direct where
  i : Nat
  s : Diagram
  ds : Bool
  t : Diagram
  dt : Bool
  deriving Inhabited, Repr

namespace Direct

def consequence (d : Deck) (a : Pool) (k : Direct) : BCode :=
  let L := codes a
  let N := d.card a
  let n := N k.s
  let m := N k.t
  let o := L.num 1
  let z := L.zero
  match k.ds,k.dt with
  | false,false => L.eq (N (k.s.xor k.t)) z
  | true,false => L.all [L.eq (N (k.t.diff k.s)) z,
      L.any [L.all [L.eq n z,L.eq m z],L.eq n (L.add m o)]]
  | false,true => L.all [L.eq (N (k.s.diff k.t)) z,
      L.any [L.all [L.eq m z,L.eq n z],L.eq m (L.add n o)]]
  | true,true => L.all [L.le (N (k.s.diff k.t)) o, L.le (N (k.t.diff k.s)) o,
      L.any [L.eq n m,L.all [L.le n o, L.le m o]]]

def get (d : Deck) (a : Pool) (k : Direct) : BCode :=
  (codes a).impl ((codes a).eq (d.payment a k.i k.s k.ds)
    (d.payment a k.i k.t k.dt)) (consequence d a k)

theorem get_ok {G : Type} [Fintype G] [DecidableEq G] {a : Pool} (ha : a.valid)
    (d : Deck) (m : Market G) (u : SetEnv G) (b : BoolEnv) (k : Direct) :
    RepB a (d.world m u b) (get d a k) True := by
  obtain ⟨i,s,ds,t,dt⟩ := k
  have h := codes_ok ha (d.world m u b)
  have n := Deck.Check.card_ok (d:=d) m u b ha
  have r := Deck.Check.payment_ok (d:=d) m u b ha i
  have o := h.num 1
  have z := h.zero
  cases ds <;> cases dt
  · convert h.impl (h.eq (r s false) (r t false)) (h.eq (n (s.xor t)) z) using 1
    simp only [true_iff,Row.paid,Bool.false_eq_true,if_false,Diagram.set_xor]
    intro he
    simp [(m.v i).price_inj he]
  · convert h.impl (h.eq (r s false) (r t true)) (h.conj (h.eq (n (s.diff t)) z)
      (h.two (h.conj (h.eq (n t) z) (h.eq (n s) z)) (h.eq (n t) (h.add (n s) o)))) using 1
    simp only [true_iff,Row.paid,Bool.false_eq_true,if_false,if_true,Diagram.set_diff]
    intro he; norm_cast
    exact (m.v i).cut_price he.symm
  · convert h.impl (h.eq (r s true) (r t false)) (h.conj (h.eq (n (t.diff s)) z)
      (h.two (h.conj (h.eq (n s) z) (h.eq (n t) z)) (h.eq (n s) (h.add (n t) o)))) using 1
    simp only [true_iff,Row.paid,Bool.false_eq_true,if_false,if_true,Diagram.set_diff]
    intro he; norm_cast
    exact (m.v i).cut_price he
  · have three := h.all (.cons (h.le (n (s.diff t)) o) (.cons (h.le (n (t.diff s)) o)
      (.cons (h.two (h.eq (n s) (n t)) (h.conj (h.le (n s) o) (h.le (n t) o))) .nil)))
    convert h.impl (h.eq (r s true) (r t true)) three using 1
    simp only [true_iff,Row.paid,if_true,Diagram.set_diff,Logic.actual_all_cons,
      Logic.actual_all_nil,and_true]
    intro he; norm_cast
    exact (m.v i).cut_cut he

end Direct
end Fair
