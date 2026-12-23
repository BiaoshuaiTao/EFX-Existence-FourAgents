import EFX4.Close

namespace Fair
open Finset

/-! Choice principles on a finite domain. -/
namespace Crossing
variable {G : Type} [Fintype G] [DecidableEq G]

theorem minimal {α : Type} (xs : List α) (v : α → Row G) (k : α → ℝ)
    (D : Finset G) (h : ∃ i ∈ xs, k i < (v i).price D) (hk : ∀ i ∈ xs, 0 ≤ k i) :
    ∃ X ⊆ D, (∃ i ∈ xs, k i < (v i).price X) ∧ ∀ i ∈ xs, (v i).rho X ≤ k i := by
  classical
  let B := D.powerset.filter fun X => ∃ i ∈ xs, k i < (v i).price X
  have ne : B.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨X,hX,hm⟩ := B.exists_min_image Finset.card ne
  obtain ⟨hs,he⟩ := mem_filter.mp hX
  have hsub := mem_powerset.mp hs
  refine ⟨X,hsub,he,?_⟩
  intro i hi
  apply (Row.deletion _).mpr
  refine ⟨hk _ hi,?_⟩
  intro g hg
  apply le_of_not_gt
  intro hp
  have hb : X.erase g ∈ B := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) hsub),i,hi,hp⟩
  exact (not_le.mpr (card_erase_lt_of_mem hg)) (hm _ hb)

theorem maximal (v : Row G) (k : ℝ) {A D : Finset G} (ha : A ⊆ D) (hl : v.price A < k) :
    ∃ X ⊆ D, v.price X < k ∧ A ⊆ X ∧ (D \ X = ∅ ∨ v.rho (D \ X) ≤ v.price D - k) := by
  classical
  let B := D.powerset.filter fun X => A ⊆ X ∧ v.price X < k
  have ne : B.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.refl _,hl⟩⟩
  obtain ⟨X,hX,hm⟩ := B.exists_max_image Finset.card ne
  obtain ⟨hs,hi,hp⟩ := mem_filter.mp hX
  have hsub := mem_powerset.mp hs
  refine ⟨X,hsub,hp,hi,?_⟩
  by_cases h : (D \ X).Nonempty
  · right
    let g := v.cheapest (D \ X) h
    have hg : g ∈ D \ X := v.cheapest_mem h
    obtain ⟨hd,hg'⟩ := mem_sdiff.mp hg
    have high : k ≤ v.price (insert g X) := by
      apply le_of_not_gt
      intro he
      have hb : insert g X ∈ B :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd hsub),Subset.trans hi (subset_insert _ _),he⟩
      have hi' := hm _ hb
      rw [card_insert_of_not_mem hg'] at hi'
      omega
    have hsum : v.price (D \ X) = v.price D - v.price X := by
      apply eq_sub_of_add_eq
      rw [←v.union_price disjoint_sdiff_self_left,sdiff_union_of_subset hsub]
    have hin : v.price (insert g X) = v.w g + v.price X := sum_insert hg'
    rw [Row.rho,hsum,Row.low,dif_pos h]
    change _ - v.w g ≤ _
    rw [hin] at high
    linarith
  · exact .inl (not_nonempty_iff_eq_empty.mp h)
end Crossing

namespace State
variable {G : Type} [Fintype G] [DecidableEq G] {s : State} {t : Theory} {d : Diagram}

def select (s : State) (t : Theory) (d : Diagram) (fs : Diagram → List Snap) :=
  (s.grow 1).more t (fs (Space.clip d s.n))

theorem select_ok (ht : t.good) (m : Market G) (hd : d.upper ≤ s.n)
    {fs : Diagram → List Snap}
    (h : ∀ u, Here t m s u → ∃ x ⊆ d.set u, ∀ w, Agree s.n u w →
      (Space.clip d s.n).set w = x → ∀ f ∈ fs (Space.clip d s.n), (f.denote m w).2) :
    Progress t m s (s.select t d fs) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro u hu
  obtain ⟨x,hx,he⟩ := h u hu.here
  let z := Function.update u s.n x
  have hz : Agree s.n u z := Agree.replace _ _ _
  refine ⟨z,hz,?_⟩
  intro w hw
  have e : Agree s.n u w := hz.trans (hw.lower (Nat.le_succ _))
  have eq : (Space.clip d s.n).set w = x :=
    (Diagram.set_agree hw (Space.clip_bound hd)).symm.trans (Space.clip_realize hd hx)
  exact ((hu.grow hz 1) w hw).more ht (he w e eq)

def pickFacts (d : Diagram) (i : Nat) (x : Diagram) : List Snap :=
  [Term.sizeEq x 1,.bin .eqR (.pay i (d.diff x) false) (.pay i d true)]

theorem pick_ok (ht : t.good) (m : Market G) (i : Nat)
    (hd : d.upper ≤ s.n) (p : s.known t (Term.nonempty d)) :
    Progress t m s (s.select t d (pickFacts d i)) := by
  apply select_ok ht m hd
  intro u h
  have hn := (Term.nonempty_ok _ _ _).mp (h.known ht p)
  let g := (m.v i).cheapest (d.set u) hn
  have hg : g ∈ d.set u := (m.v i).cheapest_mem hn
  refine ⟨{g},singleton_subset_iff.mpr hg,?_⟩
  intro w e he
  simp only [pickFacts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,Term.size_one,he,card_singleton,true_and,Term.denote,Logic.act_eq,Logic.act_val,
    Diagram.set_diff,←Diagram.set_agree e hd]
  rw [sdiff_singleton_eq_erase]
  change (m.v i).price _ = (m.v i).rho _
  rw [←Row.price_cut,Row.cut,dif_pos hn]

end State
end Fair
