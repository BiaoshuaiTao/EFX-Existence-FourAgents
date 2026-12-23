import EFX4.Prices
import Mathlib.Data.Real.Cardinality

/-! Perturb each row independently. Avoiding all integer relations is
stronger than distinct subset prices. Neither condition is an assumption
of the final allocation theorem. -/
namespace Fair
open Finset

namespace Perturb

open Cardinal in
theorem avoid {ι : Type} [Countable ι] {a b : ℝ} (h : a < b) (f : ι → ℝ) :
    ∃ x, a < x ∧ x < b ∧ ∀ i, x ≠ f i := by
  by_contra bad
  have sub : Set.Ioo a b ⊆ Set.range f := by
    intro x hx
    by_contra hn
    exact bad ⟨x,hx.1,hx.2,fun i hi => hn ⟨i,hi.symm⟩⟩
  have hc := mk_le_aleph0_iff.mpr (Set.Countable.mono sub (Set.countable_range f))
  rw [mk_Ioo_real h] at hc
  exact (not_le.mpr aleph0_lt_continuum) hc

theorem isolate {x b : ℝ} {i : ℤ} (h : (i:ℝ) * x + b = 0)
    (he : x ≠ -b/(i:ℝ)) : i = 0 := by
  by_contra hn
  apply he
  apply (eq_div_iff (by exact_mod_cast hn : (i:ℝ) ≠ 0)).mpr
  linarith

variable {G : Type} [Fintype G] [DecidableEq G]

theorem independent_on (a b : G → ℝ) (h : ∀ g, a g < b g) (s : Finset G) :
    ∃ w : G → ℝ, (∀ g ∈ s, a g < w g ∧ w g < b g) ∧
      ∀ c : G → ℤ, (∑ g ∈ s, (c g : ℝ) * w g) = 0 → ∀ g ∈ s, c g = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,by simp,by simp⟩
  | @insert g s hg ih =>
    obtain ⟨w,hw,hi⟩ := ih
    obtain ⟨x,hx,hy,he⟩ := avoid (h g)
      (fun c : G → ℤ => -(∑ j ∈ s, (c j : ℝ) * w j) / (c g : ℝ))
    let v := Function.update w g x
    have hv (j : G) (hj : j ∈ s) : v j = w j :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨v,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp [v,hx,hy]
      · rw [hv j hj]; exact hw j hj
    · intro c hc
      have eq : (∑ j ∈ s, (c j : ℝ) * v j) = ∑ j ∈ s, (c j : ℝ) * w j :=
        sum_congr rfl (fun j hj => by rw [hv j hj])
      rw [sum_insert hg,eq,show v g = x from Function.update_self _ _ _] at hc
      have h0 := isolate hc (he c)
      rw [h0,Int.cast_zero,zero_mul,zero_add] at hc
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact h0
      · exact hi c hc j hj

theorem in_box (a b : G → ℝ) (h : ∀ g, a g < b g) :
    ∃ w : G → ℝ, (∀ g, a g < w g ∧ w g < b g) ∧ Independent w := by
  obtain ⟨w,hw,hi⟩ := independent_on a b h univ
  exact ⟨w,fun g => hw g (mem_univ _),fun c hc g => hi c hc g (mem_univ _)⟩

omit [DecidableEq G] in
theorem gap (p : Finset G → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X Y, p X < p Y → p X + δ < p Y := by
  classical
  let B := (univ : Finset (Finset G × Finset G)).filter (fun q => p q.1 < p q.2)
  have hm {X Y : Finset G} (h : p X < p Y) : (X,Y) ∈ B := mem_filter.mpr ⟨mem_univ _,h⟩
  by_cases h : B.Nonempty
  · obtain ⟨a,ha,minimal⟩ := B.exists_min_image (fun q => p q.2 - p q.1) h
    have hp := (mem_filter.mp ha).2
    refine ⟨(p a.2 - p a.1)/2,by linarith,?_⟩
    intro X Y hxy
    have he : p a.2 - p a.1 ≤ p Y - p X := minimal _ (hm hxy)
    linarith
  · exact ⟨1,one_pos,fun X Y hxy => False.elim (h ⟨_,hm hxy⟩)⟩

/-- The original row need not be positive or free of ties. All strict
comparisons between whole bundles are preserved. -/
theorem row (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∃ r : Row G, ∀ X Y : Finset G, (∑ g ∈ X, v g) < ∑ g ∈ Y, v g →
      r.price X < r.price Y := by
  obtain ⟨δ,hδ,hgap⟩ := gap (fun X : Finset G => ∑ g ∈ X, v g)
  let c : ℝ := Fintype.card G
  have hc : 0 < c+1 := by unfold c; positivity
  let ε := δ / (c+1)
  have he : 0 < ε := div_pos hδ hc
  have hk : (c+1)*ε = δ := mul_div_cancel₀ δ hc.ne'
  obtain ⟨w,hw,hi⟩ := in_box v (fun g => v g + ε) (fun _ => lt_add_of_pos_right _ he)
  let r : Row G := ⟨w,fun g => (hv g).trans_lt (hw g).1,hi⟩
  refine ⟨r,?_⟩
  intro X Y h
  have hcard : (X.card : ℝ) ≤ c := by unfold c; exact_mod_cast card_le_univ X
  have he' : (X.card : ℝ)*ε ≤ δ := by
    rw [←hk]
    exact mul_le_mul_of_nonneg_right (le_trans hcard (by linarith)) he.le
  have hu : r.price X ≤ ∑ g ∈ X, (v g + ε) :=
    sum_le_sum (fun g _ => (hw g).2.le)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  have hl : (∑ g ∈ Y, v g) ≤ r.price Y := sum_le_sum (fun g _ => (hw g).1.le)
  exact lt_of_le_of_lt (hu.trans (add_le_add_left he' _)) ((hgap _ _ h).trans_le hl)

end Perturb
end Fair
