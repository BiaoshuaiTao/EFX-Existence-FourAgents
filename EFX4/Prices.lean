import EFX4.Logic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! The concrete model of one additive row. Independence is within a row,
over the integers. The allocation theorem below will remove both assumptions. -/

set_option linter.unusedSectionVars false
namespace Fair

open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

def Independent (w : G → ℝ) : Prop :=
  ∀ c : G → ℤ, (∑ g, (c g : ℝ) * w g) = 0 → ∀ g, c g = 0

structure Row (G : Type) [Fintype G] where
  w : G → ℝ
  pos : ∀ g, 0 < w g
  indep : Independent w

abbrev SetEnv (G : Type) := Nat → Finset G

namespace Row
variable (v : Row G)
noncomputable section

def price (s : Finset G) := ∑ g ∈ s, v.w g
def cheapest (s : Finset G) (h : s.Nonempty) : G :=
  Classical.choose (s.exists_min_image v.w h)

def low (s : Finset G) : ℝ :=
  if h : s.Nonempty then v.w (v.cheapest s h) else 0

def cut (s : Finset G) : Finset G :=
  if h : s.Nonempty then s.erase (v.cheapest s h) else ∅

def rho (s : Finset G) := v.price s - v.low s
def paid (s : Finset G) (d : Bool) := if d then v.rho s else v.price s

theorem cheapest_mem {s : Finset G} (h : s.Nonempty) : v.cheapest s h ∈ s :=
  (Classical.choose_spec (s.exists_min_image v.w h)).1

theorem cheapest_le {s : Finset G} (h : s.Nonempty) {g : G} (hg : g ∈ s) :
    v.w (v.cheapest s h) ≤ v.w g :=
  (Classical.choose_spec (s.exists_min_image v.w h)).2 g hg

@[simp] theorem price_empty : v.price ∅ = 0 := by simp [price]
@[simp] theorem low_empty : v.low ∅ = 0 := by simp [low]
@[simp] theorem cut_empty : v.cut ∅ = ∅ := by simp [cut]
@[simp] theorem rho_empty : v.rho ∅ = 0 := by simp [rho]

theorem low_of_mem {s : Finset G} {g : G} (hg : g ∈ s) : v.low s ≤ v.w g := by
  have h : s.Nonempty := ⟨g,hg⟩
  rw [low,dif_pos h]
  exact v.cheapest_le h hg

theorem low_pos {s : Finset G} (h : s.Nonempty) : 0 < v.low s := by
  rw [low,dif_pos h]
  exact v.pos _

theorem low_card {s : Finset G} (_h : s.Nonempty) :
    (s.card:ℝ) * v.low s ≤ v.price s := by
  have t := sum_le_sum (s:=s) (f:=fun _ => v.low s) (g:=v.w) (fun _ h => v.low_of_mem h)
  simpa [nsmul_eq_mul] using t

theorem low_le_price (s : Finset G) : v.low s ≤ v.price s := by
  by_cases h : s.Nonempty
  · have c : (1:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr h)
    simpa using le_trans (mul_le_mul_of_nonneg_right c (v.low_pos h).le) (v.low_card h)
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

theorem price_single (s : Finset G) (hs : s.card = 1) : v.price s = v.low s := by
  obtain ⟨g,rfl⟩ := card_eq_one.mp hs
  have h := singleton_nonempty g
  rw [low,dif_pos h]
  have hc := mem_singleton.mp (v.cheapest_mem h)
  simp [price,hc]

theorem price_mono {s t : Finset G} (h : s ⊆ t) : v.price s ≤ v.price t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (v.pos i).le)

theorem union_price {s t : Finset G} (hd : Disjoint s t) :
    v.price (s ∪ t) = v.price s + v.price t := sum_union hd

theorem price_erase {s : Finset G} {g : G} (hg : g ∈ s) :
    v.price (s.erase g) = v.price s - v.w g :=
  eq_sub_of_add_eq (sum_erase_add s v.w hg)

theorem price_cut (s : Finset G) : v.price (v.cut s) = v.rho s := by
  by_cases h : s.Nonempty
  · rw [cut,dif_pos h,price_erase _ (v.cheapest_mem h),rho,low,dif_pos h]
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

theorem cut_sub (s : Finset G) : v.cut s ⊆ s := by
  unfold cut; split
  · apply erase_subset
  · exact empty_subset _

theorem cut_card (s : Finset G) : (v.cut s).card = s.card - 1 := by
  by_cases h : s.Nonempty
  · rw [cut,dif_pos h,card_erase_of_mem (v.cheapest_mem h)]
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

theorem erase_le {s : Finset G} {g : G} (hg : g ∈ s) :
    v.price (s.erase g) ≤ v.rho s := by
  rw [price_erase _ hg,rho]; exact sub_le_sub_left (v.low_of_mem hg) _

theorem deletion {s : Finset G} {t : ℝ} :
    v.rho s ≤ t ↔ (0 ≤ t ∧ ∀ g ∈ s, v.price (s.erase g) ≤ t) := by
  constructor
  · intro h
    exact ⟨le_trans (sub_nonneg.mpr (v.low_le_price s)) h,fun _ hg => le_trans (v.erase_le hg) h⟩
  · intro h
    by_cases hs : s.Nonempty
    · rw [← price_cut,cut,dif_pos hs]; exact h.2 _ (v.cheapest_mem hs)
    · rw [not_nonempty_iff_eq_empty.mp hs]; simpa using h.1

theorem low_union (s t : Finset G) :
    v.low (s ∪ t) = Logic.actual.smallest (v.low s) (v.low t) := by
  by_cases h : s.Nonempty
  · by_cases k : t.Nonempty
    · have hn : (s ∪ t).Nonempty := h.mono subset_union_left
      have hl : v.low (s ∪ t) ≤ v.low s := by
        conv => rhs; rw [low, dif_pos h]
        exact v.low_of_mem (mem_union.mpr (.inl (v.cheapest_mem h)))
      have hr : v.low (s ∪ t) ≤ v.low t := by
        conv => rhs; rw [low, dif_pos k]
        exact v.low_of_mem (mem_union.mpr (.inr (v.cheapest_mem k)))
      have hh : min (v.low s) (v.low t) ≤ v.low (s ∪ t) := by
        conv => rhs; rw [low,dif_pos hn]
        rcases mem_union.mp (v.cheapest_mem hn) with a|b
        · exact le_trans (min_le_left _ _) (v.low_of_mem a)
        · exact le_trans (min_le_right _ _) (v.low_of_mem b)
      rw [le_antisymm (le_min hl hr) hh]
      simp only [Logic.smallest,Logic.actual_eq,Logic.actual_zero]
      simp [Logic.actual,(v.low_pos h).ne',(v.low_pos k).ne',min_def]
    · rw [not_nonempty_iff_eq_empty.mp k]
      simp only [union_empty,low_empty,Logic.smallest,Logic.actual_eq,Logic.actual_zero]
      simp [Logic.actual,(v.low_pos h).ne']
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [empty_union,low_empty,Logic.smallest,Logic.actual_eq,Logic.actual_zero]
    simp [Logic.actual]

theorem price_inj {s t : Finset G} (h : v.price s = v.price t) : s = t := by
  let c : G → ℤ := fun g => (if g ∈ s then 1 else 0) - (if g ∈ t then 1 else 0)
  have h0 : (∑ g, (c g : ℝ) * v.w g) = 0 := by
    simp only [c,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,ite_mul,
      one_mul,zero_mul,sum_sub_distrib,sum_ite_mem,univ_inter]
    exact sub_eq_zero.mpr h
  have hc := v.indep c h0
  ext g
  have e := hc g
  by_cases hs : g ∈ s <;> by_cases ht : g ∈ t <;> simp [c,hs,ht] at e ⊢

theorem price_strict {s t : Finset G} (h : s ⊂ t) : v.price s < v.price t :=
  lt_of_le_of_ne (v.price_mono h.1) (fun he => h.2 (v.price_inj he ▸ Subset.rfl))

theorem goods_inj {g h : G} (he : v.w g = v.w h) : g = h := by
  have e : v.price {g} = v.price {h} := by simp [price,he]
  simpa using v.price_inj e

theorem strict_low {s : Finset G} {n : Nat} (h : 2 ≤ n) (hh : n ≤ s.card) :
    (n:ℝ) * v.low s < v.price s := by
  have hs : s.Nonempty := card_pos.mp (by omega)
  have ht : ∃ g ∈ s, v.low s < v.w g := by
    by_contra hn
    have he : ∀ g ∈ s, v.low s = v.w g := by
      intro g hg
      exact le_antisymm (v.low_of_mem hg) (le_of_not_gt (fun h => hn ⟨g,hg,h⟩))
    have hle : s.card ≤ 1 := card_le_one.mpr (fun a ha b hb => v.goods_inj ((he a ha).symm.trans (he b hb)))
    omega
  have hx := sum_lt_sum (f:=fun _ => v.low s) (g:=v.w) (s:=s) (fun _ h0 => v.low_of_mem h0) ht
  rw [sum_const,nsmul_eq_mul] at hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (v.low_pos hs).le) hx

end
end Row
end Fair
