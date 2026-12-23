import EFX4.Direct

set_option linter.unusedSectionVars false
namespace Fair

/-! A price relation induces a count relation on every part of the supply. -/
namespace Row
open Finset

variable {G : Type} [Fintype G] [DecidableEq G]

def Mass (v : Row G) (T : Finset G) (x y : ℝ) : Prop :=
  ∃ c : G → ℤ, (∑ g, (c g : ℝ) * v.w g) = x ∧ (∑ g ∈ T, (c g : ℝ)) = y

namespace Mass
variable {v : Row G} {T : Finset G} {x y u w : ℝ}

theorem zero : v.Mass T 0 0 := ⟨fun _ => 0, by simp⟩

theorem null (h : v.Mass T x y) (he : x = 0) : y = 0 := by
  obtain ⟨c,hc,h⟩ := h
  have hn := v.indep c (hc.trans he)
  rw [←h]; simp [hn]

theorem plus (a : v.Mass T x y) (b : v.Mass T u w) : v.Mass T (x+u) (y+w) := by
  obtain ⟨c,hc,h⟩ := a
  obtain ⟨d,hd,g⟩ := b
  refine ⟨fun i => c i + d i,?_⟩
  simp only [Int.cast_add,add_mul,sum_add_distrib,hc,h,hd,g,and_self]

theorem times (k : ℤ) (a : v.Mass T x y) : v.Mass T (k*x) (k*y) := by
  obtain ⟨c,hc,h⟩ := a
  refine ⟨fun i => k * c i,?_⟩
  simp only [Int.cast_mul,mul_assoc,←mul_sum,hc,h,and_self]

theorem bundle (v : Row G) (T S : Finset G) : v.Mass T (v.price S) (T ∩ S).card := by
  refine ⟨fun i => if i ∈ S then 1 else 0,?_⟩
  simp only [Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,sum_ite_mem,
    univ_inter,Row.price]
  refine ⟨trivial,?_⟩
  simp [nsmul_eq_mul]

theorem sub (v : Row G) {T S : Finset G} (h : T ⊆ S) : v.Mass T (v.price S) T.card := by
  simpa [inter_eq_left.mpr h] using bundle v T S

theorem outside (v : Row G) {T S : Finset G} (h : Disjoint T S) :
    v.Mass T (v.price S) 0 := by
  simpa [disjoint_iff_inter_eq_empty.mp h] using bundle v T S

theorem low_outside (v : Row G) {T S : Finset G} (h : Disjoint T S) :
    v.Mass T (v.low S) 0 := by
  by_cases hs : S.Nonempty
  · have e : Disjoint T {v.cheapest S hs} :=
      disjoint_of_subset_right (singleton_subset_iff.mpr (v.cheapest_mem hs)) h
    simpa [low,hs,price] using outside v e
  · rw [not_nonempty_iff_eq_empty.mp hs,low_empty]; exact zero

theorem low_sub (v : Row G) {T S : Finset G} (h : T ⊆ S) :
    v.Mass T (v.low S) (if 0 < (T.card:ℝ) ∧ v.low T = v.low S then 1 else 0) := by
  by_cases hs : S.Nonempty
  · let g := v.cheapest S hs
    have hg : v.low S = v.w g := dif_pos hs
    have eq : (0 < (T.card:ℝ) ∧ v.low T = v.low S) ↔ g ∈ T := by
      simp only [Nat.cast_pos,card_pos,hg]
      constructor
      · rintro ⟨ht,he⟩
        rw [low,dif_pos ht] at he
        rw [← v.goods_inj he]
        exact v.cheapest_mem ht
      · intro ht
        have hp : T.Nonempty := ⟨g,ht⟩
        refine ⟨hp,le_antisymm (v.low_of_mem ht) ?_⟩
        rw [low,dif_pos hp]
        exact v.cheapest_le hs (h (v.cheapest_mem hp))
    have hb := bundle v T {g}
    rw [hg] at eq ⊢
    by_cases ht : g ∈ T
    · have ht' := singleton_subset_iff.mpr ht
      rw [if_pos (eq.mpr ht)]
      simpa [inter_eq_right.mpr ht',price] using hb
    · have hnt : Disjoint T {g} := by simpa using ht
      rw [if_neg (mt eq.mp ht)]
      simpa [price] using outside v hnt
  · rw [not_nonempty_iff_eq_empty.mp hs] at h ⊢
    have ht : T = ∅ := by simpa using h
    simpa [ht] using (zero (v:=v) (T:=∅))

end Mass

/- Each contribution records whether it is a whole price or a minimum. -/
structure Contribution where
  set : Diagram
  weight : Int
  isLow : Bool
  deriving Inhabited, Repr

namespace Contribution
variable (v : Row G) (u : SetEnv G)

noncomputable def amount (q : Contribution) :=
  (q.weight:ℝ) * if q.isLow then v.low (q.set.set u) else v.price (q.set.set u)

noncomputable def portion (T : Finset G) (q : Contribution) : ℝ :=
  if q.isLow then
    if 0 < (T.card:ℝ) ∧ v.low T = v.low (q.set.set u) then q.weight else 0
  else (q.weight:ℝ) * (T.card:ℝ)

noncomputable def subtotal (J : Diagram) (q : Contribution) :=
  if J.diff q.set == .bot then portion v u (J.set u) q else (0:ℝ)

def covers (J : Diagram) (q : Contribution) :=
  J.diff q.set == .bot || J.meet q.set == .bot

theorem correct {J : Diagram} {q : Contribution} (h : q.covers J) :
    v.Mass (J.set u) (q.amount v u) (q.subtotal v u J) := by
  unfold covers at h
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  unfold subtotal
  split
  next h1 =>
    have ht := Diagram.subset_of (eq_of_beq h1) u
    unfold portion amount
    by_cases hl : q.isLow
    · rw [if_pos hl,if_pos hl]
      simpa only [mul_ite,mul_one,mul_zero] using Mass.times q.weight (Mass.low_sub v ht)
    · rw [if_neg hl,if_neg hl]; exact Mass.times q.weight (Mass.sub v ht)
  next h1 =>
    unfold amount
    have hd := Diagram.disjoint_of (h.resolve_left (fun he => h1 (beq_of_eq he))) u
    by_cases hl : q.isLow
    · rw [if_pos hl]; simpa only [mul_zero] using Mass.times q.weight (Mass.low_outside v hd)
    · rw [if_neg hl]; simpa only [mul_zero] using Mass.times q.weight (Mass.outside v hd)

theorem list_correct {J : Diagram} {qs : List Contribution} (h : qs.all (covers J)) :
    v.Mass (J.set u) (qs.map (amount v u)).sum (qs.map (subtotal v u J)).sum := by
  induction qs with
  | nil => exact Mass.zero
  | cons q qs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (correct v u h.1).plus (ih h.2)

end Contribution
end Row
end Fair
