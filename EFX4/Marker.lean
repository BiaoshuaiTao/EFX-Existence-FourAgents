import EFX4.Approximation
import EFX4.Marked

namespace Fair
namespace Marker
open Finset

variable {G : Type} [Fintype G] [DecidableEq G]

def up (X : Finset G) : Finset (Option G) := X.image some
def goods (G : Type) [Fintype G] [DecidableEq G] : Finset (Option G) := up (univ : Finset G)
def pull (X : Finset (Option G)) : Finset G := univ.filter (fun g => some g ∈ X)

@[simp] theorem mem_pull (g : G) (X : Finset (Option G)) :
    g ∈ pull X ↔ some g ∈ X := by simp [pull]

theorem in_goods (g : G) : some g ∈ goods G :=
  mem_image.mpr ⟨g,mem_univ _,rfl⟩

theorem up_pull {X : Finset (Option G)} (h : X ⊆ goods G) : up (pull X) = X := by
  ext s
  constructor
  · intro hs
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hs
    exact (mem_pull g X).mp hg
  · intro hs
    obtain ⟨g,_,rfl⟩ := mem_image.mp (h hs)
    exact mem_image.mpr ⟨g,(mem_pull g X).mpr hs,rfl⟩

omit [Fintype G] in
theorem erase (X : Finset G) (g : G) :
    up (X.erase g) = (up X).erase (some g) := image_erase (Option.some_injective _) X g

theorem disjoint (G : Type) [Fintype G] [DecidableEq G] :
    Disjoint ({none} : Finset (Option G)) (goods G) := by simp [goods,up]

theorem unmark {X : Fin 4 → Finset (Option G)} (h : Four.Partition (goods G) X) :
    ∀ g : G, ∃! i, g ∈ pull (X i) := by
  intro g
  simpa using h.2 (some g) (in_goods g)

def Lift (v : G → ℝ) (r : Row (Option G)) : Prop :=
  (∀ X Y : Finset G, (∑ g ∈ X, v g) < ∑ g ∈ Y, v g →
    r.price (up X) < r.price (up Y)) ∧
  (∀ X ⊆ goods G, ∀ Y ⊆ goods G, r.price Y < r.price X →
    r.price Y + r.price {none} < r.price X)

theorem attach (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) : ∃ r : Row (Option G), Lift v r := by
  obtain ⟨w,hcomp⟩ := Perturb.row v hv
  obtain ⟨δ,hδ,hgap⟩ := Perturb.gap w.price
  obtain ⟨z,hz,hsmall,hzfree⟩ := Perturb.avoid hδ
    (fun c : Option G → ℤ => -(∑ j, (c (some j) : ℝ) * w.w j) / (c none : ℝ))
  let f : Option G → ℝ := fun j => j.elim z w.w
  have hp : ∀ j, 0 < f j := by
    intro j; cases j
    · exact hz
    · exact w.pos _
  have hi : Independent f := by
    intro c hc
    rw [Fintype.sum_option] at hc
    change (c none : ℝ) * z + (∑ j, (c (some j) : ℝ) * w.w j) = 0 at hc
    have h0 := Perturb.isolate hc (hzfree c)
    rw [h0,Int.cast_zero,zero_mul,zero_add] at hc
    intro j
    cases j with
    | none => exact h0
    | some g => exact w.indep (fun j => c (some j)) hc g
  let r : Row (Option G) := ⟨f,hp,hi⟩
  have price (X : Finset G) : r.price (up X) = w.price X := by
    rw [up,Row.price,sum_image (fun x _ y _ h => Option.some.inj h)]
    rfl
  have old (X : Finset (Option G)) (hx : X ⊆ goods G) :
      r.price X = w.price (pull X) := by rw [←price,up_pull hx]
  have fee : r.price {none} = z := by rw [Row.price,sum_singleton]; rfl
  refine ⟨r,?_,?_⟩
  · intro X Y h
    rw [price,price]
    exact hcomp _ _ h
  · intro X hx Y hy
    rw [old X hx,old Y hy,fee]
    intro h
    exact lt_trans (add_lt_add_left hsmall _) (hgap _ _ h)

end Marker
end Fair
