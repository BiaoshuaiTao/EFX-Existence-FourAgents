import EFX4.Generic
import EFX4.Marker
import EFX4.Nonempty
import EFX4.Full

/-! Complete strong EFX for four additive nonnegative rows. -/
namespace Fair
open Finset

theorem generic_certificate (G : Type) [Fintype G] [DecidableEq G] : Four.target.TrueOn G :=
  Four.checked_main G 470 (by decide) Four.target Four.entry

/-- Separates the finite verification from the mathematical reduction. -/
theorem from_certificate (G : Type) [Fintype G] [DecidableEq G]
    (certificate : Four.target.TrueOn (Option G))
    (v : Fin 4 → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : Fin 4 → Finset G, (∀ g, ∃! i, g ∈ X i) ∧
      (4 ≤ Fintype.card G → ∀ i, (X i).Nonempty) ∧
      ∀ i j : Fin 4, ∀ g ∈ X j,
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a := by
  choose r hr using fun i => Marker.attach (v i) (hv i)
  let m : Market (Option G) :=
    ⟨fun n => if h : n < 4 then r ⟨n,h⟩ else r 0,fun _ => 0⟩
  have row (i : Fin 4) : m.v i = r i := by simp [m,i.isLt]
  have hg : Four.Gap m (Marker.goods G) {none} := by
    intro i
    rw [row]
    exact (hr i).2
  obtain ⟨Y,hp,he⟩ := Four.with_marker certificate m (Marker.disjoint G) (card_singleton none) hg
  let X := fun i => Marker.pull (Y i)
  refine ⟨X,Marker.unmark hp,?_,?_⟩
  · intro hc i
    have hm : 4 ≤ (Marker.goods G).card := by
      rw [Marker.goods,Marker.up,card_image_of_injective _ (Option.some_injective _),card_univ]
      exact hc
    have hh := Four.all_seated m hp he hm i
    rw [←Marker.up_pull (hp.1 i)] at hh
    exact Finset.image_nonempty.mp hh
  intro i j g hj
  by_cases eq : i = j
  · subst j
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun a _ _ => hv i a)
  have h := he i j eq
  rw [row] at h
  have hsub := (r i).erase_le ((Marker.mem_pull g (Y j)).mp hj)
  apply le_of_not_gt
  intro bad
  have hh := (hr i).1 _ _ bad
  rw [Marker.erase,Marker.up_pull (hp.1 j),Marker.up_pull (hp.1 i)] at hh
  exact (not_le.mpr hh) (le_trans hsub h)

/-- Complete EFX, with nonempty receipts whenever there are at least
as many goods as agents. -/
theorem four_agent_efx_seated (G : Type) [Fintype G] [DecidableEq G]
    (v : Fin 4 → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : Fin 4 → Finset G, (∀ g, ∃! i, g ∈ X i) ∧
      (4 ≤ Fintype.card G → ∀ i, (X i).Nonempty) ∧
      ∀ i j : Fin 4, ∀ g ∈ X j,
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a :=
  from_certificate G (generic_certificate _) v hv

/-- Every good is assigned exactly once. The comparison holds after
deleting any one good, including a good of zero value to the observer. -/
theorem four_agent_efx (G : Type) [Fintype G] [DecidableEq G]
    (v : Fin 4 → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : Fin 4 → Finset G, (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j : Fin 4, ∀ g ∈ X j,
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a := by
  obtain ⟨X,h,_,g⟩ := four_agent_efx_seated G v hv
  exact ⟨X,h,g⟩

end Fair

#check Fair.four_agent_efx
#print axioms Fair.Script.sound
#print axioms Fair.from_certificate
#print axioms Fair.four_agent_efx_seated
#print axioms Fair.four_agent_efx
