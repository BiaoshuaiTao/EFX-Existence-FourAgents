import EFX4.Marked
namespace Fair.Four
open Finset

/-- With at least four genuine goods no one can have an empty receipt
at positive prices. Each of the other three parts would be a singleton
or empty, and together they could contain at most three goods. -/
theorem all_seated {G : Type} [Fintype G] [DecidableEq G] (m : Market G)
    {M : Finset G} {Y : Fin 4 → Finset G} (hp : Partition M Y)
    (he : ∀ i j : Fin 4, i ≠ j → (m.v i).rho (Y j) ≤ (m.v i).price (Y i))
    (hm : 4 ≤ M.card) (i : Fin 4) : (Y i).Nonempty := by
  by_contra h
  have hz := not_nonempty_iff_eq_empty.mp h
  have hc : M ⊆ univ.biUnion Y := by
    intro g hg
    obtain ⟨j,hj,_⟩ := hp.2 g hg
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have count := (card_le_card hc).trans card_biUnion_le
  rw [←sum_erase_add univ (fun j => (Y j).card) (mem_univ i),hz,card_empty,add_zero] at count
  have le : ∀ j ∈ univ.erase i, (Y j).card ≤ 1 := by
    intro j hj
    have hji := (mem_erase.mp hj).1
    have h0 := he i j (Ne.symm hji)
    rw [hz,←Row.price_cut] at h0
    have eq := (m.v i).price_inj (le_antisymm h0 ((m.v i).price_mono (empty_subset _)))
    have tt := (m.v i).cut_card (Y j)
    rw [eq,card_empty] at tt
    omega
  have total := count.trans (sum_le_sum le)
  simp [card_erase_of_mem] at total
  omega

end Fair.Four
