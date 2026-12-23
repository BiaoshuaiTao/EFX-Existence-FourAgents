import EFX4.Load
namespace Fair

/-- Every successful statement is available to later statements only. -/
def Certified (G : Type) [Fintype G] [DecidableEq G] (cat : Array Claim) (n : Nat) : Prop :=
  ∀ i < n, ∀ c : Claim, cat[i]? = some c → c.TrueOn G

namespace Certified
variable {G : Type} [Fintype G] [DecidableEq G]
  {cat : Array Claim} {n : Nat}

theorem empty (G : Type) [Fintype G] [DecidableEq G] (cat : Array Claim) :
    Certified G cat 0 := by intro i hi; omega

theorem before (h : Certified G cat n) : Verified G (cat.extract 0 n) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hc
  have hb := hi
  simp only [Array.size_extract,Nat.sub_zero] at hb
  have hi₁ : i < n := by omega
  have hi₂ : i < cat.size := by omega
  apply h i hi₁
  simp [Array.getElem_extract,hi₂]

theorem next (h : Certified G cat n) {data : String} (hcheck : proofAt cat n data) :
    Certified G cat (n+1) := by
  intro i hi c hc
  by_cases e : i = n
  · subst i
    simp only [proofAt,hc] at hcheck
    exact Script.sound h.before hcheck
  · exact h i (by omega) c hc

theorem extend (h : Certified G cat n) {ds : List String} (he : batch cat n ds) :
    Certified G cat (n+ds.length) := by
  induction ds generalizing n with
  | nil => exact h
  | cons d ds ih =>
    rw [batch,Bool.and_eq_true] at he
    rw [List.length_cons,show n+(ds.length+1)=n+1+ds.length by omega]
    exact ih (h.next he.1) he.2

end Certified
end Fair
