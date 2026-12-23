import EFX4.Marked

namespace Fair.Four
open Finset
variable {G : Type} [Fintype G] [DecidableEq G]

set_option maxHeartbeats 800000 in
theorem decoded {m : Market G} {M Z A B C : Finset G}
    (h : (conclusion.eval m (outputs M Z A B C)).2) :
    let X := four A B C (((M \ A) \ B) \ C)
    ∀ i j : Fin 4, i ≠ j → (m.v i).rho (X j) ≤ (m.v i).price (X i) := by
  simp [conclusion,Read.joinList,noEnvy,part,Term.eval,Row.paid,SWord.actual,outputs,inputs,
    AB,ABC,lastPart,Values.shift,Function.update] at h
  obtain ⟨h01,h10,h21,h12,h02,h03,h13,h20,h23,h30,h31,h32⟩ := h
  intro X i j e
  rcases four_cases i with rfl|rfl|rfl|rfl <;>
    rcases four_cases j with rfl|rfl|rfl|rfl <;> first | contradiction | assumption

/-- EFX on the genuine goods. The ambient market includes a disjoint
singleton with smaller price than each strict difference of bundle prices. -/
theorem with_marker (certificate : target.TrueOn G) (m : Market G) {M Z : Finset G} (hd : Disjoint Z M)
    (hz : Z.card = 1) (hg : Gap m M Z) :
    ∃ X : Fin 4 → Finset G, Partition M X ∧
      ∀ i j : Fin 4, i ≠ j → (m.v i).rho (X j) ≤ (m.v i).price (X i) := by
  obtain ⟨w,hw,he⟩ := certificate m (inputs M Z) (supplied hd) (premise hd hz hg)
  simp only [target,Space.Accept] at hw
  obtain ⟨A,ha,B,hb,C,hc,rfl⟩ := hw
  simp [SWord.actual,AB,ABC,inputs,Values.shift,Function.update] at ha hb hc
  exact ⟨_,partition ha hb hc,decoded (m:=m) (M:=M) (Z:=Z) (A:=A) (B:=B) (C:=C) he⟩

end Fair.Four
