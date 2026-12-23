import EFX4.Claims

/-! Check proof data for 470–471. -/
namespace Fair.Four

private def batchData18 : List String :=
  [ include_str "data/470.txt",
    include_str "data/471.txt" ]

private theorem verified18 : batch catalog 469 batchData18 = true := by native_decide

theorem extend18 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 469) : Certified G catalog 471 := by
  have result := h.extend verified18
  have countData : batchData18.length = 2 := rfl
  rw [countData] at result
  exact result

end Fair.Four
