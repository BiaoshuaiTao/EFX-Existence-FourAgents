import EFX4.Claims

/-! Check proof data for 469. -/
namespace Fair.Four

private def batchData17 : List String :=
  [ include_str "data/469.txt" ]

private theorem verified17 : batch catalog 468 batchData17 = true := by native_decide

theorem extend17 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 468) : Certified G catalog 469 := by
  have result := h.extend verified17
  have countData : batchData17.length = 1 := rfl
  rw [countData] at result
  exact result

end Fair.Four
