import EFX4.Claims

/-! Check proof data for 391–404. -/
namespace Fair.Four

private def batchData12 : List String :=
  [ include_str "data/391.txt",
    include_str "data/392.txt",
    include_str "data/393.txt",
    include_str "data/394.txt",
    include_str "data/395.txt",
    include_str "data/396.txt",
    include_str "data/397.txt",
    include_str "data/398.txt",
    include_str "data/399.txt",
    include_str "data/400.txt",
    include_str "data/401.txt",
    include_str "data/402.txt",
    include_str "data/403.txt",
    include_str "data/404.txt" ]

private theorem verified12 : batch catalog 390 batchData12 = true := by native_decide

theorem extend12 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 390) : Certified G catalog 404 := by
  have result := h.extend verified12
  have countData : batchData12.length = 14 := rfl
  rw [countData] at result
  exact result

end Fair.Four
