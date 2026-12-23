import EFX4.Claims

/-! Check proof data for 378–390. -/
namespace Fair.Four

private def batchData11 : List String :=
  [ include_str "data/378.txt",
    include_str "data/379.txt",
    include_str "data/380.txt",
    include_str "data/381.txt",
    include_str "data/382.txt",
    include_str "data/383.txt",
    include_str "data/384.txt",
    include_str "data/385.txt",
    include_str "data/386.txt",
    include_str "data/387.txt",
    include_str "data/388.txt",
    include_str "data/389.txt",
    include_str "data/390.txt" ]

private theorem verified11 : batch catalog 377 batchData11 = true := by native_decide

theorem extend11 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 377) : Certified G catalog 390 := by
  have result := h.extend verified11
  have countData : batchData11.length = 13 := rfl
  rw [countData] at result
  exact result

end Fair.Four
