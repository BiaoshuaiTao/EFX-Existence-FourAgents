import EFX4.Claims

/-! Check proof data for 472–484. -/
namespace Fair.Four

private def batchData19 : List String :=
  [ include_str "data/472.txt",
    include_str "data/473.txt",
    include_str "data/474.txt",
    include_str "data/475.txt",
    include_str "data/476.txt",
    include_str "data/477.txt",
    include_str "data/478.txt",
    include_str "data/479.txt",
    include_str "data/480.txt",
    include_str "data/481.txt",
    include_str "data/482.txt",
    include_str "data/483.txt",
    include_str "data/484.txt" ]

private theorem verified19 : batch catalog 471 batchData19 = true := by native_decide

theorem extend19 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 471) : Certified G catalog 484 := by
  have result := h.extend verified19
  have countData : batchData19.length = 13 := rfl
  rw [countData] at result
  exact result

end Fair.Four
