import EFX4.Claims

/-! Check proof data for 361–377. -/
namespace Fair.Four

private def batchData10 : List String :=
  [ include_str "data/361.txt",
    include_str "data/362.txt",
    include_str "data/363.txt",
    include_str "data/364.txt",
    include_str "data/365.txt",
    include_str "data/366.txt",
    include_str "data/367.txt",
    include_str "data/368.txt",
    include_str "data/369.txt",
    include_str "data/370.txt",
    include_str "data/371.txt",
    include_str "data/372.txt",
    include_str "data/373.txt",
    include_str "data/374.txt",
    include_str "data/375.txt",
    include_str "data/376.txt",
    include_str "data/377.txt" ]

private theorem verified10 : batch catalog 360 batchData10 = true := by native_decide

theorem extend10 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 360) : Certified G catalog 377 := by
  have result := h.extend verified10
  have countData : batchData10.length = 17 := rfl
  rw [countData] at result
  exact result

end Fair.Four
