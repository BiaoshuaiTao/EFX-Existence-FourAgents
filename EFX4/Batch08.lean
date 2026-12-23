import EFX4.Claims

/-! Check proof data for 321–339. -/
namespace Fair.Four

private def batchData08 : List String :=
  [ include_str "data/321.txt",
    include_str "data/322.txt",
    include_str "data/323.txt",
    include_str "data/324.txt",
    include_str "data/325.txt",
    include_str "data/326.txt",
    include_str "data/327.txt",
    include_str "data/328.txt",
    include_str "data/329.txt",
    include_str "data/330.txt",
    include_str "data/331.txt",
    include_str "data/332.txt",
    include_str "data/333.txt",
    include_str "data/334.txt",
    include_str "data/335.txt",
    include_str "data/336.txt",
    include_str "data/337.txt",
    include_str "data/338.txt",
    include_str "data/339.txt" ]

private theorem verified08 : batch catalog 320 batchData08 = true := by native_decide

theorem extend08 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 320) : Certified G catalog 339 := by
  have result := h.extend verified08
  have countData : batchData08.length = 19 := rfl
  rw [countData] at result
  exact result

end Fair.Four
