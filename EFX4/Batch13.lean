import EFX4.Claims

/-! Check proof data for 405–421. -/
namespace Fair.Four

private def batchData13 : List String :=
  [ include_str "data/405.txt",
    include_str "data/406.txt",
    include_str "data/407.txt",
    include_str "data/408.txt",
    include_str "data/409.txt",
    include_str "data/410.txt",
    include_str "data/411.txt",
    include_str "data/412.txt",
    include_str "data/413.txt",
    include_str "data/414.txt",
    include_str "data/415.txt",
    include_str "data/416.txt",
    include_str "data/417.txt",
    include_str "data/418.txt",
    include_str "data/419.txt",
    include_str "data/420.txt",
    include_str "data/421.txt" ]

private theorem verified13 : batch catalog 404 batchData13 = true := by native_decide

theorem extend13 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 404) : Certified G catalog 421 := by
  have result := h.extend verified13
  have countData : batchData13.length = 17 := rfl
  rw [countData] at result
  exact result

end Fair.Four
