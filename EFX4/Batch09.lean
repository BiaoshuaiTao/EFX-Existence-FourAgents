import EFX4.Claims

/-! Check proof data for 340–360. -/
namespace Fair.Four

private def batchData09 : List String :=
  [ include_str "data/340.txt",
    include_str "data/341.txt",
    include_str "data/342.txt",
    include_str "data/343.txt",
    include_str "data/344.txt",
    include_str "data/345.txt",
    include_str "data/346.txt",
    include_str "data/347.txt",
    include_str "data/348.txt",
    include_str "data/349.txt",
    include_str "data/350.txt",
    include_str "data/351.txt",
    include_str "data/352.txt",
    include_str "data/353.txt",
    include_str "data/354.txt",
    include_str "data/355.txt",
    include_str "data/356.txt",
    include_str "data/357.txt",
    include_str "data/358.txt",
    include_str "data/359.txt",
    include_str "data/360.txt" ]

private theorem verified09 : batch catalog 339 batchData09 = true := by native_decide

theorem extend09 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 339) : Certified G catalog 360 := by
  have result := h.extend verified09
  have countData : batchData09.length = 21 := rfl
  rw [countData] at result
  exact result

end Fair.Four
