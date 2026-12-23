import EFX4.Claims

/-! Check proof data for 440–452. -/
namespace Fair.Four

private def batchData15 : List String :=
  [ include_str "data/440.txt",
    include_str "data/441.txt",
    include_str "data/442.txt",
    include_str "data/443.txt",
    include_str "data/444.txt",
    include_str "data/445.txt",
    include_str "data/446.txt",
    include_str "data/447.txt",
    include_str "data/448.txt",
    include_str "data/449.txt",
    include_str "data/450.txt",
    include_str "data/451.txt",
    include_str "data/452.txt" ]

private theorem verified15 : batch catalog 439 batchData15 = true := by native_decide

theorem extend15 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 439) : Certified G catalog 452 := by
  have result := h.extend verified15
  have countData : batchData15.length = 13 := rfl
  rw [countData] at result
  exact result

end Fair.Four
