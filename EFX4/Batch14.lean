import EFX4.Claims

/-! Check proof data for 422–439. -/
namespace Fair.Four

private def batchData14 : List String :=
  [ include_str "data/422.txt",
    include_str "data/423.txt",
    include_str "data/424.txt",
    include_str "data/425.txt",
    include_str "data/426.txt",
    include_str "data/427.txt",
    include_str "data/428.txt",
    include_str "data/429.txt",
    include_str "data/430.txt",
    include_str "data/431.txt",
    include_str "data/432.txt",
    include_str "data/433.txt",
    include_str "data/434.txt",
    include_str "data/435.txt",
    include_str "data/436.txt",
    include_str "data/437.txt",
    include_str "data/438.txt",
    include_str "data/439.txt" ]

private theorem verified14 : batch catalog 421 batchData14 = true := by native_decide

theorem extend14 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 421) : Certified G catalog 439 := by
  have result := h.extend verified14
  have countData : batchData14.length = 18 := rfl
  rw [countData] at result
  exact result

end Fair.Four
