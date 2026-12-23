import EFX4.Claims

/-! Check proof data for 288–320. -/
namespace Fair.Four

private def batchData07 : List String :=
  [ include_str "data/288.txt",
    include_str "data/289.txt",
    include_str "data/290.txt",
    include_str "data/291.txt",
    include_str "data/292.txt",
    include_str "data/293.txt",
    include_str "data/294.txt",
    include_str "data/295.txt",
    include_str "data/296.txt",
    include_str "data/297.txt",
    include_str "data/298.txt",
    include_str "data/299.txt",
    include_str "data/300.txt",
    include_str "data/301.txt",
    include_str "data/302.txt",
    include_str "data/303.txt",
    include_str "data/304.txt",
    include_str "data/305.txt",
    include_str "data/306.txt",
    include_str "data/307.txt",
    include_str "data/308.txt",
    include_str "data/309.txt",
    include_str "data/310.txt",
    include_str "data/311.txt",
    include_str "data/312.txt",
    include_str "data/313.txt",
    include_str "data/314.txt",
    include_str "data/315.txt",
    include_str "data/316.txt",
    include_str "data/317.txt",
    include_str "data/318.txt",
    include_str "data/319.txt",
    include_str "data/320.txt" ]

private theorem verified07 : batch catalog 287 batchData07 = true := by native_decide

theorem extend07 {G : Type} [Fintype G] [DecidableEq G]
    (h : Certified G catalog 287) : Certified G catalog 320 := by
  have result := h.extend verified07
  have countData : batchData07.length = 33 := rfl
  rw [countData] at result
  exact result

end Fair.Four
